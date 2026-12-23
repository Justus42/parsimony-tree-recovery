// Small pair (T0,S0) on m0 leaves; a common chain of N leaves is inserted behind leaf u towards leaf v in both trees.
// chain m0 N ncherries K seconds seed steps mode scale jlo
// Orders 1..K-1 for cherries of T that S does NOT have, large n.  low_nc n ncherries K seconds seed steps mode scale jlo
// T random with exactly nc cherries. mode 1: only cherry 0 (S must not have it); mode 0: best cherry, S must have none of them.
// mode 2: best suitable cherry, S arbitrary (the conjecture itself).  mode 3: same, but unsuitable cherries count too. scale 0:
// gain_j/F_(j-1), otherwise scale*gain_j.
#include "trees.h"
struct St {
    uint64_t a, b;
    uint8_t t, ma, mb;
};
static Tree expand(const Tree &X, int u, int v, int n) {
    Tree Y;
    Y.m = n;
    memset(Y.nb, -1, sizeof Y.nb);
    int m0 = X.m;
    auto f = [&](int x) { return x < m0 ? x : x - m0 + n; };
    for (int x = 0; x < 2 * m0 - 2; x++)
        for (int i = 0; i < (x < m0 ? 1 : 3); i++)
            Y.nb[f(x)][i] = f(X.nb[x][i]);
    int a = X.nb[u][0], b = -1;
    for (int i = 0; i < 3; i++) {
        int y = X.nb[a][i];
        if (y != u && on_side(X, a, y, v))
            b = y;
    }
    a = f(a);
    b = f(b);
    for (int l = m0; l < n; l++) {
        int z = n + l - 2;
        insert_leaf(Y, l, z, a, b);
        a = z;
    }
    return Y;
}
int main(int argc, char **v) {
    int m0 = atoi(v[1]), N = atoi(v[2]);
    v++;
    int n = m0 + N, nc = atoi(v[2]), K = atoi(v[3]);
    double secs = atof(v[4]);
    Rng r(atoi(v[5]));
    int steps = atoi(v[6]), mode = atoi(v[7]);
    double scale = atof(v[8]);
    int jlo = atoi(v[9]), m = n;
    int w[64];
    for (int &x : w)
        x = 1;
    if (m > MAXM)
        return 1;
    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1);
    Orders ord(n);
    double glob = 1e9;
    long evals = 0, runs = 0;
    string line;
    while (el() < secs) { // grow T from cherries: skeleton on nc leaves, insert single leaves, then split the nc leaves
        Tree T0, T;
        int cu, cv;
        {
            int n = m0;
            Tree T;
            int q = n - nc;
            Tree X;
            X.m = q;
            memset(X.nb, -1, sizeof X.nb);
            int have = 3;
            if (nc == 2) {
                X.nb[0][0] = X.nb[1][0] = X.nb[2][0] = q;
                X.nb[q][0] = 0;
                X.nb[q][1] = 1;
                X.nb[q][2] = 2;
            } else
                X = star3(q);
            int e[4 * MAXM][2];
            while (have < q) {
                int k = 0;
                for (int x = 0; x < 2 * q - 2; x++) {
                    if (!(x < have || (x >= q && x < q + have - 2)))
                        continue;
                    if (have >= nc && x < q && x >= nc)
                        continue;
                    for (int i = 0; i < (x < q ? 1 : 3); i++)
                        if (X.nb[x][i] > x) {
                            e[k][0] = x;
                            e[k++][1] = X.nb[x][i];
                        }
                }
                int z = r() % k;
                insert_leaf(X, have, q + have - 2, e[z][0], e[z][1]);
                have++;
            }
            // leaf i<nc of X becomes cherry (2i,2i+1); other leaf i becomes i+nc
            T.m = n;
            memset(T.nb, -1, sizeof T.nb);
            auto id = [&](int x) { return x >= q ? n + (x - q) : x < nc ? n + q - 2 + x : x + nc; };
            for (int x = 0; x < 2 * q - 2; x++)
                for (int i = 0; i < (x < q ? 1 : 3); i++)
                    T.nb[id(x)][i] = id(X.nb[x][i]);
            for (int i = 0; i < nc; i++) {
                int y = id(i);
                T.nb[y][1] = 2 * i;
                T.nb[y][2] = 2 * i + 1;
                T.nb[2 * i][0] = T.nb[2 * i + 1][0] = y;
            }
            T0 = T;
        }
        cu = 2 * nc + r() % (m0 - 2 * nc);
        do
            cv = r() % m0;
        while (cv == cu);
        T = expand(T0, cu, cv, n);
        auto ch = cherries(T, w);
        if ((int)ch.size() != nc)
            continue;
        runs++;
        int nq = mode == 1 ? 1 : nc;
        const int root = n - 1;
        struct Gp {
            int A, t, w0, w1;
            double N;
        };
        vector<Gp> G;
        vector<vector<St>> gs;
        int W = 0;
        int o[MAXM][3];
        int cnt = T.post(root, o);
        for (int q = -1; q < nq; q++) {
            vector<vector<St>> L(2 * m);
            for (int l = 0; l < m; l++) {
                uint64_t B = 1ull << l;
                if (q >= 0 && (l == 2 * q || l == 2 * q + 1))
                    L[l] = {{B, B, 0, 1, 1}};
                else if (l == root)
                    L[l] = {{B, 0, 0, 1, 0}};
                else
                    L[l] = {{B, 0, 0, 1, 0}, {0, B, 0, 0, 1}};
            }
            auto join = [&](const vector<St> &X, const vector<St> &Y) {
                vector<St> Z;
                for (auto &x : X)
                    for (auto &y : Y) {
                        St z;
                        z.a = x.a | y.a;
                        z.b = x.b | y.b;
                        z.t = x.t + y.t;
                        z.ma = x.ma & y.ma;
                        z.mb = x.mb & y.mb;
                        if (!(z.ma | z.mb)) {
                            z.t++;
                            z.ma = z.mb = 1;
                        }
                        if (z.t <= K)
                            Z.push_back(z);
                    }
                return Z;
            };
            for (int i = 0; i < cnt; i++)
                L[o[i][0]] = join(L[o[i][1]], L[o[i][2]]);
            auto all = join(L[T.nb[root][0]], L[root]);
            vector<vector<St>> g(K + 1);
            for (auto &s : all)
                g[s.t].push_back(s);
            for (int t = 1; t <= K; t++)
                if (!g[t].empty()) {
                    int ww = (g[t].size() + 511) / 512;
                    G.push_back({q + 1, t, W, W + ww, (double)g[t].size()});
                    gs.push_back(g[t]);
                    W += ww;
                }
        }
        vector<V> mem((size_t)W * 4 * m, _mm512_set1_epi64(-1));
        V *A[2 * MAXM], *B[2 * MAXM];
        for (int x = 0; x < 2 * m - 2; x++) {
            A[x] = &mem[(size_t)2 * x * W];
            B[x] = A[x] + W;
        }
        for (size_t q = 0; q < G.size(); q++) {
            auto &z = gs[q];
            for (size_t i = 0; i < z.size(); i++)
                for (int l = 0; l < m; l++) {
                    uint64_t *pa = (uint64_t *)(A[l] + G[q].w0) + i / 64, *pb = (uint64_t *)(B[l] + G[q].w0) + i / 64;
                    if (!(z[i].a >> l & 1))
                        *pa &= ~(1ull << (i & 63));
                    if (!(z[i].b >> l & 1))
                        *pb &= ~(1ull << (i & 63));
                }
        }
        vector<V> acc(G.size());
        vector<int> gw(W);
        for (size_t q = 0; q < G.size(); q++)
            for (int x = G[q].w0; x < G[q].w1; x++)
                gw[x] = q;
        double F[8], g1[8][8];
        int bj = 1;
        auto value = [&](const Tree &S) -> double {
            if (mode < 2)
                for (int q = 0; q < nq; q++)
                    if (S.nb[2 * q][0] == S.nb[2 * q + 1][0])
                        return 99;
            evals++;
            int oo[MAXM][3];
            int cn = S.post(root, oo);
            for (auto &x : acc)
                x = _mm512_setzero_si512();
            for (int i = 0; i <= cn; i++) {
                V *a1, *b1, *a2, *b2, *ao = nullptr, *bo = nullptr;
                if (i < cn) {
                    a1 = A[oo[i][1]];
                    b1 = B[oo[i][1]];
                    a2 = A[oo[i][2]];
                    b2 = B[oo[i][2]];
                    ao = A[oo[i][0]];
                    bo = B[oo[i][0]];
                } else {
                    int y = S.nb[root][0];
                    a1 = A[y];
                    b1 = B[y];
                    a2 = A[root];
                    b2 = B[root];
                }
                for (int x = 0; x < W; x++) {
                    V i0 = _mm512_and_si512(a1[x], a2[x]), i1 = _mm512_and_si512(b1[x], b2[x]),
                      u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03);
                    if (ao) {
                        ao[x] = _mm512_or_si512(i0, u);
                        bo[x] = _mm512_or_si512(i1, u);
                    }
                    acc[gw[x]] = _mm512_add_epi64(acc[gw[x]], _mm512_popcnt_epi64(u));
                }
            }
            double D[40][8] = {{0}};
            for (size_t q = 0; q < G.size(); q++)
                D[G[q].A][G[q].t] = 2 * ((double)_mm512_reduce_add_epi64(acc[q]) - G[q].t * G[q].N);
            double E[DEG + 1] = {0};
            for (int k = 1; k <= K; k++)
                E[k] = D[0][k];
            ord.apply(E, F, K - 1);
            double best = -1e9;
            for (int q = 0; q < nq; q++) {
                if (D[q + 1][1] == 0 && mode != 3)
                    continue;
                double X[DEG + 1] = {0};
                for (int k = 1; k <= K; k++)
                    X[k] = D[0][k] - D[q + 1][k] - 2 * D[q + 1][k - 1];
                ord.apply(X, g1[q], K - 1);
                double mn = 1e9;
                int mj = 0;
                for (int j = jlo; j < K; j++) {
                    double x = scale > 0 ? scale * g1[q][j] : g1[q][j] / F[j - 1];
                    if (x < mn) {
                        mn = x;
                        mj = j;
                    }
                }
                if (mn > best) {
                    best = mn;
                    bj = mj;
                }
            }
            return best < -1e8 ? 99 : best;
        };
        Tree S = U(r) < 0.5 ? random_tree(m0, r) : T0;
        for (int i = 0; i < 4; i++)
            spr(S, r);
        auto val = [&](const Tree &X) { return value(expand(X, cu, cv, n)); };
        double cur = val(S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.05 * pow(0.01, (double)it / steps);
            Tree S2 = S;
            double q = U(r);
            if (q < 0.35)
                spr(S2, r, true);
            else if (q < 0.65)
                spr(S2, r);
            else
                swap_leaves(S2, r() % m0, r() % m0);
            if (U(r) < 0.2)
                spr(S2, r);
            double x = val(S2);
            if (x <= cur || U(r) < exp((cur - x) / temp)) {
                cur = x;
                S = S2;
                if (x < glob - 1e-9) {
                    glob = x;
                    val(S);
                    char b[400];
                    int z = sprintf(b, "%.6f n=%d cherries=%d mode=%d order=%d t=%.0f F=%g,%g gains=", x, n, nc, mode, bj, el(),
                                    F[bj - 1], F[bj]);
                    for (int i = 0; i < nq; i++)
                        z += sprintf(b + z, "%g ", g1[i][bj]);
                    line = string(b) + "T=" + show(T, w) + " S=" + show(expand(S, cu, cv, n), w);
                }
            }
        }
    }
    printf("%s\n  runs=%ld evals=%ld\n", line.c_str(), runs, evals);
}
