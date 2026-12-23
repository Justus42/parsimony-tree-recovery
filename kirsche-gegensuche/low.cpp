// Low orders in w only, but large n.  T has c cherries and S has all of them (every cherry of T is one leaf of weight 2).
// Only the states with t + max(#absent-1,0) <= K matter for the orders 1..K-1.
// low n c K seconds seed steps mode scale jlo
//   mode 0: best cherry (the conjecture)   mode 1: only cherry 0   mode 2: sum over all cherries
//   scale 0: minimise gain_j / F_(j-1);  scale > 0: minimise scale * gain_j
#include "trees.h"
struct St {
    uint64_t a, b;
    uint8_t t, abs, ma, mb;
};
int main(int argc, char **v) {
    int n = atoi(v[1]), c = atoi(v[2]), K = atoi(v[3]);
    double secs = atof(v[4]);
    Rng r(atoi(v[5]));
    int steps = atoi(v[6]), mode = atoi(v[7]);
    double scale = atof(v[8]);
    int jlo = atoi(v[9]);
    int m = n - c;
    int w[64];
    for (int i = 0; i < 64; i++)
        w[i] = i < c ? 2 : 1;
    if (m > MAXM || K > 6) {
        puts("too large");
        return 1;
    }
    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1);
    Orders ord(n);
    double glob = 1e9;
    long evals = 0, runs = 0;
    string line;
    while (el() < secs) {
        runs++;
        Tree T;
        T.m = m;
        memset(T.nb, -1, sizeof T.nb);
        int have = 3;
        if (c == 2) {
            T.nb[0][0] = T.nb[1][0] = T.nb[2][0] = m;
            T.nb[m][0] = 0;
            T.nb[m][1] = 1;
            T.nb[m][2] = 2;
        } else
            T = star3(m);
        int e[4 * MAXM][2];
        while (have < m) {
            int k = 0;
            for (int x = 0; x < 2 * m - 2; x++) {
                if (!(x < have || (x >= m && x < m + have - 2)))
                    continue;
                if (have >= c && x < m && x >= c)
                    continue;
                for (int q = 0; q < (x < m ? 1 : 3); q++)
                    if (T.nb[x][q] > x) {
                        e[k][0] = x;
                        e[k++][1] = T.nb[x][q];
                    }
            }
            int q = r() % k;
            insert_leaf(T, have, m + have - 2, e[q][0], e[q][1]);
            have++;
        }
        { // every cherry of T' must contain a leaf of weight 2, and every weight 2 leaf sits in the tree anywhere
            bool ok = true;
            for (auto &x : cherries(T, w))
                if (x.j >= 0)
                    ok = false;
            if (!ok)
                continue;
        }
        vector<vector<St>> L(2 * m);
        for (int l = 1; l < m; l++) {
            uint64_t B = 1ull << l;
            L[l] = {{B, 0, 0, 0, 1, 0}, {0, B, 0, 0, 0, 1}};
            if (l < c)
                L[l].push_back({B, B, 0, 1, 1, 1});
        }
        int o[MAXM][3];
        int cnt = T.post(0, o);
        auto join = [&](const vector<St> &X, const vector<St> &Y) {
            vector<St> Z;
            for (auto &x : X)
                for (auto &y : Y) {
                    St z;
                    z.a = x.a | y.a;
                    z.b = x.b | y.b;
                    z.t = x.t + y.t;
                    z.abs = x.abs + y.abs;
                    z.ma = x.ma & y.ma;
                    z.mb = x.mb & y.mb;
                    if (!(z.ma | z.mb)) {
                        z.t++;
                        z.ma = z.mb = 1;
                    }
                    if (z.t + max(z.abs - 1, 0) <= K)
                        Z.push_back(z);
                }
            return Z;
        };
        for (int i = 0; i < cnt; i++)
            L[o[i][0]] = join(L[o[i][1]], L[o[i][2]]);
        vector<St> R0 = {{1, 0, 0, 0, 1, 0}, {1, 1, 0, 1, 1, 1}};
        auto all = join(L[T.nb[0][0]], R0);
        vector<vector<St>> g(8 << c);
        for (auto &s : all)
            g[((s.a & s.b) & ((1ull << c) - 1)) * 8 + s.t].push_back(s);
        struct Gp {
            int A, t, w0, w1;
            double N;
        };
        vector<Gp> G;
        int W = 0;
        for (size_t k = 0; k < g.size(); k++)
            if (!g[k].empty()) {
                int ww = (g[k].size() + 511) / 512;
                G.push_back({(int)k / 8, (int)k % 8, W, W + ww, (double)g[k].size()});
                W += ww;
            }
        vector<V> mem((size_t)W * 4 * m, _mm512_set1_epi64(-1));
        V *A[2 * MAXM], *B[2 * MAXM];
        for (int x = 0; x < 2 * m - 2; x++) {
            A[x] = &mem[(size_t)2 * x * W];
            B[x] = A[x] + W;
        }
        for (auto &q : G) {
            auto &z = g[q.A * 8 + q.t];
            for (size_t i = 0; i < z.size(); i++)
                for (int l = 0; l < m; l++) {
                    uint64_t *pa = (uint64_t *)(A[l] + q.w0) + i / 64, *pb = (uint64_t *)(B[l] + q.w0) + i / 64;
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
        vector<array<double, 8>> D(1 << c);
        double F[8], g1[8][8];
        int bc, bj;
        double tmp[8];
        auto value = [&](const Tree &S) -> double {
            evals++;
            int oo[MAXM][3];
            int cn = S.post(0, oo);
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
                    int y = S.nb[0][0];
                    a1 = A[y];
                    b1 = B[y];
                    a2 = A[0];
                    b2 = B[0];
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
            for (auto &d : D)
                d.fill(0);
            for (size_t q = 0; q < G.size(); q++)
                D[G[q].A][G[q].t] = ((double)_mm512_reduce_add_epi64(acc[q]) - G[q].t * G[q].N) * ((G[q].A & 1) ? 1 : 2);
            double E[DEG + 1] = {0};
            for (int a = 0; a < (1 << c); a++) {
                int s = __builtin_popcount(a);
                for (int k = 0; k + s <= K; k++)
                    E[k + s] += (1 << s) * D[a][k];
            }
            if (E[1] == 0)
                return 9;
            ord.apply(E, F, K - 1);
            double best = -1e9, sum[8] = {0};
            bool any = false;
            for (int i = 0; i < c; i++) {
                double X[DEG + 1] = {0};
                bool diff = false;
                for (int a = 0; a < (1 << c); a++)
                    if (!(a >> i & 1)) {
                        int s = __builtin_popcount(a);
                        for (int k = 0; k + s <= K; k++)
                            X[k + s] += (1 << s) * (D[a][k] - D[a | 1 << i][k]);
                        if (D[a | 1 << i][1] != 0)
                            diff = true;
                    }
                ord.apply(X, g1[i], K - 1);
                for (int j = 0; j < K; j++)
                    sum[j] += g1[i][j];
                if (!diff || (mode == 1 && i > 0))
                    continue;
                any = true;
                double mn = 1e9;
                int mj = 0;
                for (int j = jlo; j < K; j++) {
                    double q = scale > 0 ? g1[i][j] * scale : g1[i][j] / F[j - 1];
                    if (q < mn) {
                        mn = q;
                        mj = j;
                    }
                }
                if (mn > best) {
                    best = mn;
                    bc = i;
                    bj = mj;
                }
            }
            if (!any)
                return 9;
            if (mode == 2) {
                best = 1e9;
                for (int j = jlo; j < K; j++) {
                    double q = scale > 0 ? sum[j] * scale : sum[j] / F[j - 1];
                    if (q < best) {
                        best = q;
                        bj = j;
                    }
                }
            }
            return best;
        };
        Tree S = U(r) < 0.5 ? random_tree(m, r) : T;
        if (U(r) < 0.9) {
            int k = 1 + r() % 8;
            for (int i = 0; i < k; i++)
                spr(S, r);
        }
        double cur = value(S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.05 * pow(0.01, (double)it / steps);
            Tree S2 = S;
            double q = U(r);
            if (q < 0.35)
                spr(S2, r, true);
            else if (q < 0.65)
                spr(S2, r);
            else
                swap_leaves(S2, r() % m, r() % m);
            if (U(r) < 0.2)
                spr(S2, r);
            double x = value(S2);
            if (x <= cur || U(r) < exp((cur - x) / temp)) {
                cur = x;
                S = S2;
                if (x < glob - 1e-9) {
                    glob = x;
                    value(S);
                    char b[400];
                    int z = sprintf(b, "%.6f n=%d c=%d mode=%d order=%d t=%.0f F=%g,%g gains[order %d]=", x, n, c, mode, bj, el(),
                                    F[bj - 1], F[bj], bj);
                    for (int i = 0; i < c; i++)
                        z += sprintf(b + z, "%g ", g1[i][bj]);
                    line = string(b) + "T=" + show(T, w) + " S=" + show(S, w);
                }
            }
        }
    }
    printf("%s\n  runs=%ld evals=%ld\n", line.c_str(), runs, evals);
}
