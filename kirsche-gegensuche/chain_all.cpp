// chain_all m0 N part nparts
// Order 1, exhaustive: T0, S0 run over all pairs of trees with m0 leaves; a common chain of N leaves is put on any edge
// of T0 and on any edge of S0 in both directions.  Reports the smallest order 1 gain of the best suitable cherry.
#include "trees.h"
#include <map>
#include <functional>
struct St {
    uint64_t a, b;
    uint8_t t, ma, mb;
};
static int FREE = 99; // leaves >= FREE are chain leaves
static string canon(const Tree &t, int v, int p) {
    if (v < t.m)
        return v < FREE ? "o" : "c";
    vector<string> s;
    for (int k = 0; k < 3; k++)
        if (t.nb[v][k] != p)
            s.push_back(canon(t, t.nb[v][k], v));
    sort(s.begin(), s.end());
    string r = "(";
    for (auto &x : s)
        r += x;
    return r + ")";
}
static string ucanon(const Tree &t) {
    string b;
    for (int l = 0; l < t.m; l++) {
        string s = (l < FREE ? "o" : "c") + canon(t, t.nb[l][0], l);
        if (b.empty() || s < b)
            b = s;
    }
    return b;
}
static Tree widen(const Tree &X, int n) {
    Tree Y;
    Y.m = n;
    memset(Y.nb, -1, sizeof Y.nb);
    int m0 = X.m;
    auto f = [&](int x) { return x < m0 ? x : x - m0 + n; };
    for (int x = 0; x < 2 * m0 - 2; x++)
        for (int i = 0; i < (x < m0 ? 1 : 3); i++)
            Y.nb[f(x)][i] = f(X.nb[x][i]);
    return Y;
}
static Tree with_chain(const Tree &X, int a, int b, int n) {
    Tree Y = widen(X, n);
    int m0 = X.m;
    auto f = [&](int x) { return x < m0 ? x : x - m0 + n; };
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
    int m0 = atoi(v[1]), N = atoi(v[2]), part = atoi(v[3]), np = atoi(v[4]), n = m0 + N, m = n;
    const int K = 2;
    int one[MAXM];
    for (int &x : one)
        x = 1;
    auto t0 = chrono::steady_clock::now();
    Orders ord(n);
    vector<Tree> sh = {star3(3)};
    for (int q = 3; q < m0; q++) {
        map<string, Tree> s;
        for (auto &t : sh) {
            int e[4 * MAXM][2];
            int k = edges(t, e);
            for (int i = 0; i < k; i++) {
                Tree u = widen(t, q + 1);
                auto f = [&](int x) { return x < q ? x : x + 1; };
                insert_leaf(u, q, 2 * q - 1, f(e[i][0]), f(e[i][1]));
                s.emplace(ucanon(u), u);
            }
        }
        sh.clear();
        for (auto &x : s)
            sh.push_back(x.second);
    }
    vector<Tree> allS;
    {
        Tree S = star3(m0);
        function<void(int)> rec = [&](int l) {
            if (l == m0) {
                allS.push_back(S);
                return;
            }
            int e[4 * MAXM][2], k = 0;
            for (int x = 0; x < m0 + l - 2; x++) {
                if (x >= l && x < m0)
                    continue;
                for (int q = 0; q < (x < m0 ? 1 : 3); q++)
                    if (S.nb[x][q] > x) {
                        e[k][0] = x;
                        e[k++][1] = S.nb[x][q];
                    }
            }
            for (int i = 0; i < k; i++) {
                Tree keep = S;
                insert_leaf(S, l, m0 + l - 2, e[i][0], e[i][1]);
                rec(l + 1);
                S = keep;
            }
        };
        rec(3);
    }
    FREE = m0;
    double mn = 1e18;
    string ex;
    long cnt = 0, neg = 0, single = 0, sumneg = 0, job = 0;
    const int root = 0;
    for (auto &T0 : sh) {
        int eT[99][2];
        int kT = edges(T0, eT);
        map<string, int> seen;
        for (int ie = 0; ie < kT; ie++) {
            Tree T = with_chain(T0, eT[ie][0], eT[ie][1], n);
            if (seen[ucanon(T)]++)
                continue;
            if ((job++ % np) != part)
                continue;
            auto ch = cherries(T, one);
            int nq = ch.size();
            struct Gp {
                int A, t, w0, w1;
                double N;
            };
            vector<Gp> G;
            vector<vector<St>> gs;
            int W = 0;
            int o[MAXM][3];
            int cnt0 = T.post(root, o);
            for (int q = -1; q < nq; q++) {
                vector<vector<St>> L(2 * m);
                for (int l = 0; l < m; l++) {
                    uint64_t B = 1ull << l;
                    if (q >= 0 && (l == ch[q].i || l == ch[q].j))
                        L[l] = {{B, B, 0, 1, 1}};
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
                for (int i = 0; i < cnt0; i++)
                    L[o[i][0]] = join(L[o[i][1]], L[o[i][2]]);
                auto all = join(L[T.nb[root][0]], L[root]);
                vector<vector<St>> g(K + 1);
                const uint64_t top = 1ull << (q >= 0 && (ch[q].i == n - 1 || ch[q].j == n - 1) ? n - 3 : n - 1);
                for (auto &s : all)
                    if (s.a & top)
                        g[s.t].push_back(s); // one of each complementary pair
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
            for (auto &S0 : allS) {
                int eS[99][2];
                int kS = edges(S0, eS);
                for (int f = 0; f < 2 * kS; f++) {
                    Tree S = with_chain(S0, eS[f / 2][f & 1], eS[f / 2][1 - (f & 1)], n);
                    cnt++;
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
                    double D[12][3] = {{0}};
                    for (size_t q = 0; q < G.size(); q++)
                        D[G[q].A][G[q].t] = 2 * ((double)_mm512_reduce_add_epi64(acc[q]) - G[q].t * G[q].N);
                    if (D[0][1] == 0)
                        continue;
                    double best = -1e18, sum = 0;
                    bool bad = false;
                    for (int q = 0; q < nq; q++) {
                        if (D[q + 1][1] == 0)
                            continue;
                        double e1 = D[0][1] - D[q + 1][1], e2 = D[0][2] - D[q + 1][2] - 2 * D[q + 1][1];
                        double g = e1 * ord.M[1][1] + e2 * ord.M[1][2];
                        if (g < 0)
                            bad = true;
                        sum += g;
                        best = max(best, g);
                    }
                    if (best < -1e17)
                        continue;
                    single += bad;
                    if (best < 0)
                        neg++;
                    if (sum < 0)
                        sumneg++;
                    if (best < mn) {
                        mn = best;
                        ex = "T=" + show(T, one) + " S=" + show(S, one);
                    }
                }
            }
        }
    }
    printf("m0=%d N=%d part %d/%d: %ld pairs, some cherry negative %ld, all suitable cherries negative %ld, sum over suitable "
           "cherries negative %ld, smallest best gain %g\n  %s\n  %.0f s\n",
           m0, N, part, np, cnt, single, neg, sumneg, mn, ex.c_str(),
           chrono::duration<double>(chrono::steady_clock::now() - t0).count());
}
