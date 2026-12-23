// Compact exact-count engine: all states of (T',S') with leaves coloured or absent are sorted by (absent set, t);
// one pass of Fitch over S' then gives every D polynomial needed.  All counts are integers; orders in w use doubles.
#pragma once
#include "trees.h"
#include <map>
#include <array>
struct Engine {
    int m, n;
    vector<int> w;
    vector<Cherry> ch;
    int W;
    vector<V> mem, buf;
    V *A[2 * MAXM], *B[2 * MAXM];
    vector<int> gid;
    int ng;
    struct Gp {
        int abs, t;
        double N;
        int mult;
    };
    vector<Gp> G;
    int K; // K = highest power of z kept
    vector<vector<double>> cF;
    vector<vector<vector<double>>> cR; // coefficient of group in poly
    struct Term {
        int g, k;
        double c;
    };
    vector<Term> tF;
    vector<vector<Term>> tR;
    double subF[DEG + 1];
    vector<array<double, DEG + 1>> subR;
    Orders ord;
    int J;
    alignas(64) double Mt[DEG + 1][JMAX + 4];
    Engine(const Tree &T, const int *w_, const vector<Cherry> &c, int J_ = JMAX) : m(T.m), w(w_, w_ + T.m), ch(c), J(J_) {
        n = m;
        for (int x : w)
            n += x - 1;
        ord = Orders(n);
        K = 0;
        // list of absent sets with their roles
        vector<int> W2;
        for (int i = 0; i < m; i++)
            if (w[i] == 2)
                W2.push_back(i);
        struct Role {
            int cher, shift;
        };
        map<uint32_t, vector<Role>> sets;
        int q = W2.size();
        for (int a = 0; a < (1 << q); a++) {
            uint32_t s = 0;
            for (int i = 0; i < q; i++)
                if (a >> i & 1)
                    s |= 1u << W2[i];
            int k = __builtin_popcount(a);
            sets[s].push_back({-1, k});
            for (size_t x = 0; x < ch.size(); x++) {
                if (ch[x].j >= 0)
                    sets[s | 1u << ch[x].i | 1u << ch[x].j].push_back({(int)x, k});
                else if (s >> ch[x].i & 1)
                    sets[s].push_back({(int)x, k - 1});
            }
        }
        int o[MAXM][3];
        const int root = 0;
        int cnt = T.post(root, o);
        vector<vector<pair<uint32_t, uint32_t>>> blocks;
        tR.resize(ch.size());
        for (auto &kv : sets) {
            uint32_t s = kv.first;
            vector<int> pres;
            for (int l = 0; l < m; l++)
                if (!(s >> l & 1))
                    pres.push_back(l);
            int p = pres.size();
            if (!p)
                continue; // nothing left, D = 0
            vector<vector<uint32_t>> by(DEG + 1);
            for (uint32_t x = 0; x < (1u << (p - 1)); x++) {
                uint32_t col = 0;
                for (int i = 0; i < p - 1; i++)
                    if (x >> i & 1)
                        col |= 1u << pres[i];
                uint8_t M[2 * MAXM];
                for (int l = 0; l < m; l++)
                    M[l] = (s >> l & 1) ? 3 : (col >> l & 1) ? 2 : 1;
                int t = 0;
                for (int i = 0; i < cnt; i++) {
                    int z = M[o[i][1]] & M[o[i][2]];
                    if (!z) {
                        t++;
                        z = 3;
                    }
                    M[o[i][0]] = z;
                }
                if (!(M[T.nb[root][0]] & M[root]))
                    t++;
                by[t].push_back(col);
            }
            for (int t = 0; t <= DEG; t++)
                if (!by[t].empty()) {
                    int g = G.size();
                    G.push_back({(int)s, t, (double)by[t].size(), 2});
                    vector<pair<uint32_t, uint32_t>> b;
                    for (uint32_t c0 : by[t])
                        b.push_back({c0, s});
                    while (b.size() % 64)
                        b.push_back({0, (1u << m) - 1});
                    for (size_t i = 0; i < b.size() / 64; i++)
                        gid.push_back(g);
                    blocks.push_back(b);
                    for (auto &r : kv.second) {
                        int k = t + r.shift;
                        if (k > DEG)
                            abort();
                        K = max(K, k);
                        double c = 2.0 * (1 << r.shift);
                        if (r.cher < 0)
                            tF.push_back({g, k, c});
                        else
                            tR[r.cher].push_back({g, k, c});
                    }
                }
        }
        ng = G.size();
        W = (gid.size() + 7) / 8;
        while ((int)gid.size() < W * 8)
            gid.push_back(ng);
        mem.assign((size_t)W * 2 * m, _mm512_set1_epi64(-1));
        buf.resize((size_t)W * 2 * m);
        for (int l = 0; l < m; l++) {
            A[l] = &mem[(size_t)2 * l * W];
            B[l] = A[l] + W;
        }
        size_t pos = 0;
        for (auto &b : blocks)
            for (auto &x : b) {
                for (int l = 0; l < m; l++)
                    if (!(x.second >> l & 1)) {
                        uint64_t *pa = (uint64_t *)A[l], *pb = (uint64_t *)B[l];
                        if (x.first >> l & 1)
                            pa[pos / 64] &= ~(1ull << (pos % 64));
                        else
                            pb[pos / 64] &= ~(1ull << (pos % 64));
                    }
                pos++;
            }
        for (int k = 0; k <= DEG; k++)
            for (int j = 0; j <= JMAX; j++)
                Mt[k][j] = ord.M[j][k];
        K = min(K, DEG);
        acc.resize(ng + 1);
        G.push_back({0, 0, 0, 0});
        av.resize(W);
        subR.resize(ch.size());
        for (int k = 0; k <= DEG; k++)
            subF[k] = 0;
        for (auto &x : tF)
            subF[x.k] += x.c * G[x.g].t * G[x.g].N;
        for (size_t c = 0; c < ch.size(); c++) {
            subR[c].fill(0);
            for (auto &x : tR[c])
                subR[c][x.k] += x.c * G[x.g].t * G[x.g].N;
        }
    }
    vector<long> acc;
    vector<V> av;
    double E[DEG + 1], R[8][DEG + 1];
    alignas(64) double F[JMAX + 1], Gn[8][JMAX + 1];
    bool suit[8];
    // rooted lists: order of nodes from S.post(0)
    bool eval(const Tree &S) {
        int o[MAXM][3];
        int c = S.post(0, o);
        for (int i = 0; i < c; i++) {
            A[o[i][0]] = &buf[(size_t)2 * i * W];
            B[o[i][0]] = A[o[i][0]] + W;
        }
        for (int x = 0; x < W; x++)
            av[x] = _mm512_setzero_si512();
        for (int i = 0; i < c; i++) {
            V *a1 = A[o[i][1]], *b1 = B[o[i][1]], *a2 = A[o[i][2]], *b2 = B[o[i][2]], *ao = A[o[i][0]], *bo = B[o[i][0]];
            for (int x = 0; x < W; x++) {
                V i0 = _mm512_and_si512(a1[x], a2[x]), i1 = _mm512_and_si512(b1[x], b2[x]),
                  u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03);
                ao[x] = _mm512_or_si512(i0, u);
                bo[x] = _mm512_or_si512(i1, u);
                av[x] = _mm512_add_epi64(av[x], _mm512_popcnt_epi64(u));
            }
        }
        {
            int y = S.nb[0][0];
            for (int x = 0; x < W; x++) {
                V i0 = _mm512_and_si512(A[y][x], A[0][x]), i1 = _mm512_and_si512(B[y][x], B[0][x]),
                  u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03);
                av[x] = _mm512_add_epi64(av[x], _mm512_popcnt_epi64(u));
            }
        }
        for (auto &x : acc)
            x = 0;
        const long *al = (const long *)av.data();
        for (int i = 0; i < W * 8; i++)
            acc[gid[i]] += al[i];
        for (int k = 0; k <= DEG; k++)
            E[k] = -subF[k];
        for (auto &x : tF)
            E[x.k] += x.c * acc[x.g];
        if (E[1] == 0)
            return false;
        orders(E, F);
        for (size_t q = 0; q < ch.size(); q++) {
            double *r = R[q];
            for (int k = 0; k <= DEG; k++)
                r[k] = -subR[q][k];
            for (auto &x : tR[q])
                r[x.k] += x.c * acc[x.g];
            suit[q] = r[1] != 0;
            if (!suit[q])
                continue;
            double X[DEG + 1];
            X[0] = 0;
            for (int k = 1; k <= DEG; k++)
                X[k] = E[k] - r[k] - 2 * r[k - 1];
            orders(X, Gn[q]);
        }
        return true;
    }
    void orders(const double *X, double *out) {
        for (int j = 0; j <= J; j++)
            out[j] = 0;
        for (int k = 1; k <= K; k++) {
            double x = X[k];
            const double *mt = Mt[k];
            for (int j = 0; j <= J; j++)
                out[j] += x * mt[j];
        }
    }
};
