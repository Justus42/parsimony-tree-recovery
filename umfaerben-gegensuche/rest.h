// The remainder Br of theorem 2 (gemeinsame-kirsche) for every end ((i,j),l) of T, all orders in w.
//   Br = F(T,S) - F(T-ij,S-ij) - 2w F(T-ijl,S-ijl)
// Removed leaves send the neutral message.  Counts are exact, only the change to orders in w uses doubles.
#pragma once
#include "trees.h"
struct End { int i, j, l; };
inline vector<End> ends(const Tree &T) { // cherry {i,j} whose neighbour is a leaf l, or a cherry of which l is the smaller leaf
    vector<End> r;
    int n = T.m;
    for (int v = n; v < T.size(); v++) {
        int a[3], k = 0, p = -1;
        for (int q = 0; q < 3; q++) if (T.nb[v][q] < n) a[k++] = T.nb[v][q]; else p = T.nb[v][q];
        if (k != 2) continue;
        int leaf = -1, other = -1;
        for (int q = 0; q < 3; q++) {
            int x = T.nb[p][q];
            if (x == v) continue;
            if (x < n) leaf = x;
            else { int b[3], m = 0; for (int s = 0; s < 3; s++) if (T.nb[x][s] < n) b[m++] = T.nb[x][s]; if (m == 2) other = other < 0 ? min(b[0], b[1]) : min(other, min(b[0], b[1])); }
        }
        if (leaf >= 0) r.push_back({a[0], a[1], leaf});
        else if (other >= 0) r.push_back({a[0], a[1], other});
    }
    return r;
}
struct Rest {
    int n, W;
    vector<V> leaf, buf, P, Q;
    vector<V> one;
    Orders o0, o2, o3;
    Rest(int n_) : n(n_), W(1 << max(0, n_ - 10)), o0(n_), o2(n_ - 2), o3(n_ - 3) {
        leaf.resize((size_t)2 * n * W); buf.resize((size_t)2 * n * W); P.resize(4 * W); Q.resize(4 * W); one.assign(2 * W, _mm512_set1_epi64(-1));
        static const uint64_t pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
        for (int l = 0; l < n; l++) for (size_t x = 0; x < (size_t)8 * W; x++) {
            uint64_t c = l == n - 1 ? 0 : l < 6 ? pat[l] : (x >> (l - 6) & 1) ? ~0ull : 0;
            ((uint64_t *)&leaf[(size_t)2 * l * W])[x] = c; ((uint64_t *)&leaf[(size_t)(2 * l + 1) * W])[x] = ~c;
        }
    }
    void planes(const Tree &t, uint32_t gone, V *p) {
        V *A[2 * MAXM]; int o[MAXM][3], c = t.post(0, o);
        for (int l = 0; l < n; l++) A[l] = gone >> l & 1 ? one.data() : &leaf[(size_t)2 * l * W];
        for (int i = 0; i < c; i++) A[o[i][0]] = &buf[(size_t)2 * i * W];
        for (int w = 0; w < 4 * W; w++) p[w] = _mm512_setzero_si512();
        for (int i = 0; i <= c; i++) {
            const V *x = i < c ? A[o[i][1]] : A[0], *y = i < c ? A[o[i][2]] : A[t.nb[0][0]]; V *z = i < c ? A[o[i][0]] : nullptr;
            for (int w = 0; w < W; w++) {
                V i0 = _mm512_and_si512(x[w], y[w]), i1 = _mm512_and_si512(x[W + w], y[W + w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03);
                if (z) { z[w] = _mm512_or_si512(i0, u); z[W + w] = _mm512_or_si512(i1, u); }
                for (int b = 0; b < 4; b++) { V &q = p[b * W + w]; V k = _mm512_and_si512(q, u); q = _mm512_xor_si512(q, u); u = k; }
            }
        }
    }
    void lead(const Tree &T, const Tree &S, uint32_t gone, double *D) { // sum over all colourings of the present leaves
        planes(T, gone, P.data()); planes(S, gone, Q.data());
        double f = (n < 10 ? pow(0.5, 10 - n) : 1) * 2 * pow(0.5, __builtin_popcount(gone)); const V all = _mm512_set1_epi64(-1);
        for (int k = 0; k <= DEG; k++) {
            D[k] = 0; if (k > n / 2) continue; long s = 0;
            for (int w = 0; w < W; w++) {
                V m = all; for (int b = 0; b < 4; b++) m = _mm512_and_si512(m, k >> b & 1 ? P[b * W + w] : _mm512_xor_si512(P[b * W + w], all));
                if (_mm512_test_epi64_mask(m, m) == 0) continue;
                for (int b = 0; b < 4; b++) s += _mm512_reduce_add_epi64(_mm512_popcnt_epi64(_mm512_and_si512(m, Q[b * W + w]))) << b;
                s -= k * _mm512_reduce_add_epi64(_mm512_popcnt_epi64(m));
            }
            D[k] = s * f;
        }
    }
    double F[JMAX + 1], F2[JMAX + 1], F3[JMAX + 1], Br[2 * MAXM][JMAX + 1], G[2 * MAXM][JMAX + 1]; vector<End> e; int ne; vector<double> C;
    bool eval(const Tree &T, const Tree &S) {
        double D[DEG + 1]; lead(T, S, 0, D); if (D[1] == 0) return false; o0.apply(D, F); ne = 0; e.clear();
        for (auto x : ends(T)) {
            uint32_t g = 1u << x.i | 1u << x.j; lead(T, S, g, D); if (D[1] == 0) continue; o2.apply(D, F2); lead(T, S, g | 1u << x.l, D); o3.apply(D, F3);
            for (int j = 0; j <= JMAX; j++) { G[ne][j] = F[j] - F2[j]; Br[ne][j] = G[ne][j] - (j ? 2 * F3[j - 1] : 0); }
            e.push_back(x); ne++;
        }
        return true;
    }
};
