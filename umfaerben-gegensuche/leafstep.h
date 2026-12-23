// Sum over all leaves y of W_y (undecided places of S minus undecided places of T) and the lead, level by level.
// W_y counts colourings of the leaves other than y, up to swapping colours, by the number of changes in T - y.
//   lead[k] = sum over colourings x with t(x) = k of s(x) - k
//   dist[k] = sum over y of  #(S - y undecided at y) - #(T - y undecided at y),  over colourings of T - y with k - 1 changes
#pragma once
#include "trees.h"
struct LeafStep {
    int n, Kmax, W = 0, kc;
    vector<V> leafMem, TA, TU, up, down;
    vector<int> cls;
    vector<double> size;
    Orders ord;
    double lead[DEG + 2], dist[DEG + 2];
    static inline V AND(V a, V b) { return _mm512_and_si512(a, b); }
    static inline V OR(V a, V b) { return _mm512_or_si512(a, b); }
    static inline V ANDN(V a, V b) { return _mm512_andnot_si512(a, b); } // ~a & b
    V *A[2 * MAXM], *B[2 * MAXM];
    LeafStep(const Tree &T, int kmax) : n(T.m), Kmax(kmax), ord(T.m) {
        const int root = 0;
        int o[MAXM][3], cnt = T.post(root, o);
        vector<vector<uint32_t>> by(DEG + 2);
        // depth first over leaf colours would prune, plain enumeration is enough here
        uint8_t M[2 * MAXM];
        for (uint32_t x = 0; x < (1u << (n - 1)); x++) {
            uint32_t col = x << 1;
            for (int l = 0; l < n; l++) M[l] = col >> l & 1 ? 2 : 1;
            int t = 0;
            for (int i = 0; i < cnt; i++) {
                int z = M[o[i][1]] & M[o[i][2]];
                if (!z) { t++; z = 3; }
                M[o[i][0]] = z;
            }
            if (!(M[T.nb[root][0]] & 1)) t++;
            if (t <= Kmax) by[t].push_back(col);
        }
        size.assign(DEG + 2, 0);
        for (int t = 0; t <= Kmax; t++) { size[t] = by[t].size(); for (size_t i = 0; i < (by[t].size() + 63) / 64; i++) cls.push_back(t); }
        W = (cls.size() + 7) / 8;
        while ((int)cls.size() < 8 * W) cls.push_back(DEG + 1);
        leafMem.assign((size_t)2 * n * W, _mm512_set1_epi64(-1)); // padding: every leaf absent, all messages undecided
        for (int l = 0; l < n; l++) { A[l] = &leafMem[(size_t)2 * l * W]; B[l] = A[l] + W; }
        size_t pos = 0;
        for (int t = 0; t <= Kmax; t++) {
            for (uint32_t col : by[t]) {
                for (int l = 0; l < n; l++) ((uint64_t *)(col >> l & 1 ? A[l] : B[l]))[pos / 64] &= ~(1ull << (pos % 64));
                pos++;
            }
            pos = (pos + 63) / 64 * 64;
        }
        up.resize((size_t)2 * n * W); down.resize((size_t)4 * n * W); acc.resize(W); accW.resize(W);
        TA.resize((size_t)n * W); TU.resize((size_t)n * W);
        sweep(T, [&](int l, const V *a, const V *b) { for (int w = 0; w < W; w++) { V u = AND(a[w], b[w]); TU[(size_t)l * W + w] = u; TA[(size_t)l * W + w] = OR(ANDN(b[w], AND(a[w], ANDN(B[l][w], A[l][w]))), ANDN(a[w], AND(b[w], ANDN(A[l][w], B[l][w])))); } });
    }
    vector<V> acc, accW;
    // calls f(leaf, incoming message a, b); acc = number of changes per word
    template <class Fn> void sweep(const Tree &S, Fn f) {
        const int root = 0;
        int o[MAXM][3], c = S.post(root, o);
        V *DA[2 * MAXM], *DB[2 * MAXM];
        for (int i = 0; i < c; i++) { A[o[i][0]] = &up[(size_t)2 * i * W]; B[o[i][0]] = A[o[i][0]] + W; }
        for (int w = 0; w < W; w++) acc[w] = _mm512_setzero_si512();
        for (int i = 0; i < c; i++) {
            V *a1 = A[o[i][1]], *b1 = B[o[i][1]], *a2 = A[o[i][2]], *b2 = B[o[i][2]], *ao = A[o[i][0]], *bo = B[o[i][0]];
            for (int w = 0; w < W; w++) { V i0 = AND(a1[w], a2[w]), i1 = AND(b1[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); ao[w] = OR(i0, u); bo[w] = OR(i1, u); acc[w] = _mm512_add_epi64(acc[w], _mm512_popcnt_epi64(u)); }
        }
        int top = S.nb[root][0];
        for (int w = 0; w < W; w++) { V i0 = AND(A[top][w], A[root][w]), i1 = AND(B[top][w], B[root][w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); acc[w] = _mm512_add_epi64(acc[w], _mm512_popcnt_epi64(u)); }
        f(root, A[top], B[top]);
        DA[top] = A[root]; DB[top] = B[root];
        int nd = 0;
        for (int i = c - 1; i >= 0; i--) for (int q = 1; q < 3; q++) {
            int ch = o[i][q], sib = o[i][3 - q]; V *da = DA[o[i][0]], *db = DB[o[i][0]], *a2 = A[sib], *b2 = B[sib], *ao = &down[(size_t)2 * nd * W], *bo = ao + W; nd++;
            for (int w = 0; w < W; w++) { V i0 = AND(da[w], a2[w]), i1 = AND(db[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); ao[w] = OR(i0, u); bo[w] = OR(i1, u); }
            DA[ch] = ao; DB[ch] = bo;
            if (ch < n) f(ch, ao, bo);
        }
    }
    void eval(const Tree &S) {
        for (auto &x : accW) x = _mm512_setzero_si512();
        sweep(S, [&](int l, const V *a, const V *b) {
            const V *ta = &TA[(size_t)l * W], *tu = &TU[(size_t)l * W];
            for (int w = 0; w < W; w++) {
                V u = AND(a[w], b[w]);
                // S decided and the leaf agrees: exactly one colour in the message and it is the colour of l
                V ag = ANDN(u, OR(AND(a[w], A[l][w]), AND(b[w], B[l][w])));
                accW[w] = _mm512_add_epi64(accW[w], _mm512_sub_epi64(_mm512_popcnt_epi64(AND(ta[w], u)), _mm512_popcnt_epi64(AND(tu[w], ag))));
            }
        });
        double s[DEG + 2] = {0}, d[DEG + 2] = {0};
        const long *x = (const long *)acc.data(), *y = (const long *)accW.data();
        for (int i = 0; i < 8 * W; i++) { s[cls[i]] += x[i]; d[cls[i]] += y[i]; }
        for (int k = 0; k <= DEG; k++) { lead[k] = k <= Kmax ? s[k] - k * size[k] : 0; dist[k] = k >= 1 && k - 1 <= Kmax ? d[k - 1] : 0; }
    }
};
