// vmc n seconds seed steps minmissing mode : search for small M' = 3 (<m>_{W^2} - (2n-7)/6) - <W^3>/(2 <W^2>), m = (s+t)/2, W = s - t,
// averages over a fixed sample of 2^LG random colourings (a second, larger sample re-evaluates the best pair).
// minmissing: S must miss at least that many edges of T.  mode 0 random start, 1 start from many small places on a common tree
#include "dbl.h"
struct Sample {
    int n; size_t W; vector<V> leaf; int L;
    Sample(int n_, int lg, uint64_t seed) : n(n_), W((size_t)1 << (lg - 9)) { leaf.resize(2 * n * W); Rng r(seed); for (int l = 0; l < n; l++) for (size_t x = 0; x < 8 * W; x++) { uint64_t c = r(); ((uint64_t *)&leaf[2 * l * W])[x] = c; ((uint64_t *)&leaf[(2 * l + 1) * W])[x] = ~c; } }
    void count(const Tree &t, vector<V> &p) { int o[MAXM][3], c = t.post(0, o); const size_t B = 8; V loc[2 * MAXM][2][B]; p.resize(6 * W);
        for (size_t w0 = 0; w0 < W; w0 += B) { for (size_t w = 0; w < B; w++) for (int b = 0; b < 6; b++) p[6 * (w0 + w) + b] = _mm512_setzero_si512(); auto A = [&](int x, int s) -> const V * { return x < n ? &leaf[(2 * x + s) * W + w0] : loc[x][s]; };
            for (int i = 0; i <= c; i++) { int x = i < c ? o[i][1] : 0, y = i < c ? o[i][2] : t.nb[0][0]; const V *a1 = A(x, 0), *b1 = A(x, 1), *a2 = A(y, 0), *b2 = A(y, 1);
                for (size_t w = 0; w < B; w++) { V i0 = _mm512_and_si512(a1[w], a2[w]), i1 = _mm512_and_si512(b1[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); if (i < c) { loc[o[i][0]][0][w] = _mm512_or_si512(i0, u); loc[o[i][0]][1][w] = _mm512_or_si512(i1, u); }
                    V *q = &p[6 * (w0 + w)]; for (int b = 0; b < 6; b++) { V k = _mm512_and_si512(q[b], u); q[b] = _mm512_xor_si512(q[b], u); u = k; } } } } }
    double value(const vector<V> &pt, const vector<V> &ps) { long s2 = 0, s3 = 0, sm = 0; const V one = _mm512_set1_epi8(1);
        for (size_t w = 0; w < W; w++) { uint64_t a[6][8], b[6][8]; for (int i = 0; i < 6; i++) { _mm512_storeu_si512(a[i], pt[6 * w + i]); _mm512_storeu_si512(b[i], ps[6 * w + i]); }
            for (int q = 0; q < 8; q++) { V t = _mm512_setzero_si512(), s = t; for (int i = 0; i < 6; i++) { t = _mm512_add_epi8(t, _mm512_maskz_set1_epi8(a[i][q], 1 << i)); s = _mm512_add_epi8(s, _mm512_maskz_set1_epi8(b[i][q], 1 << i)); }
                V d = _mm512_sub_epi8(s, t), ab = _mm512_abs_epi8(d), sum = _mm512_add_epi8(s, t); // s^2, m s^2, s^3 through 16 bit products
                V d2l = _mm512_mullo_epi16(_mm512_cvtepi8_epi16(_mm512_castsi512_si256(ab)), _mm512_cvtepi8_epi16(_mm512_castsi512_si256(ab))), d2h = _mm512_mullo_epi16(_mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(ab, 1)), _mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(ab, 1)));
                V sl = _mm512_cvtepi8_epi16(_mm512_castsi512_si256(sum)), sh = _mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(sum, 1)), dl = _mm512_cvtepi8_epi16(_mm512_castsi512_si256(d)), dh = _mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(d, 1)), o16 = _mm512_set1_epi16(1);
                s2 += _mm512_reduce_add_epi32(_mm512_add_epi32(_mm512_madd_epi16(d2l, o16), _mm512_madd_epi16(d2h, o16))); sm += _mm512_reduce_add_epi32(_mm512_add_epi32(_mm512_madd_epi16(d2l, sl), _mm512_madd_epi16(d2h, sh))); s3 += _mm512_reduce_add_epi32(_mm512_add_epi32(_mm512_madd_epi16(d2l, dl), _mm512_madd_epi16(d2h, dh))); } }
        (void)one; if (s2 == 0) return 99; return 3 * ((double)sm / 2 / s2 - (2.0 * n - 7) / 6) - 0.5 * s3 / s2; }
};
static vector<uint64_t> splits(const Tree &a) { int o[MAXM][3], c = a.post(0, o); vector<uint64_t> cl(2 * a.m, 0), r; for (int l = 0; l < a.m; l++) cl[l] = 1ull << l; for (int i = 0; i < c; i++) { cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; if (i < c - 1) r.push_back(cl[o[i][0]]); } sort(r.begin(), r.end()); return r; }
static int missing(const Tree &t, const Tree &u) { auto a = splits(t), b = splits(u); vector<uint64_t> d; set_difference(a.begin(), a.end(), b.begin(), b.end(), back_inserter(d)); return d.size(); }
int main(int, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]), mm = atoi(v[5]), mode = atoi(v[6]), w1[MAXM]; for (int &x : w1) x = 1; int lg = 18; Sample A(n, lg, 77), Big(n, 21, 5); vector<V> pt, ps, p2; uniform_real_distribution<double> U(0, 1);
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }; double glob = 99; string line; Tree bT, bS; long ev = 0, runs = 0;
    while (el() < secs) { runs++; Tree T = random_tree(n, r), S = T;
        if (mode == 1) { // places ((2,2),2) at the tips of a random common tree
            int k = n / 6, m = n - 5 * k; Tree c = random_tree(max(m, 3), r); string s = show(c, nullptr), a, b; int next = max(m, 3); size_t i = 0; while (i < s.size()) { if (isdigit(s[i])) { int x = 0; while (i < s.size() && isdigit(s[i])) x = 10 * x + s[i++] - '0'; if (x < k && next + 5 <= n) { string p = "(" + to_string(x) + "," + to_string(next) + ")", q = "(" + to_string(next + 1) + "," + to_string(next + 2) + ")", z = "(" + to_string(next + 3) + "," + to_string(next + 4) + ")"; next += 5; a += "((" + p + "," + q + ")," + z + ")"; b += "((" + p + "," + z + ")," + q + ")"; } else { a += to_string(x); b += to_string(x); } } else { a += s[i]; b += s[i]; i++; } } T = parse(a, n); S = parse(b, n); if (next != n) { mode = 0; runs--; continue; } }
        else { if (U(r) < .4) S = random_tree(n, r); for (int i = 0; i < 200 && missing(T, S) < mm; i++) spr(S, r, U(r) < .5); }
        A.count(T, pt); A.count(S, ps); double cur = A.value(pt, ps);
        for (int it = 0; it < steps && el() < secs; it++) { double temp = (mode ? .05 : .3) * pow(.01, (double)it / steps); Tree S2 = S, T2 = T; int w = r() % 3; uint64_t sd = r(); // T, S, or the same move in both
            auto mv = [&](Tree &X, Rng &q) { double p = (q() >> 11) * 0x1p-53; if (p < .4) spr(X, q, true); else if (p < .7) spr(X, q); else swap_leaves(X, q() % n, q() % n); };
            if (w == 0) mv(T2, r); else if (w == 1) mv(S2, r); else { int x = r() % n, y = r() % n; swap_leaves(T2, x, y); swap_leaves(S2, x, y); }
            if (missing(T2, S2) < mm) continue; vector<V> *a = &pt, *b = &ps; vector<V> qa, qb; if (w != 1) { A.count(T2, qa); a = &qa; } if (w != 0) { A.count(S2, qb); b = &qb; } double x = A.value(*a, *b); ev++; (void)sd;
            if (x <= cur || U(r) < exp((cur - x) / temp)) { cur = x; T = T2; S = S2; if (a == &qa) pt.swap(qa); if (b == &qb) ps.swap(qb); if (x < glob) { glob = x; bT = T; bS = S; } } }
    }
    Big.count(bT, pt); Big.count(bS, ps); printf("n=%d missing>=%d mode %d small sample %.4f, 2^21 sample %.4f, missing %d, T=%s S=%s (runs %ld evals %ld)\n", n, mm, mode, glob, Big.value(pt, ps), missing(bT, bS), show(bT, w1).c_str(), show(bS, w1).c_str(), runs, ev);
}
