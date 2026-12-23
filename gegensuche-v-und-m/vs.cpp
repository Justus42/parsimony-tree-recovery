// vs n seconds seed steps exponent kmin kmax [c]: anneal over pairs (T,S) for a rise of G_K = F_K / [w^K] u^e
// Value = max over kmin <= K <= kmax of (K+1)(ln G_{K+1} - ln G_K); above 0 is a violation.  Leaves 0..c-1 stand for cherries.
// exponent < 0 means n - 2.  All colourings are counted exactly; only F and G use long double.
// The program also keeps the smallest M = sum (3j+8-n) r_j / sum r_j, the smallest F_K and any failure of P+.
#include "dbl.h"
typedef long double LD;
const int KM = 60;
struct Count {
    int n; size_t W; vector<V> leaf, buf, mask, P, acc; vector<V> one; int tm = 0; vector<double> N;
    Count(int n_) : n(n_), W((size_t)1 << max(0, n_ - 10)) {
        leaf.resize(2 * n * W); buf.resize(2 * n * W); P.resize(4 * W);
        static const uint64_t pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
        for (int l = 0; l < n; l++) for (size_t x = 0; x < 8 * W; x++) { uint64_t c = l == n - 1 ? 0 : l < 6 ? pat[l] : (x >> (l - 6) & 1) ? ~0ull : 0; ((uint64_t *)&leaf[2 * l * W])[x] = c; ((uint64_t *)&leaf[(2 * l + 1) * W])[x] = ~c; }
    }
    // blockwise (cache friendly) length of t as four bit planes
    void planes(const Tree &t, vector<V> &p) {
        int o[MAXM][3], c = t.post(0, o); const V all = _mm512_set1_epi64(-1); (void)all; size_t B = min<size_t>(W, 16); V loc[2 * MAXM][2][16];
        for (size_t w0 = 0; w0 < W; w0 += B) {
            for (size_t w = 0; w < B; w++) for (int b = 0; b < 4; b++) p[4 * (w0 + w) + b] = _mm512_setzero_si512();
            auto A = [&](int x, int s) -> const V * { return x < n ? &leaf[(2 * x + s) * W + w0] : loc[x][s]; };
            for (int i = 0; i <= c; i++) {
                int x = i < c ? o[i][1] : 0, y = i < c ? o[i][2] : t.nb[0][0]; const V *a1 = A(x, 0), *b1 = A(x, 1), *a2 = A(y, 0), *b2 = A(y, 1); V *z0 = i < c ? loc[o[i][0]][0] : nullptr, *z1 = i < c ? loc[o[i][0]][1] : nullptr;
                for (size_t w = 0; w < B; w++) {
                    V i0 = _mm512_and_si512(a1[w], a2[w]), i1 = _mm512_and_si512(b1[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03);
                    if (z0) { z0[w] = _mm512_or_si512(i0, u); z1[w] = _mm512_or_si512(i1, u); }
                    V *q = &p[4 * (w0 + w)]; for (int b = 0; b < 4; b++) { V k = _mm512_and_si512(q[b], u); q[b] = _mm512_xor_si512(q[b], u); u = k; }
                }
            }
        }
    }
    void setT(const Tree &T) { // mask[k*W + w]: colourings with t = k
        planes(T, P); tm = n / 2; mask.resize((tm + 1) * W); N.assign(tm + 1, 0); const V all = _mm512_set1_epi64(-1);
        for (size_t w = 0; w < W; w++) for (int k = 0; k <= tm; k++) { V m = all; for (int b = 0; b < 4; b++) m = _mm512_and_si512(m, k >> b & 1 ? P[4 * w + b] : _mm512_xor_si512(P[4 * w + b], all)); mask[w * (tm + 1) + k] = m; N[k] += _mm512_reduce_add_epi64(_mm512_popcnt_epi64(m)); }
    }
    void lead(const Tree &S, LD *D) { // sum over colourings up to swapping colours
        planes(S, P); vector<V> a(tm + 1, _mm512_setzero_si512());
        for (size_t w = 0; w < W; w++) for (int k = 1; k <= tm; k++) { V m = mask[w * (tm + 1) + k], s = _mm512_setzero_si512(); for (int b = 0; b < 4; b++) s = _mm512_add_epi64(s, _mm512_slli_epi64(_mm512_popcnt_epi64(_mm512_and_si512(m, P[4 * w + b])), b)); a[k] = _mm512_add_epi64(a[k], s); }
        D[0] = 0; double f = n < 10 ? pow(0.5, 10 - n) : 1; for (int k = 1; k <= tm; k++) D[k] = (LD)(_mm512_reduce_add_epi64(a[k]) - (long long)(k * N[k])) * f;
    }
};
LD g(int m, LD a) { if (m == 0) return 1; LD p = a / m; for (int i = 1; i < m; i++) p *= (3 * m + a - 2 * i) / i; return p; }
int main(int c_, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]); LD e = atof(v[5]); if (e < 0) e = n - 2; int k0 = atoi(v[6]), k1 = atoi(v[7]), dc = c_ > 8 ? atoi(v[8]) : 0, m = n - dc;
    vector<vector<LD>> C(KM + 1, vector<LD>(n / 2 + 1, 0)); vector<LD> lb(KM + 1); for (int K = 0; K <= KM; K++) { lb[K] = logl(g(K, e)); for (int j = 0; j <= min(K, n / 2); j++) C[K][j] = g(K - j, 3 * j + 8 - n); }
    Count A(n); vector<V> mk; int w1[MAXM]; for (int &x : w1) x = 1; long evals = 0, runs = 0, viol = 0, badP = 0; int bk = 0; double minM = 1e9; string sM, sP; LD F[KM + 1], R[MAXM];
    auto name = [&](const Tree &T, const Tree &S) { return "T=" + show(doubled(T, dc), w1) + " S=" + show(doubled(S, dc), w1); };
    auto value = [&](const Tree &T, const Tree &S0) -> double {
        evals++; Tree S = doubled(S0, dc); LD D[MAXM]; A.lead(S, D); if (D[1] == 0) return -99; LD s = 0, mm = 0, tot = 0; int J = n / 2 - 1; for (int j = 0; j <= J; j++) { s += D[j + 1]; R[j] = s; mm += (3 * j + 8 - n) * s; tot += s; }
        if (mm / tot < minM) { minM = mm / tot; sM = name(T, S0); } if (mm <= 0) badP++;
        for (int K = 0; K <= KM; K++) { F[K] = 0; for (int j = 0; j <= min(K, J); j++) F[K] += R[j] * C[K][j]; if (F[K] <= 0) { badP++; if (sP.empty()) sP = name(T, S0); return 50; } }
        double b = -99; for (int K = k0; K <= min(k1, KM - 1); K++) { double x = (K + 1) * (logl(F[K + 1] / F[K]) - lb[K + 1] + lb[K]); if (x > b) { b = x; bk = K; } } if (b > 1e-9) viol++; return b; };
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1); double glob = -98; string line;
    while (el() < secs) {
        runs++; Tree T = random_tree(m, r), S = U(r) < 0.5 ? random_tree(m, r) : T; for (int i = 1 + r() % 4; i; i--) spr(S, r, U(r) < 0.4); A.setT(doubled(T, dc)); double cur = value(T, S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.3 * pow(0.01, (double)it / steps); Tree S2 = S, T2 = T; bool tm = U(r) < 0.25; Tree &X = tm ? T2 : S2;
            for (int q = U(r) < 0.2 ? 2 : 1; q; q--) { double p = U(r); if (p < 0.35) spr(X, r, true); else if (p < 0.75) spr(X, r); else swap_leaves(X, r() % m, r() % m); }
            if (tm) { swap(A.mask, mk); auto oN = A.N; A.setT(doubled(T2, dc)); double x = value(T2, S2); if (x >= cur || U(r) < exp((x - cur) / temp)) { cur = x; T = T2; } else { swap(A.mask, mk); A.N = oN; } }
            else { double x = value(T2, S2); if (x >= cur || U(r) < exp((x - cur) / temp)) { cur = x; S = S2; } }
            if (cur > glob + 1e-9) { glob = cur; value(T, S); char b[200]; sprintf(b, "%+.5f at K=%d t=%.0f F=%.0Lf %.0Lf %.1Lf %.1Lf ", cur, bk, el(), F[0], F[1], F[2], F[3]); line = string(b) + name(T, S); }
        }
    }
    printf("n=%d e=%.0Lf K %d-%d c=%d best %s\n   runs %ld evals %ld violations %ld, F_K<=0 or M<=0: %ld %s, smallest M %.4f %s\n", n, e, k0, k1, dc, line.c_str(), runs, evals, viol, badP, sP.c_str(), minM, sM.c_str());
}
