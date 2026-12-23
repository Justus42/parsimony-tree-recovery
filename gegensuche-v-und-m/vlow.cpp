// vlow n seconds seed steps : largest F_2/F_1 (the rise of G between K = 1 and 2), n up to 60.
// V with exponent e fails at K = 1 exactly if F_2/F_1 > (e+4)/2.  Colourings with t <= 3 are listed as cut sets of T.
#include "dbl.h"
struct Low {
    int n, W = 0; vector<V> mem, buf; V *A[2 * MAXM], *B[2 * MAXM]; vector<int> cls; double cnt[4] = {0}; double F[3];
    Low(const Tree &T) : n(T.m) {
        int o[MAXM][3], c = T.post(0, o); vector<uint64_t> cl(2 * n, 0), E; for (int l = 0; l < n; l++) cl[l] = 1ull << l; for (int l = 1; l < n; l++) E.push_back(cl[l]);
        for (int i = 0; i < c; i++) { cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; E.push_back(cl[o[i][0]]); }
        vector<uint64_t> lev[4], st; lev[0] = {0};
        for (int k = 1; k <= 3; k++) { auto &v = lev[k]; for (uint64_t x : lev[k - 1]) for (uint64_t y : E) v.push_back(x ^ y); sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end()); for (int q = 0; q < k; q++) { vector<uint64_t> d; set_difference(v.begin(), v.end(), lev[q].begin(), lev[q].end(), back_inserter(d)); v = d; }
            cnt[k] = v.size(); size_t z = 0; for (uint64_t y : v) { st.push_back(y); if (z++ % 64 == 0) cls.push_back(k); } while (st.size() % 64) st.push_back(~0ull); }
        W = (cls.size() + 7) / 8; while ((int)cls.size() < 8 * W) { cls.push_back(0); for (int i = 0; i < 64; i++) st.push_back(~0ull); }
        mem.assign((size_t)2 * n * W, _mm512_set1_epi64(-1)); buf.resize((size_t)2 * n * W); for (int l = 0; l < n; l++) { A[l] = &mem[(size_t)2 * l * W]; B[l] = A[l] + W; }
        for (size_t p = 0; p < st.size(); p++) { if (st[p] == ~0ull) continue; for (int l = 0; l < n; l++) ((uint64_t *)(st[p] >> l & 1 ? A[l] : B[l]))[p / 64] &= ~(1ull << (p % 64)); }
    }
    double eval(const Tree &S) { // padding: all leaves undecided, costs nothing
        int o[MAXM][3], c = S.post(0, o); double a[4] = {0}; const int Bl = 8; V loc[2 * MAXM][2][Bl];
        for (int w0 = 0; w0 < W; w0 += Bl) { int m = min(Bl, W - w0); V acc[Bl]; for (int w = 0; w < m; w++) acc[w] = _mm512_setzero_si512();
            auto P = [&](int x, int s) -> const V * { return x < n ? (s ? B[x] : A[x]) + w0 : loc[x][s]; };
            for (int i = 0; i <= c; i++) { int x = i < c ? o[i][1] : 0, y = i < c ? o[i][2] : S.nb[0][0]; const V *a1 = P(x, 0), *b1 = P(x, 1), *a2 = P(y, 0), *b2 = P(y, 1);
                for (int w = 0; w < m; w++) { V i0 = _mm512_and_si512(a1[w], a2[w]), i1 = _mm512_and_si512(b1[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); if (i < c) { loc[o[i][0]][0][w] = _mm512_or_si512(i0, u); loc[o[i][0]][1][w] = _mm512_or_si512(i1, u); } acc[w] = _mm512_add_epi64(acc[w], _mm512_popcnt_epi64(u)); } }
            const long *q = (const long *)acc; for (int i = 0; i < 8 * m; i++) a[cls[8 * w0 + i]] += q[i]; }
        double r0 = a[1] - cnt[1], r1 = r0 + a[2] - 2 * cnt[2], r2 = r1 + a[3] - 3 * cnt[3]; if (r0 == 0) return -99; double a0 = 8 - n, a1 = 11 - n; F[0] = r0; F[1] = r1 + a0 * r0; F[2] = r2 + a1 * r1 + a0 * (a0 + 4) / 2 * r0; return F[1] <= 0 ? 1e9 : F[2] / F[1];
    }
};
int main(int, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]), w1[MAXM]; for (int &x : w1) x = 1; long evals = 0, runs = 0, viol = 0; double glob = -98; string line; double bound = (n + 2) / 2.0;
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }; uniform_real_distribution<double> U(0, 1);
    while (el() < secs) {
        runs++; Tree T = random_tree(n, r), S = U(r) < 0.5 ? random_tree(n, r) : T; for (int i = 1 + r() % 3; i; i--) spr(S, r, U(r) < 0.3); Low *L = new Low(T); double cur = L->eval(S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.04 * n * pow(0.01, (double)it / steps); Tree S2 = S, T2 = T; bool tm = U(r) < 0.1; Tree &X = tm ? T2 : S2; for (int q = U(r) < 0.2 ? 2 : 1; q; q--) { double p = U(r); if (p < 0.35) spr(X, r, true); else if (p < 0.75) spr(X, r); else swap_leaves(X, r() % n, r() % n); }
            Low *L2 = tm ? new Low(T2) : L; double x = L2->eval(S2); evals++; if (x > bound + 1e-9) viol++;
            if (x >= cur || U(r) < exp((x - cur) / temp)) { cur = x; S = S2; T = T2; if (tm) { delete L; L = L2; } if (x > glob + 1e-9) { glob = x; L->eval(S); char b[200]; sprintf(b, "%.4f t=%.0f F=%.0f %.0f %.1f ", x, el(), L->F[0], L->F[1], L->F[2]); line = string(b) + "T=" + show(T, w1) + " S=" + show(S, w1); } } else if (tm) delete L2;
        }
        delete L;
    }
    printf("n=%d V bound %.1f largest F2/F1 %s\n   runs %ld evals %ld violations %ld\n", n, bound, line.c_str(), runs, evals, viol);
}
