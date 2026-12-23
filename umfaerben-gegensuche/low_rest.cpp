// Low orders of Br for large n: only colourings with at most K changes in T are listed (cut sets of at most K edges).
// low_rest n seconds seed steps j [c | T S] : smallest mean over the suitable ends of T of Br_j / F_j, for one order j <= K - 1;
// leaves 0..c-1 stand for cherries common to T and S
#include "rest.h"
#include "dbl.h"
struct Low {
    int n, K, W = 0, nset; vector<V> mem, buf, acc; V *A[2 * MAXM], *B[2 * MAXM]; vector<int> cls; vector<double> cnt; vector<End> e; Orders o0, o2, o3;
    Low(const Tree &T, int K_) : n(T.m), K(K_), o0(T.m), o2(T.m - 2), o3(T.m - 3) {
        e = ends(T); nset = 1 + 2 * e.size(); int o[MAXM][3], c = T.post(0, o); vector<uint64_t> cl(2 * n, 0), E;
        for (int l = 0; l < n; l++) cl[l] = 1ull << l;
        for (int l = 1; l < n; l++) E.push_back(cl[l]);
        for (int i = 0; i < c; i++) { cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; E.push_back(cl[o[i][0]]); } // the last one is the edge at leaf 0
        cnt.assign(nset * (K + 1) + 1, 0); vector<pair<uint64_t, uint64_t>> st;
        vector<vector<uint64_t>> lev(K + 1); lev[0] = {0};
        for (int k = 1; k <= K; k++) { auto &v = lev[k]; for (uint64_t x : lev[k - 1]) for (uint64_t y : E) v.push_back(x ^ y); sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end()); for (int q = 0; q < k; q++) { vector<uint64_t> d; set_difference(v.begin(), v.end(), lev[q].begin(), lev[q].end(), back_inserter(d)); v = d; } }
        for (int s = 0; s < nset; s++) {
            uint64_t gone = 0; if (s) { auto x = e[(s - 1) / 2]; gone = 1ull << x.i | 1ull << x.j; if (s % 2 == 0) gone |= 1ull << x.l; }
            vector<vector<uint64_t>> v(K + 1); uint64_t full = (n == 64 ? 0 : 1ull << n) - 1, pres = full & ~gone, low = pres & -pres;
            for (int k = 0; k <= K; k++) { for (uint64_t x : lev[k]) { uint64_t y = x & pres; if (y & low) y ^= pres; v[k].push_back(y); } sort(v[k].begin(), v[k].end()); v[k].erase(unique(v[k].begin(), v[k].end()), v[k].end());
                for (int q = 0; q < k; q++) { vector<uint64_t> d; set_difference(v[k].begin(), v[k].end(), v[q].begin(), v[q].end(), back_inserter(d)); v[k] = d; } }
            for (int k = 1; k <= K; k++) { int g = s * (K + 1) + k; cnt[g] = v[k].size(); size_t z = 0; for (uint64_t y : v[k]) { st.push_back({y, gone}); if (z++ % 64 == 0) cls.push_back(g); } while (st.size() % 64) st.push_back({0, full}); }
        }
        W = (cls.size() + 7) / 8; while ((int)cls.size() < 8 * W) cls.push_back(nset * (K + 1));
        mem.assign((size_t)2 * n * W, _mm512_set1_epi64(-1)); buf.resize((size_t)2 * n * W); acc.resize(W);
        for (int l = 0; l < n; l++) { A[l] = &mem[(size_t)2 * l * W]; B[l] = A[l] + W; }
        for (size_t p = 0; p < st.size(); p++) for (int l = 0; l < n; l++) if (!(st[p].second >> l & 1)) ((uint64_t *)(st[p].first >> l & 1 ? A[l] : B[l]))[p / 64] &= ~(1ull << (p % 64));
    }
    double F[JMAX + 1], Br[2 * MAXM][JMAX + 1]; int ne; vector<double> E;
    bool eval(const Tree &S) {
        int o[MAXM][3], c = S.post(0, o); for (int i = 0; i < c; i++) { A[o[i][0]] = &buf[(size_t)2 * i * W]; B[o[i][0]] = A[o[i][0]] + W; }
        for (auto &x : acc) x = _mm512_setzero_si512();
        for (int i = 0; i <= c; i++) { int x = i < c ? o[i][1] : 0, y = i < c ? o[i][2] : S.nb[0][0]; V *a1 = A[x], *b1 = B[x], *a2 = A[y], *b2 = B[y], *ao = i < c ? A[o[i][0]] : nullptr;
            for (int w = 0; w < W; w++) { V i0 = _mm512_and_si512(a1[w], a2[w]), i1 = _mm512_and_si512(b1[w], b2[w]), u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); if (ao) { ao[w] = _mm512_or_si512(i0, u); ao[W + w] = _mm512_or_si512(i1, u); } acc[w] = _mm512_add_epi64(acc[w], _mm512_popcnt_epi64(u)); } }
        E.assign(cnt.size(), 0); const long *a = (const long *)acc.data(); for (int i = 0; i < 8 * W; i++) E[cls[i]] += a[i];
        double D[DEG + 1], F2[JMAX + 1], F3[JMAX + 1]; auto get = [&](int s) { for (int k = 0; k <= DEG; k++) D[k] = k >= 1 && k <= K ? 2 * (E[s * (K + 1) + k] - k * cnt[s * (K + 1) + k]) : 0; return D[1] != 0; };
        if (!get(0)) return false; o0.apply(D, F, K - 1); ne = 0;
        for (size_t q = 0; q < e.size(); q++) { if (!get(1 + 2 * q)) continue; o2.apply(D, F2, K - 1); get(2 + 2 * q); o3.apply(D, F3, K - 1); for (int j = 0; j < K; j++) Br[ne][j] = F[j] - F2[j] - (j ? 2 * F3[j - 1] : 0); ne++; }
        return true;
    }
};
int main(int c, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]), j = atoi(v[5]), dc = c == 7 ? atoi(v[6]) : 0, m = n - dc; long evals = 0, runs = 0; int w1[MAXM]; for (int &x : w1) x = 1;
    auto value = [&](Low &L, const Tree &S0) { evals++; if (!L.eval(doubled(S0, dc)) || !L.ne) return 9.0; double s = 0; for (int q = 0; q < L.ne; q++) s += L.Br[q][j]; return s / L.ne / L.F[j]; };
    if (c > 7) { Low L(parse(v[6], n), j + 1); printf("%.6f\n", value(L, parse(v[7], n))); for (int q = 0; q < L.ne; q++) { printf(" end:"); for (int i = 0; i <= j; i++) printf(" %g", L.Br[q][i]); } printf(" F:"); for (int i = 0; i <= j; i++) printf(" %g", L.F[i]); puts(""); return 0; }
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1); double glob = 9; string line;
    while (el() < secs) {
        runs++; Tree T = random_tree(m, r), S = U(r) < 0.4 ? random_tree(m, r) : T; for (int i = 1 + r() % 4; i; i--) spr(S, r, U(r) < 0.6); Low *L = new Low(doubled(T, dc), j + 1); double cur = value(*L, S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.05 * pow(0.02, (double)it / steps); Tree S2 = S, T2 = T; bool tm = U(r) < 0.15; Tree &X = tm ? T2 : S2; Low *L2 = L;
            for (int q = U(r) < 0.2 ? 2 : 1; q; q--) { double p = U(r); if (p < 0.4) spr(X, r, true); else if (p < 0.7) spr(X, r); else swap_leaves(X, r() % m, r() % m); }
            if (tm) L2 = new Low(doubled(T2, dc), j + 1);
            double x = value(*L2, S2);
            if (x <= cur || U(r) < exp((cur - x) / temp)) { cur = x; S = S2; T = T2; if (tm) { delete L; L = L2; } if (x < glob - 1e-9) { glob = x; value(*L, S); char b[200]; sprintf(b, "%.5f n=%d order %d ends=%d t=%.0f F=%g ", x, n, j, L->ne, el(), L->F[j]); line = string(b) + "T=" + show(doubled(T, dc), w1) + " S=" + show(doubled(S, dc), w1); } }
            else if (tm) delete L2;
        }
        delete L;
    }
    printf("%s runs=%ld evals=%ld\n", line.c_str(), runs, evals);
}
