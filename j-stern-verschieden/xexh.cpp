// Exhaustive test of decompositions of the J★ gain for cherries of T that S does not have and S° != T°.
// All shapes of T (one labelled representative each), all S, exact 64-bit integers, Fitch over all 2^n colourings.
//   G      = Delta(T,S) - (1+2z) Delta(T°,S°)                        (J★)
//   X_f    = Delta(T,S) - Delta(T,U_f),  U_f = S° + cherry (i,j) on edge f of S°     (reduction to a common cherry)
//   R_*    = G - Gain(T,S*),  S* = T° + i on e1 + j on e2, e1/e2 the edges of T° whose splits are closest
//            (Robinson-Foulds) to the edges q1/q2 of S° where i/j hang in S     (S°=T° part + rest)
//   W1, Pos as in ../verstecktes-blatt (G = W1 + Pos)
// Range: k >= 1, a in {a0, a0+1, a0+2}, a0 smallest a >= 0 with n + 2a >= 3k + 3, k <= n.
// Usage: ./xexh n          output: counts of (pair, cherry) with a violation of each statement
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int n, NX;
struct Tr { vector<pair<int,int>> e; int nv; };   // unrooted, leaves 0..n-1, internal >= n

// ---------- trees ----------
vector<Tr> all_trees() {
    vector<Tr> cur; Tr t; t.nv = n + 1; t.e = {{0, n}, {1, n}, {2, n}}; cur.push_back(t);
    for (int l = 3; l < n; l++) {
        vector<Tr> nx;
        for (auto &t : cur) for (size_t k = 0; k < t.e.size(); k++) {
            Tr s = t; int v = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, l}); nx.push_back(s);
        }
        cur.swap(nx);
    }
    return cur;
}
vector<vector<int>> adj(const Tr &t) { vector<vector<int>> g(t.nv); for (auto [a, b] : t.e) { g[a].push_back(b); g[b].push_back(a); } return g; }
// remove leaves in mask, suppress degree-2 vertices, keep labels
Tr removeL(const Tr &t, int mask) {
    auto g = adj(t);
    vector<char> dead(t.nv, 0);
    for (int l = 0; l < n; l++) if (mask >> l & 1) dead[l] = 1;
    bool ch = true;
    while (ch) { ch = false;
        for (int v = n; v < t.nv; v++) if (!dead[v]) { int d = 0; for (int w : g[v]) if (!dead[w]) d++; if (d <= 1) { dead[v] = 1; ch = true; } } }
    // contract degree 2
    vector<vector<int>> h(t.nv);
    for (auto [a, b] : t.e) if (!dead[a] && !dead[b]) { h[a].push_back(b); h[b].push_back(a); }
    for (int v = n; v < t.nv; v++) if (!dead[v] && h[v].size() == 2) {
        int a = h[v][0], b = h[v][1];
        replace(h[a].begin(), h[a].end(), v, b); replace(h[b].begin(), h[b].end(), v, a); h[v].clear(); dead[v] = 1;
    }
    Tr r; r.nv = t.nv;
    for (int v = 0; v < t.nv; v++) if (!dead[v]) for (int w : h[v]) if (v < w) r.e.push_back({v, w});
    return r;
}
// side mask of edge (a,b): leaves on the side of b
int sideMask(const vector<vector<int>> &g, int a, int b) {
    int m = 0; vector<pair<int,int>> st = {{b, a}};
    while (!st.empty()) { auto [v, p] = st.back(); st.pop_back(); if (v < n) m |= 1 << v; for (int w : g[v]) if (w != p) st.push_back({w, v}); }
    return m;
}
int canonSplit(int m, int full) { int c = full ^ m; return min(m, c); }
// attach leaf l on edge index k (new internal vertex)
Tr attach(const Tr &t, int k, int l) { Tr s = t; int v = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, l}); return s; }
Tr attachCherry(const Tr &t, int k, int i, int j) { Tr s = t; int v = s.nv++, w = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, w}); s.e.push_back({w, i}); s.e.push_back({w, j}); return s; }
set<int> splitsOf(const Tr &t, int leafmask) {
    auto g = adj(t); set<int> r;
    for (auto [a, b] : t.e) { int m = sideMask(g, a, b); int c = canonSplit(m, leafmask); if (__builtin_popcount(c) >= 2) r.insert(c); }
    return r;
}
// ---------- Fitch over all colourings ----------
void fitch(const Tr &t, vector<int8_t> &L) {
    auto g = adj(t);
    // root at leaf 0
    vector<int> order, par(t.nv, -1); vector<pair<int,int>> st = {{g[0][0], 0}};
    while (!st.empty()) { auto [v, p] = st.back(); st.pop_back(); par[v] = p; order.push_back(v); for (int w : g[v]) if (w != p) st.push_back({w, v}); }
    static vector<vector<uint8_t>> S; static vector<vector<int8_t>> C;
    S.assign(t.nv, vector<uint8_t>(NX)); C.assign(t.nv, vector<int8_t>(NX, 0));
    for (int l = 0; l < n; l++) for (int x = 0; x < NX; x++) S[l][x] = 1 << (x >> l & 1);
    for (int idx = (int)order.size() - 1; idx >= 0; idx--) {
        int v = order[idx]; if (v < n) continue;
        int c[2], q = 0; for (int w : g[v]) if (w != par[v]) c[q++] = w;
        auto &A = S[c[0]], &B = S[c[1]]; auto &CA = C[c[0]], &CB = C[c[1]]; auto &R = S[v]; auto &CR = C[v];
        for (int x = 0; x < NX; x++) { uint8_t I = A[x] & B[x]; R[x] = I ? I : (A[x] | B[x]); CR[x] = CA[x] + CB[x] + (I == 0); }
    }
    int r = g[0][0]; L.resize(NX);
    for (int x = 0; x < NX; x++) L[x] = C[r][x] + ((S[r][x] >> (x & 1) & 1) == 0);
}
// ---------- polynomials ----------
typedef vector<ll> P;
P polyOf(const vector<int8_t> &t, const vector<int> &w) { P p(n + 2, 0); for (int x = 0; x < NX; x++) p[t[x]] += w[x]; return p; }
ll binom(int a, int b) { if (b < 0 || b > a) return 0; ll r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }
vector<pair<int,int>> RANGE;
ll val(const P &p, int k, int a) { ll s = 0, pw = 1; for (int i = 0; i <= min(k, a); i++, pw *= 2) if (k - i < (int)p.size()) s += binom(a, i) * pw * p[k - i]; return s; }
vector<int8_t> minOut(const vector<int8_t> &L, int l) { vector<int8_t> r(NX); for (int x = 0; x < NX; x++) r[x] = min(L[x], L[x ^ (1 << l)]); return r; }

int main(int argc, char **argv) {
    n = atoi(argv[1]); NX = 1 << n; int full = NX - 1;
    for (int k = 1; k <= n; k++) { int a0 = max(0, (3 * k + 3 - n + 1) / 2); for (int a = a0; a <= a0 + 2; a++) RANGE.push_back({k, a}); }
    auto trees = all_trees();
    fprintf(stderr, "n=%d trees=%zu\n", n, trees.size());
    // shapes: canonical by sorted multiset of split sizes + Fitch length distribution is not enough; use canonical form via rooted string at all leaves
    map<string, int> shapeRep;
    function<string(const vector<vector<int>>&, int, int)> cs = [&](const vector<vector<int>> &g, int v, int p) -> string {
        if (v < n) return "L"; vector<string> s; for (int w : g[v]) if (w != p) s.push_back(cs(g, w, v)); sort(s.begin(), s.end()); return "(" + s[0] + s[1] + ")"; };
    vector<int> reps;
    for (size_t idx = 0; idx < trees.size(); idx++) {
        auto g = adj(trees[idx]); string best;
        for (int l = 0; l < n; l++) { string s = cs(g, g[l][0], l); if (best.empty() || s < best) best = s; }
        if (!shapeRep.count(best)) { shapeRep[best] = idx; reps.push_back(idx); }
    }
    fprintf(stderr, "shapes=%zu\n", reps.size());
    // splits of all S for equality tests
    vector<set<int>> spl(trees.size());
    for (size_t idx = 0; idx < trees.size(); idx++) spl[idx] = splitsOf(trees[idx], full);
    vector<vector<int8_t>> LS(trees.size());
    for (size_t idx = 0; idx < trees.size(); idx++) fitch(trees[idx], LS[idx]);
    ll failRU = 0; double minRU = 1e9; string exRU; ll cases = 0, failJ = 0, failXunif = 0, failXpw = 0, failXhalf = 0, failRest = 0, failRestHalf = 0, failW1 = 0, failPos = 0, failGstar = 0;
    double minXratio = 1e9, minRestRatio = 1e9; string exX, exR;
    for (int ti : reps) {
        const Tr &T = trees[ti]; auto &t = LS[ti]; auto gT = adj(T);
        // cherries of T
        vector<pair<int,int>> ch;
        for (int v = n; v < T.nv; v++) { vector<int> lv; for (int w : gT[v]) if (w < n) lv.push_back(w); if (lv.size() == 2) ch.push_back({lv[0], lv[1]}); }
        for (size_t si = 0; si < trees.size(); si++) {
            if ((int)si == ti || spl[si] == spl[ti]) continue;
            auto &s = LS[si]; const Tr &S = trees[si]; auto gS = adj(S);
            vector<int> w(NX); for (int x = 0; x < NX; x++) w[x] = s[x] - t[x];
            P D = polyOf(t, w);
            for (auto [i, j] : ch) {
                int cm = (1 << i) | (1 << j);
                if (spl[si].count(canonSplit(cm, full))) continue;           // cherry of S too
                Tr T0 = removeL(T, cm), S0 = removeL(S, cm);
                int lm = full ^ cm;
                auto sT0 = splitsOf(T0, lm), sS0 = splitsOf(S0, lm);
                if (sT0 == sS0) continue;                                     // proved case S° = T°
                cases++;
                auto t0 = minOut(minOut(t, i), j), s0 = minOut(minOut(s, i), j);
                vector<int> d0(NX); for (int x = 0; x < NX; x++) d0[x] = s0[x] - t0[x];
                P D0 = polyOf(t0, d0); for (auto &v : D0) v /= 4;
                P G(n + 2); for (int k = 0; k < n + 2; k++) G[k] = D[k] - D0[k] - 2 * (k ? D0[k - 1] : 0);
                // W1: sum_y z^{t0+dec} d0, dec = 0 iff e free  (free <=> t of (y,c,c) equal for both c)
                vector<int8_t> tw(NX);
                for (int x = 0; x < NX; x++) { int y0 = x & ~cm; int a = t[y0], b = t[y0 | cm]; tw[x] = t0[x] + (a == b ? 0 : 1); }
                P W1 = polyOf(tw, d0); for (auto &v : W1) v /= 4;
                // U_f
                vector<P> X, DU;
                for (size_t k = 0; k < S0.e.size(); k++) {
                    Tr U = attachCherry(S0, k, i, j); vector<int8_t> u; fitch(U, u);
                    vector<int> wu(NX); for (int x = 0; x < NX; x++) wu[x] = s[x] - u[x];
                    X.push_back(polyOf(t, wu)); DU.push_back(polyOf(u, wu));      // DU = Delta(U_f,S) >= 0 (S°=T° theorem)
                }
                // S*: RF-closest edges in T° to q1, q2
                auto gS0 = adj(S0), gT0 = adj(T0);
                auto edgeSplits = [&](const Tr &R, const vector<vector<int>> &g) { vector<int> r; for (auto [a, b] : R.e) r.push_back(sideMask(g, a, b)); return r; };
                auto esT0 = edgeSplits(T0, gT0);
                // q1: edge of S° where i hangs: neighbours of i's attachment in S (after removing j)
                auto posOf = [&](int leaf, int other) {   // split (side mask, leaves of S°) of the edge of S° on which `leaf` sits in S - other
                    Tr Si = removeL(S, 1 << other); auto g = adj(Si); int v = g[leaf][0]; vector<int> nb; for (int x : g[v]) if (x != leaf) nb.push_back(x);
                    int m = sideMask(g, v, nb[0]) & ~(1 << leaf); return m; };
                int m1 = posOf(i, j), m2 = posOf(j, i);
                auto rf = [&](int a, int b) { int d1 = __builtin_popcount(a ^ b), d2 = __builtin_popcount((lm ^ a) ^ b); return min(d1, d2); };
                vector<int> c1, c2; int b1 = 1e9, b2 = 1e9;
                for (size_t k = 0; k < esT0.size(); k++) { int d = rf(esT0[k], m1); if (d < b1) { b1 = d; c1.clear(); } if (d == b1) c1.push_back(k); }
                for (size_t k = 0; k < esT0.size(); k++) { int d = rf(esT0[k], m2); if (d < b2) { b2 = d; c2.clear(); } if (d == b2) c2.push_back(k); }
                vector<P> GS;   // gains of all S* candidates
                for (int k1 : c1) for (int k2 : c2) {
                    vector<Tr> cand;
                    Tr A = attach(T0, k1, i);
                    if (k1 != k2) cand.push_back(attach(A, k2, j));
                    else { cand.push_back(attach(A, k1, j)); cand.push_back(attach(A, A.e.size() - 2, j)); }  // both sub-edges
                    for (auto &Ss : cand) { vector<int8_t> ss; fitch(Ss, ss); vector<int> ws(NX); for (int x = 0; x < NX; x++) ws[x] = ss[x] - t[x]; GS.push_back(polyOf(t, ws)); }
                }
                bool fRU = false, fJ = false, fXu = true, fXp = false, fXh = false, fR = false, fRh = false, fW = false, fP = false, fGs = false;
                vector<char> fok(X.size(), 1);
                for (auto [k, a] : RANGE) {
                    ll g = val(G, k, a); if (g < 0) fJ = true;
                    ll best = LLONG_MIN, bestHalf = LLONG_MIN;
                    for (size_t f = 0; f < X.size(); f++) { ll v = val(X[f], k, a); if (v < 0) fok[f] = 0; best = max(best, v); bestHalf = max(bestHalf, 2 * g - (g - v)); }
                    if (best < 0) fXp = true;
                    { ll bR = LLONG_MIN; for (size_t f = 0; f < X.size(); f++) bR = max(bR, g - val(DU[f], k, a)); if (bR < 0) fRU = true;
                      if (g > 0) { double r = (double)bR / g; if (r < minRU) { minRU = r; exRU = to_string(ti) + " " + to_string(si) + " k" + to_string(k) + " a" + to_string(a); } } }
                    if (bestHalf < 0) fXh = true;            // G >= Gain(T,U_f)/2  <=>  2G - (G - X_f) >= 0
                    if (g > 0) { double r = (double)best / g; if (r < minXratio) { minXratio = r; exX = to_string(ti) + " " + to_string(si) + " k" + to_string(k) + " a" + to_string(a); } }
                    // rest: G - Gain(T,S*) = G - [Delta(T,S*)] since Delta(T°,S*°)=0
                    ll bestR = LLONG_MIN, bestRh = LLONG_MIN; for (auto &q : GS) { ll gs = val(q, k, a); if (gs < 0) fGs = true; bestR = max(bestR, g - gs); bestRh = max(bestRh, 2 * g - gs); }
                    if (bestR < 0) fR = true; if (bestRh < 0) fRh = true;
                    if (g > 0) { double r = (double)bestR / g; if (r < minRestRatio) { minRestRatio = r; exR = to_string(ti) + " " + to_string(si) + " k" + to_string(k) + " a" + to_string(a); } }
                    if (val(W1, k, a) < 0) fW = true;
                    if (g - val(W1, k, a) < 0) fP = true;
                }
                for (char c : fok) if (c) fXu = false;
                failRU += fRU; failJ += fJ; failXunif += fXu; failXpw += fXp; failXhalf += fXh; failRest += fR; failRestHalf += fRh; failW1 += fW; failPos += fP; failGstar += fGs;
            }
        }
    }
    printf("n=%d cases(pair,T-only cherry,S°!=T°)=%lld\n", n, cases);
    printf("  J★ fails                         %lld\n", failJ);
    printf("  X uniform (one f for all (k,a))  fails %lld\n", failXunif);
    printf("  X pointwise (f per (k,a))        fails %lld   min best X_f/G = %.4f at %s\n", failXpw, minXratio, exX.c_str());
    printf("  R_f = G - Delta(U_f,S) >= 0      fails %lld   min best R_f/G = %.4f at %s\n", failRU, minRU, exRU.c_str());
    printf("  G >= Gain(T,U_f)/2 for some f    fails %lld\n", failXhalf);
    printf("  rest G - Gain(T,S*) >= 0         fails %lld   min best rest/G = %.4f at %s\n", failRest, minRestRatio, exR.c_str());
    printf("  G >= Gain(T,S*)/2                fails %lld\n", failRestHalf);
    printf("  Gain(T,S*) < 0 (control)         %lld\n", failGstar);
    printf("  W1 >= 0 fails %lld,  Pos >= 0 fails %lld\n", failW1, failPos);
}
