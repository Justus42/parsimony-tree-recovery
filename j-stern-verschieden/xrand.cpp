// Random search for violations of X (reduction of J★ at a cherry of T that S lacks to the common-cherry case):
//   X: for every (k,a) in range there is an edge f of S° with [z^k](1+2z)^a (Delta(T,S) - Delta(T,U_f)) >= 0,
//   U_f = S° + cherry (i,j) on f.  Also reports J★ itself and the weak form G >= Gain(T,U_f)/2.
// Pairs: S from T by r random SPR moves (r = 1..R), or read from stdin ("file" mode: lines 'T S', nested tuples).
// Usage: ./xrand n pairs R seed   (R < 0: T is a random caterpillar, |R| moves)     |   ./xrand file < pairs.txt
#include "xcore.h"
mt19937_64 rng_(1); ll NCASE = 0; map<int, array<ll,4>> BYDIST; ll XF_SPR = 0, XF_OTHER = 0;   // distance of i,j in S -> (cases, X failures, Pos<0, W1<0)
Tr randomTree() { Tr t; t.nv = n + 1; vector<int> p(n); iota(p.begin(), p.end(), 0); shuffle(p.begin(), p.end(), rng_);
    // relabel: build with leaves p[0..2] then insert others
    t.e = {{p[0], n}, {p[1], n}, {p[2], n}};
    for (int l = 3; l < n; l++) t = attach(t, rng_() % t.e.size(), p[l]);
    return t; }
Tr caterpillar() { vector<int> p(n); iota(p.begin(), p.end(), 0); shuffle(p.begin(), p.end(), rng_);
    Tr t; t.nv = n + 1; t.e = {{p[0], n}, {p[1], n}, {p[2], n}}; int last = n;   // attach each new leaf next to the previous inner vertex
    for (int l = 3; l < n; l++) { size_t k = 0; for (; k < t.e.size(); k++) if ((t.e[k].first == last && t.e[k].second == p[l - 1]) || (t.e[k].second == last && t.e[k].first == p[l - 1])) break;
        t = attach(t, k, p[l]); last = t.nv - 1; }
    return t; }
Tr spr(const Tr &t) {
    for (;;) {
        int l = rng_() % n;           // move a leaf or a subtree: pick an edge, cut, reattach
        size_t k = rng_() % t.e.size(); auto [a, b] = t.e[k];
        if (b < n) swap(a, b); if (b < n) continue;          // b internal: prune subtree on a's side? use a's side as subtree
        // subtree = side of a when cutting edge (a,b); b becomes degree 2 -> suppress
        auto g = adj(t); int m = sideMask(g, b, a); if (__builtin_popcount(m) >= n - 2) continue;
        vector<int> nb; for (int w : g[b]) if (w != a) nb.push_back(w);
        Tr s; s.nv = t.nv; for (auto [x, y] : t.e) { if ((x == b) || (y == b)) continue; s.e.push_back({x, y}); }
        s.e.push_back({nb[0], nb[1]});
        // candidate edges: those not inside the subtree of a
        auto g2 = adj(s); vector<int> cand;
        for (size_t q = 0; q < s.e.size(); q++) { auto [x, y] = s.e[q]; int mx = (x < n) ? (1 << x) : 0, my = (y < n) ? (1 << y) : 0;
            int side = sideMask(g2, x, y); (void)mx; (void)my;
            // edge is in the subtree component iff the component containing x includes a
            bool inSub = false; { vector<pair<int,int>> st = {{x, -1}}; vector<char> seen(s.nv, 0); while (!st.empty()) { auto [v, p] = st.back(); st.pop_back(); if (seen[v]) continue; seen[v] = 1; if (v == a) inSub = true; for (int w : g2[v]) if (!seen[w]) st.push_back({w, v}); } }
            if (!inSub && !(x == nb[0] && y == nb[1])) cand.push_back(q); }
        if (cand.empty()) continue;
        size_t q = cand[rng_() % cand.size()]; auto [x, y] = s.e[q];
        s.e[q] = {x, b}; s.e.push_back({b, y}); s.e.push_back({b, a});
        (void)l; return s;
    }
}
Tr parseT(const string &str) {
    Tr t; t.nv = 0; size_t p = 0; int maxl = -1;
    for (size_t i = 0; i < str.size();) { if (isdigit(str[i])) { int x = 0; while (i < str.size() && isdigit(str[i])) x = 10 * x + str[i++] - '0'; maxl = max(maxl, x); } else i++; }
    n = maxl + 1; NX = 1 << n; t.nv = n;
    function<int()> rd = [&]() -> int { if (str[p] == '(') { p++; int a = rd(); p++; int b = rd(); p++; int v = t.nv++; t.e.push_back({v, a}); t.e.push_back({v, b}); return v; }
        int x = 0; while (p < str.size() && isdigit(str[p])) x = 10 * x + str[p++] - '0'; return x; };
    int r = rd(); // root of degree 2: suppress
    vector<int> nb; for (auto [a, b] : t.e) { if (a == r) nb.push_back(b); if (b == r) nb.push_back(a); }
    vector<pair<int,int>> e; for (auto ed : t.e) if (ed.first != r && ed.second != r) e.push_back(ed); e.push_back({nb[0], nb[1]}); t.e = e;
    return t;
}
string str(const Tr &t) { auto g = adj(t); function<string(int,int)> f = [&](int v, int p) -> string { if (v < n) return to_string(v); string s = "("; int q = 0; for (int w : g[v]) if (w != p) { if (q++) s += ","; s += f(w, v); } return s + ")"; };
    return "(0," + f(g[0][0], 0) + ")"; }
// returns: 0 nothing / bit0 X fails / bit1 J★ fails / bit2 half fails ; prints details on X failure
// is S obtained from T by moving one pendant subtree (one SPR)?  T - W = S - W for the leaf set W of some edge side of S
bool oneSPR(const Tr &T, const Tr &S) {
    int full = NX - 1; auto g = adj(S);
    for (auto [a, b] : S.e) for (int side = 0; side < 2; side++) {
        int W = side ? sideMask(g, a, b) : full ^ sideMask(g, a, b);
        if (__builtin_popcount(W) > n - 3) continue;
        int rest = full ^ W;
        if (__builtin_popcount(W) >= 2 && !splitsOf(T, full).count(canonSplit(W, full))) continue;     // W pendant in T too
        int r = __builtin_ctz(rest), keep = W | (1 << r);                                              // same tree on W
        if (splitsOf(removeL(T, full ^ keep), keep) != splitsOf(removeL(S, full ^ keep), keep)) continue;
        if (splitsOf(removeL(T, W), rest) == splitsOf(removeL(S, W), rest)) return true;
    }
    return false;
}
int analyse(const Tr &T, const Tr &S, bool verbose) {
    int full = NX - 1; vector<int8_t> t, s; fitch(T, t); fitch(S, s);
    auto spT = splitsOf(T, full), spS = splitsOf(S, full); if (spT == spS) return 0;
    vector<int> w(NX); for (int x = 0; x < NX; x++) w[x] = s[x] - t[x]; P D = polyOf(t, w);
    auto gT = adj(T); int res = 0;
    for (int v = n; v < T.nv; v++) { vector<int> lv; for (int u : gT[v]) if (u < n) lv.push_back(u); if (lv.size() != 2) continue;
        int i = lv[0], j = lv[1], cm = (1 << i) | (1 << j);
        if (spS.count(canonSplit(cm, full))) continue;
        Tr T0 = removeL(T, cm), S0 = removeL(S, cm); int lm = full ^ cm;
        if (splitsOf(T0, lm) == splitsOf(S0, lm)) continue;
        NCASE++;
        int dist; { auto gS = adj(S); vector<int> d(S.nv, -1); vector<int> q = {i}; d[i] = 0; for (size_t h = 0; h < q.size(); h++) for (int w : gS[q[h]]) if (d[w] < 0) { d[w] = d[q[h]] + 1; q.push_back(w); } dist = d[j]; }
        BYDIST[dist][0]++; bool xf = false;
        auto t0 = minOut(minOut(t, i), j), s0 = minOut(minOut(s, i), j);
        vector<int> d0(NX); for (int x = 0; x < NX; x++) d0[x] = s0[x] - t0[x];
        P D0 = polyOf(t0, d0); for (auto &q : D0) q /= 4;
        P G(n + 2); for (int k = 0; k < n + 2; k++) G[k] = D[k] - D0[k] - 2 * (k ? D0[k - 1] : 0);
        vector<int8_t> tw(NX);   // W1 = sum_y z^{t°+dec} d0 (verstecktes-blatt, formula (1)); Pos = G - W1
        for (int x = 0; x < NX; x++) { int y0 = x & ~cm; tw[x] = t0[x] + (t[y0] == t[y0 | cm] ? 0 : 1); }
        P W1 = polyOf(tw, d0); for (auto &q : W1) q /= 4;
        bool pneg = false, wneg = false;
        vector<P> X;
        for (size_t k = 0; k < S0.e.size(); k++) { Tr U = attachCherry(S0, k, i, j); vector<int8_t> u; fitch(U, u);
            vector<int> wu(NX); for (int x = 0; x < NX; x++) wu[x] = s[x] - u[x]; X.push_back(polyOf(t, wu)); }
        for (auto [k, a] : RANGE) {
            ll g = val(G, k, a); if (g < 0) res |= 2;
            ll w1 = val(W1, k, a); if (w1 < 0) wneg = true; if (g - w1 < 0) pneg = true;
            ll best = LLONG_MIN, bh = LLONG_MIN; for (auto &q : X) { ll v = val(q, k, a); best = max(best, v); bh = max(bh, g + v); }
            if (bh < 0) res |= 4;
            if (best < 0) { if (!xf) { BYDIST[dist][1]++; xf = true; if (oneSPR(T, S)) XF_SPR++; else { XF_OTHER++; printf("X fails and S is NOT one SPR from T:\n"); verbose = true; } } res |= 1; if (verbose) printf("X fails: cherry (%d,%d) k=%d a=%d G=%lld bestX=%lld\n  T=%s\n  S=%s\n", i, j, k, a, g, best, str(T).c_str(), str(S).c_str()); verbose = false; }
        }
        if (pneg) BYDIST[dist][2]++; if (wneg) BYDIST[dist][3]++;
    }
    return res;
}
// objective: min over T-only cherries with S°!=T° and (k,a) in range, G>0, of max_f X_f / G   (X needs >= 0)
int OBJ = 0;   // 0: max_f X_f / G ; 1: G / min_f Gain(T,U_f)  (X_theta holds iff this is >= theta)
double objective(const Tr &T, const Tr &S, int *dist = nullptr) {
    int full = NX - 1; vector<int8_t> t, s; fitch(T, t); fitch(S, s);
    auto spT = splitsOf(T, full), spS = splitsOf(S, full); if (spT == spS) return 1e9;
    vector<int> w(NX); for (int x = 0; x < NX; x++) w[x] = s[x] - t[x]; P D = polyOf(t, w);
    auto gT = adj(T); double best = 1e9;
    for (int v = n; v < T.nv; v++) { vector<int> lv; for (int u : gT[v]) if (u < n) lv.push_back(u); if (lv.size() != 2) continue;
        int i = lv[0], j = lv[1], cm = (1 << i) | (1 << j);
        if (spS.count(canonSplit(cm, full))) continue;
        Tr T0 = removeL(T, cm), S0 = removeL(S, cm); int lm = full ^ cm;
        if (splitsOf(T0, lm) == splitsOf(S0, lm)) continue;
        auto t0 = minOut(minOut(t, i), j), s0 = minOut(minOut(s, i), j);
        vector<int> d0(NX); for (int x = 0; x < NX; x++) d0[x] = s0[x] - t0[x];
        P D0 = polyOf(t0, d0); for (auto &q : D0) q /= 4;
        P G(n + 2); for (int k = 0; k < n + 2; k++) G[k] = D[k] - D0[k] - 2 * (k ? D0[k - 1] : 0);
        vector<P> X;
        for (size_t k = 0; k < S0.e.size(); k++) { Tr U = attachCherry(S0, k, i, j); vector<int8_t> u; fitch(U, u);
            vector<int> wu(NX); for (int x = 0; x < NX; x++) wu[x] = s[x] - u[x]; X.push_back(polyOf(t, wu)); }
        for (auto [k, a] : RANGE) { ll g = val(G, k, a);
            if (OBJ == 0) { if (g <= 0) continue; ll b = LLONG_MIN; for (auto &q : X) b = max(b, val(q, k, a));
                double r = (double)b / g; if (r < best) best = r; }
            else { ll m = LLONG_MAX; for (auto &q : X) m = min(m, g - val(q, k, a)); if (m <= 0) continue;   // m = min_f Gain(T,U_f)
                double r = (double)g / m; if (r < best) best = r; } }
    }
    return best;
}
int main(int argc, char **argv) {
    if (string(argv[1]) == "climb" || string(argv[1]) == "climbtheta") {   // ./xrand climb n starts steps seed
        if (string(argv[1]) == "climbtheta") OBJ = 1;
        n = atoi(argv[2]); NX = 1 << n; int starts = atoi(argv[3]), steps = atoi(argv[4]); rng_.seed(atoi(argv[5]));
        for (int k = 1; k <= n; k++) { int a0 = max(0, (3 * k + 3 - n + 1) / 2); for (int a = a0; a <= a0 + 2; a++) RANGE.push_back({k, a}); }
        double glob = 1e9;
        for (int st = 0; st < starts; st++) {
            Tr T = randomTree(), S = T; for (int q = 0; q < 2; q++) S = spr(S);
            double cur = objective(T, S);
            for (int it = 0; it < steps; it++) { Tr S2 = spr(S); double o = objective(T, S2); if (o <= cur) { cur = o; S = S2; } }
            if (cur < glob) { glob = cur; printf(OBJ ? "start %d: min G / min_f Gain(T,U_f) = %.5f\n  T=%s\n  S=%s\n" : "start %d: min max_f X_f/G = %.5f\n  T=%s\n  S=%s\n", st, cur, str(T).c_str(), str(S).c_str()); fflush(stdout); }
        }
        return 0;
    }
    if (string(argv[1]) == "file") {
        string a, b;
        while (cin >> a >> b) { if (a[0] == '#') { getline(cin, a); continue; } Tr T = parseT(a), S = parseT(b);
            RANGE.clear(); for (int k = 1; k <= n; k++) { int a0 = max(0, (3 * k + 3 - n + 1) / 2); for (int aa = a0; aa <= a0 + 2; aa++) RANGE.push_back({k, aa}); }
            int r = analyse(T, S, true); printf("n=%d result bits %d\n", n, r); }
        return 0;
    }
    n = atoi(argv[1]); NX = 1 << n; int pairs = atoi(argv[2]), R = atoi(argv[3]); rng_.seed(atoi(argv[4]));
    for (int k = 1; k <= n; k++) { int a0 = max(0, (3 * k + 3 - n + 1) / 2); for (int a = a0; a <= a0 + 2; a++) RANGE.push_back({k, a}); }
    ll cnt[8] = {0}; int shown = 0;
    for (int p = 0; p < pairs; p++) {
        Tr T = R > 0 ? randomTree() : caterpillar(), S = T; int r = 1 + rng_() % abs(R); for (int q = 0; q < r; q++) S = spr(S);
        int res = analyse(T, S, shown < 5); if (res & 1) shown++;
        for (int b = 0; b < 3; b++) if (res >> b & 1) cnt[b]++;
    }
    printf("cases %lld; X failures: S one SPR from T %lld, other %lld\n", NCASE, XF_SPR, XF_OTHER); for (auto &[d, c] : BYDIST) printf("  distance %d in S: cases %lld, X fails %lld, Pos<0 %lld, W1<0 %lld\n", d, c[0], c[1], c[2], c[3]); printf("n=%d pairs=%d R=%d: X fails %lld, J★ fails %lld, G>=Gain(T,U_f)/2 fails %lld\n", n, pairs, R, cnt[0], cnt[1], cnt[2]);
}
