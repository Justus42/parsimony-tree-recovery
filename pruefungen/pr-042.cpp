// Independent checks for pull request 42 (stichproben/BEWEIS.md). Written without reading the programs there.
//   windows w          Lemma 5 with w blocks on each side: count assignments, look for an admissible colouring
//   satz2 k            Theorem 2: all of A_1..A_k(T) at n = 16k^2+8k, inequalities (a), (b), (1), (c), exact counts
//   satz4 n k eta rep  Theorem 4: Monte Carlo of "T beats all its neighbours", which is necessary for "T wins"
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
// messages: 1 = a, 2 = b, 3 = * (set of optimal colours)
static inline int jn(int p, int q) { return (p & q) ? (p & q) : 3; }

// ---------- Lemma 5 ----------
// Slots 0..w-1 are the left blocks (nearest first), w..2w-1 the right blocks (nearest first).
static int arriving(int w, int bits) {  // fixed arriving message, or 0 if it depends on the outer messages
    int val = -1;
    for (int ml = 1; ml <= 3; ml++)
        for (int mr = 1; mr <= 3; mr++) {
            int l = ml, r = mr;
            for (int d = w - 1; d >= 0; d--) {
                l = jn(l, (bits >> d & 1) ? 2 : 1);
                r = jn(r, (bits >> (w + d) & 1) ? 2 : 1);
            }
            int v = jn(l, r);
            if (val == -1) val = v;
            else if (val != v) return 0;
        }
    return val;
}
static void windows(int w) {
    int L = 2 * w, full = 1 << L;
    vector<int> arr(full);
    for (int c = 0; c < full; c++) arr[c] = arriving(w, c);
    // can[mask][bits]: which fixed values S can take if the slots in mask have the given bits, the others are free
    vector<uint8_t> can((size_t)full * full, 0);
    for (int mask = 0; mask < full; mask++)
        for (int c = 0; c < full; c++)
            if (arr[c]) can[(size_t)mask * full + (c & mask)] |= 1 << arr[c];
    long total = 0, same = 0, bad = 0;
    vector<int> pos(L, -1);  // pos[s] = T slot of the block at S slot s, or -1 for a foreign block
    auto rec = [&](auto&& self, int s, int used) -> void {
        if (s == L) {
            int p = pos[0], q = pos[w];
            if ((p == 0 && q == w) || (p == w && q == 0)) { same++; return; }
            total++;
            int mask = 0;
            for (int i = 0; i < L; i++) if (pos[i] >= 0) mask |= 1 << i;
            for (int c = 0; c < full; c++) {
                if (!arr[c]) continue;
                int b = 0;
                for (int i = 0; i < L; i++) if (pos[i] >= 0 && (c >> pos[i] & 1)) b |= 1 << i;
                if (can[(size_t)mask * full + b] & ~(1 << arr[c])) return;
            }
            bad++;
            return;
        }
        pos[s] = -1; self(self, s + 1, used);
        for (int t = 0; t < L; t++) if (!(used >> t & 1)) { pos[s] = t; self(self, s + 1, used | 1 << t); }
        pos[s] = -1;
    };
    rec(rec, 0, 0);
    printf("windows w=%d: assignments with different neighbour pairs %ld, with equal pairs %ld, without colouring %ld\n", w, total, same, bad);
}

// ---------- trees ----------
struct Tree {  // leaves 0..n-1, inner nodes n..2n-3, unrooted cubic
    int n;
    vector<array<int, 3>> nb;  // for leaves only nb[v][0]
};
typedef mt19937_64 Rng;
static void link(Tree& t, int u, int v) {
    auto put = [&](int x, int y) { for (int& z : t.nb[x]) if (z < 0) { z = y; return; } abort(); };
    put(u, v); put(v, u);
}
static void swp(Tree& t, int u, int from, int to) { for (int& z : t.nb[u]) if (z == from) { z = to; return; } abort(); }
static Tree blank(int n) { Tree t; t.n = n; t.nb.assign(2 * n - 2, {-1, -1, -1}); return t; }
static Tree fromInsert(int n, Rng& rng, int kind) {  // kind 0 caterpillar, 1 random insertion
    Tree t = blank(n);
    link(t, 0, n); link(t, 1, n); link(t, 2, n);
    for (int i = 3; i < n; i++) {
        int v = kind == 0 ? i - 1 : (int)(rng() % (i + (i - 2)));
        if (kind && v >= i) v = n + (v - i);
        int deg = v < n ? 1 : 3, u = t.nb[v][rng() % deg];
        if (kind == 0) u = t.nb[v][0];
        int w = n + i - 2;
        swp(t, v, u, w); swp(t, u, v, w);
        t.nb[w] = {u, v, -1};
        link(t, i, w);
    }
    return t;
}
static Tree balanced(int n) {
    Tree t = blank(n);
    int next = n;
    auto rec = [&](auto&& self, int lo, int hi) -> int {
        if (hi - lo == 1) return lo;
        int m = (lo + hi) / 2, l = self(self, lo, m), r = self(self, m, hi), v = next++;
        link(t, l, v); link(t, r, v);
        return v;
    };
    int a = rec(rec, 0, n / 3), b = rec(rec, n / 3, 2 * n / 3), c = rec(rec, 2 * n / 3, n), v = next++;
    link(t, a, v); link(t, b, v); link(t, c, v);
    return t;
}
static Tree relabel(const Tree& t, const vector<int>& p) {
    Tree r = blank(t.n);
    auto f = [&](int v) { return v < 0 ? v : v < t.n ? p[v] : v; };
    for (size_t v = 0; v < t.nb.size(); v++) for (int i = 0; i < 3; i++) r.nb[f(v)][i] = f(t.nb[v][i]);
    return r;
}
static Tree nni(const Tree& t, int u, int v, int which) {  // exchange a child of u with a child of v
    Tree r = t;
    int a = -1, c[2], k = 0;
    for (int x : t.nb[u]) if (x != v) a = x;
    for (int x : t.nb[v]) if (x != u) c[k++] = x;
    int d = c[which];
    swp(r, u, a, d); swp(r, a, u, v); swp(r, v, d, a); swp(r, d, v, u);
    return r;
}
static vector<array<int, 2>> order(const Tree& t) {  // (node, parent), children first, rooted at leaf 0
    vector<array<int, 2>> o{{t.nb[0][0], 0}};
    for (size_t i = 0; i < o.size(); i++) if (o[i][0] >= t.n) for (int w : t.nb[o[i][0]]) if (w != o[i][1]) o.push_back({w, o[i][0]});
    reverse(o.begin(), o.end());
    return o;
}
// 64 characters at once, result as bit slices
static void score(const Tree& t, const vector<array<int, 2>>& o, const u64* x, u64* cnt, int slices) {
    static vector<u64> A, B;
    A.assign(t.nb.size(), 0); B.assign(t.nb.size(), 0);
    fill(cnt, cnt + slices, 0);
    auto add = [&](u64 c) { for (int i = 0; i < slices && c; i++) { u64 k = cnt[i] & c; cnt[i] ^= c; c = k; } };
    for (auto [v, p] : o) {
        if (v < t.n) { A[v] = ~x[v]; B[v] = x[v]; continue; }
        int c[2], k = 0;
        for (int w : t.nb[v]) if (w != p) c[k++] = w;
        u64 a = A[c[0]] & A[c[1]], b = B[c[0]] & B[c[1]], e = ~(a | b);
        A[v] = a | e; B[v] = b | e;
        add(e);
    }
    int r = t.nb[0][0];
    add(~((A[r] & ~x[0]) | (B[r] & x[0])));
}
static double sizeA(int n, int v) {
    auto C = [](int a, int b) { if (b < 0 || a < b) return 0.0; double r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; };
    return pow(2, v) * (C(n - 1 - v, v) + C(n - v, v));
}
static set<vector<u64>> splits(const Tree& t) {
    int W = (t.n + 63) / 64;
    vector<vector<u64>> m(t.nb.size(), vector<u64>(W, 0));
    set<vector<u64>> s;
    for (auto [v, p] : order(t)) {
        if (v < t.n) m[v][v / 64] |= 1ULL << (v % 64);
        else { for (int w : t.nb[v]) if (w != p) for (int i = 0; i < W; i++) m[v][i] |= m[w][i]; }
        s.insert(m[v]);
    }
    return s;
}

// ---------- Theorem 2 ----------
static void satz2(int k) {
    int n = 16 * k * k + 8 * k, W = (n + 63) / 64;
    Rng rng(42);
    vector<pair<string, Tree>> Ts{{"caterpillar", fromInsert(n, rng, 0)}, {"balanced", balanced(n)}, {"random", fromInsert(n, rng, 1)}};
    double worst1 = 1e9, worstb = 0, worsta = 1e9, worstc = 1e9; long pairs = 0;
    for (auto& [name, T] : Ts) {
        // every x with t(x) = j is obtained by cutting j edges and alternating colours; duplicates are removed
        auto oT = order(T);
        vector<vector<u64>> clade;  // leaves below each edge
        { auto s = splits(T); clade.assign(s.begin(), s.end()); }
        vector<vector<array<u64, 3>>> A(k + 1);
        int E = clade.size();
        for (int j = 1; j <= k; j++) {
            vector<int> c(j); for (int i = 0; i < j; i++) c[i] = i;
            while (true) {
                array<u64, 3> x{0, 0, 0};
                for (int e : c) for (int i = 0; i < W; i++) x[i] ^= clade[e][i];
                A[j].push_back(x);  // leaf 0 is never in a clade, so leaf 0 has colour a: one of each complementary pair
                int i = j - 1; while (i >= 0 && c[i] == E - j + i) i--;
                if (i < 0) break;
                c[i]++; for (int q = i + 1; q < j; q++) c[q] = c[q - 1] + 1;
            }
            sort(A[j].begin(), A[j].end()); A[j].erase(unique(A[j].begin(), A[j].end()), A[j].end());
        }
        // pack
        vector<vector<vector<u64>>> pk(k + 1);
        for (int j = 1; j <= k; j++) {
            size_t N = A[j].size();
            pk[j].assign((N + 63) / 64, vector<u64>(n, 0));
            for (size_t q = 0; q < N; q++) for (int l = 0; l < n; l++) if (A[j][q][l / 64] >> (l % 64) & 1) pk[j][q / 64][l] |= 1ULL << (q % 64);
        }
        // remove x with t(x) < j
        vector<vector<u64>> ok(k + 1);
        for (int j = 1; j <= k; j++) {
            size_t N = A[j].size(); double cntOk = 0;
            for (size_t b = 0; b < pk[j].size(); b++) {
                u64 c[8]; score(T, oT, pk[j][b].data(), c, 8);
                u64 m = b + 1 < pk[j].size() || N % 64 == 0 ? ~0ULL : (1ULL << (N % 64)) - 1;
                for (int i = 0; i < 8; i++) m &= (j >> i & 1) ? c[i] : ~c[i];
                ok[j].push_back(m); cntOk += popcount(m);
            }
            if (2 * cntOk != sizeA(n, j)) { printf("COUNT MISMATCH %s j=%d %.0f %.0f\n", name.c_str(), j, 2 * cntOk, sizeA(n, j)); exit(1); }
        }
        auto spT = splits(T);
        vector<Tree> Ss;
        vector<array<int, 2>> inner;
        for (int v = n; v < 2 * n - 2; v++) for (int w : T.nb[v]) if (w > v) inner.push_back({v, w});
        int nn = k == 2 ? (int)inner.size() : 6;
        for (int i = 0; i < nn; i++) { auto e = inner[k == 2 ? i : rng() % inner.size()]; Ss.push_back(nni(T, e[0], e[1], rng() % 2)); }
        for (int steps : {2, 3, 5, 10, 30, 100}) for (int rep = 0; rep < (k == 2 ? 6 : 1); rep++) {
            Tree S = T;
            for (int i = 0; i < steps; i++) { vector<array<int, 2>> in; for (int v = n; v < 2 * n - 2; v++) for (int w : S.nb[v]) if (w > v) in.push_back({v, w}); auto e = in[rng() % in.size()]; S = nni(S, e[0], e[1], rng() % 2); }
            Ss.push_back(S);
        }
        for (int l1 = 0; l1 < (k == 2 ? 20 : 2); l1++) { vector<int> p(n); for (int i = 0; i < n; i++) p[i] = i; swap(p[rng() % n], p[rng() % n]); Ss.push_back(relabel(T, p)); }
        for (int q = 0; q < (k == 2 ? 6 : 1); q++) { vector<int> p(n); for (int i = 0; i < n; i++) p[i] = i; shuffle(p.begin(), p.end(), rng); Ss.push_back(relabel(T, p)); Ss.push_back(fromInsert(n, rng, 1)); Ss.push_back(relabel(fromInsert(n, rng, 0), p)); Ss.push_back(relabel(balanced(n), p)); }
        for (Tree& S : Ss) {
            auto spS = splits(S); int r = 0; for (auto& s : spT) r += !spS.count(s);
            if (!r) continue;
            pairs++;
            auto oS = order(S);
            vector<double> g(k + 1, 0); double N = 0, mgf = 0;
            for (int j = 1; j <= k; j++) {
                map<int, long> h;
                for (size_t b = 0; b < pk[j].size(); b++) {
                    u64 c[8]; score(S, oS, pk[j][b].data(), c, 8);
                    u64 left = ok[j][b];
                    while (left) { int q = countr_zero(left), v = 0; for (int i = 0; i < 8; i++) v |= (c[i] >> q & 1) << i; u64 m = left; for (int i = 0; i < 8; i++) m &= (v >> i & 1) ? c[i] : ~c[i]; h[v] += 2 * popcount(m); left &= ~m; }
                }
                for (auto [v, q] : h) { if (v > j) g[j] += q; if (j == k) { N += max(0, k - v) * (double)q; mgf += q * exp(-min(v - k, 1) / (double)k); } }
            }
            if (g[1] != 2 * r) { printf("g_1 != 2r\n"); exit(1); }
            for (int j = 1; j < k; j++) worsta = min(worsta, g[j + 1] / g[j] / ((n - 8 * j - 4) / (2.0 * j + 2)));
            double gb = g[k] / sizeA(n, k);
            worst1 = min(worst1, gb / (0.75 * pow(4, -(k - 1)) * r / (2 * n - 3)));
            worstb = max(worstb, N / g[k]);
            worstc = min(worstc, (1 - mgf / sizeA(n, k)) / (0.375 * gb / k));
        }
    }
    printf("satz2 k=%d n=%d: %ld pairs, all characters. smallest ratio left/right: (a) %.3f, (1) %.3f, (c) %.3f (must be >= 1); largest N/g_k %.4f (must be <= %.4f)\n",
           k, n, pairs, k > 1 ? worsta : 1.0, worst1, worstc, worstb, 1 / 7.0);
}

// ---------- Theorem 4 ----------
static void satz4(int n, int k, double eta, int rep) {
    Rng rng(n * 1000 + k);
    double pi = k * (double)(n - k) / ((n - 2.0 * k + 1) * (2.0 * n - 3 * k));
    int m = (int)floor((1 - eta) * (1 - pi) * log(n) / pi);
    double bound = 2 * pow(n, -eta) + exp(2.3 * k * log(n) / n) - 1;
    vector<vector<double>> X(n + 1, vector<double>(k + 1, 0)), Y = X;
    X[1][0] = 1;
    for (int i = 1; i < n; i++) for (int c = 0; c <= k; c++) { X[i + 1][c] = X[i][c] + Y[i][c]; Y[i + 1][c] = c ? 2 * X[i][c - 1] : 0; }
    for (int kind = 0; kind < 3; kind++) {
        Tree T = kind == 0 ? fromInsert(n, rng, 0) : kind == 1 ? balanced(n) : fromInsert(n, rng, 1);
        auto o = order(T);
        vector<int> sz(2 * n - 2, 1), par(2 * n - 2, 0);
        vector<array<int, 2>> ch(2 * n - 2, {-1, -1});
        for (auto [v, p] : o) { par[v] = p; if (v >= n) { int q = 0; sz[v] = 0; for (int w : T.nb[v]) if (w != p) { ch[v][q++] = w; sz[v] += sz[w]; } } }
        uniform_real_distribution<double> U(0, 1);
        vector<int> up(2 * n - 2), dn(2 * n - 2);
        int root = T.nb[0][0], win = 0, cover = 0;
        auto wt = [&](int v, int msg, int c) { return c < 0 ? 0.0 : msg == 3 ? Y[sz[v]][c] : X[sz[v]][c]; };
        long checked = 0;
        for (int q = 0; q < rep; q++) {
            vector<int> sum(2 * (2 * n - 2), 0); vector<char> cov(2 * n - 2, 0);
            for (int i = 0; i < m; i++) {
                // draw x uniformly from A_k(T), exactly via the counts X, Y; leaf 0 has colour a
                vector<array<int, 3>> st;
                auto pick = [&](vector<array<int, 4>>& opt, vector<double>& w) { double s = 0; for (double z : w) s += z; double u = U(rng) * s; size_t j = 0; while (j + 1 < w.size() && u >= w[j]) u -= w[j++]; return opt[j]; };
                { vector<array<int, 4>> op{{1, k, 0, 0}, {3, k, 0, 0}, {2, k - 1, 0, 0}}; vector<double> w{wt(root, 1, k), wt(root, 3, k), wt(root, 2, k - 1)}; auto z = pick(op, w); st.push_back({root, z[0], z[1]}); }
                while (!st.empty()) {
                    auto [v, msg, c] = st.back(); st.pop_back();
                    up[v] = msg;
                    if (v < n) continue;
                    int l = ch[v][0], r = ch[v][1];
                    vector<array<int, 4>> op; vector<double> w;
                    for (int ml = 1; ml <= 3; ml++) for (int mr = 1; mr <= 3; mr++) if (jn(ml, mr) == msg) {
                        int rest = c - ((ml & mr) == 0);
                        for (int cl = 0; cl <= rest; cl++) { double z = wt(l, ml, cl) * wt(r, mr, rest - cl); if (z > 0) { op.push_back({ml, mr, cl, rest - cl}); w.push_back(z); } }
                    }
                    auto z = pick(op, w);
                    st.push_back({l, z[0], z[2]}); st.push_back({r, z[1], z[3]});
                }
                dn[root] = 1;
                for (int j = (int)o.size() - 1; j >= 0; j--) { int v = o[j][0]; if (v >= n) { dn[ch[v][0]] = jn(dn[v], up[ch[v][1]]); dn[ch[v][1]] = jn(dn[v], up[ch[v][0]]); } }
                auto cost = [](int a, int b, int c, int d) { int p = jn(a, b), r = jn(c, d); return !(a & b) + !(c & d) + !(p & r); };
                for (int v = n; v < 2 * n - 2; v++) if (v != root) {
                    int p = par[v], sib = ch[p][0] == v ? ch[p][1] : ch[p][0];
                    int a = up[ch[v][0]], b = up[ch[v][1]], c = up[sib], d = dn[p], t = cost(a, b, c, d);
                    sum[2 * v] += cost(a, c, b, d) - t; sum[2 * v + 1] += cost(a, d, b, c) - t;
                    if (a == b && c == d && (a & c) == 0) cov[v] = 1;
                }
                if (q == 0 && i < 20) {  // compare with full Fitch counts on T and on a neighbour
                    vector<u64> x(n); for (int l = 0; l < n; l++) x[l] = l && up[l] == 2;
                    u64 c[10]; score(T, o, x.data(), c, 10); int t = 0; for (int j = 0; j < 10; j++) t |= (c[j] & 1) << j;
                    if (t != k) { printf("SAMPLER WRONG\n"); exit(1); }
                    checked++;
                }
            }
            bool w = true, cv = true;
            for (int v = n; v < 2 * n - 2; v++) if (v != root) { w &= sum[2 * v] > 0 && sum[2 * v + 1] > 0; cv &= cov[v]; }
            if (w && !cv) { printf("STEP (i) VIOLATED\n"); exit(1); }
            win += w; cover += cv;
        }
        printf("satz4 n=%d k=%d eta=%.2f m=%d %s: beats all neighbours %d/%d, all edges covered %d/%d, bound %.3f%s\n", n, k, eta, m,
               kind == 0 ? "caterpillar" : kind == 1 ? "balanced" : "random", win, rep, cover, rep, bound, win > bound * rep + 3 * sqrt(rep * 0.25) ? "  VIOLATION" : "");
    }
}
int main(int c, char** v) {
    string s = c > 1 ? v[1] : "";
    if (s == "windows") windows(atoi(v[2]));
    else if (s == "satz2") satz2(atoi(v[2]));
    else if (s == "satz4") satz4(atoi(v[2]), atoi(v[3]), atof(v[4]), atoi(v[5]));
    else { fprintf(stderr, "see header\n"); return 1; }
}
