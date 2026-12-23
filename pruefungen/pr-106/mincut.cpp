// Independent check of the tables for n = 15, 16, 17 (kleine-k/BEWEIS.md, sections 3 and 4).
// usage: mincut SHAPES THREADS [-nosym] [-limit m] TABLE...
//
// For a fixed function (scores of one tree) the balance is a sum of costs K_x(v) in the free value v = sigma(x) in 1..w(x).
// Write K_x(v) = K_x(1) + sum_{l<v} d(x,l), d(x,l) = K_x(l+1) - K_x(l).  Admissible sigma <-> sets C of points (x,l), 1 <= l < w(x)
// ("sigma(x) > l") with (x,l) in C => (y,l-1) in C for y = x and for all neighbours y.  So the minimum is a least-weight closed set.
// Bound used (own derivation): for ANY flow f >= 0 on the arcs (x,l) -> (y,l-1) and any closed C, sum_C (out - in) <= 0, hence
//     sum_C d >= sum_C (d + out - in) >= sum over all points of min(0, d + out - in).
// The flow is found by an augmenting-path search; the bound is then recomputed from the flow alone, and compared with the value of
// an explicit admissible sigma, so the printed minima are exact.
#include "trees.hpp"
struct Table { string name; int n, k, L; i64 Q, eps; vector<i64> g, p, q, r; vector<int> T, S; bool eta = false;
    i64& P(int t, int s, int w) { return p[(t * 9 + s) * 9 + w]; }
    i64& TH(int a, int b, int w, int d) { return q[((a * 9 + b) * 9 + w) * 3 + d + 1]; }
    i64& ET(int a, int b, int w, int d) { return r[((a * 9 + b) * 9 + w) * 5 + d + 2]; } };
static Table read_table(const string& file) {
    Table c; c.name = file; c.p.assign(729, 0); c.q.assign(2187, 0); c.r.assign(3645, 0); auto lines = read_list(file);
    std::set<string> seen; bool first = true;
    for (auto& ln : lines) {
        std::istringstream in(ln); auto num = [&] { i64 v; if (!(in >> v)) fail("number in " + file + ": " + ln); return v; };
        if (first) { c.n = num(); c.k = num(); c.Q = num(); c.eps = num(); first = false; c.L = c.n / 2; if (c.L > 8 || c.Q <= 0 || c.eps <= 0) fail("header"); continue; }
        string z; in >> z; string rest; 
        auto rg = [&](i64 v, i64 lo, i64 hi) { if (v < lo || v > hi) fail("index in " + file + ": " + ln); return (int)v; };
        auto once = [&](string key) { if (!seen.insert(key).second) fail("entry twice in " + file + ": " + ln); };
        if (z == "g") { once("g"); c.g.push_back(0); for (int i = 0; i < c.L; i++) c.g.push_back(num()); }
        else if (z == "p") { int t = rg(num(), 1, c.L), s = rg(num(), 1, c.L), w = rg(num(), 1, c.L); once("p" + std::to_string(t * 100 + s * 10 + w)); c.P(t, s, w) = num(); }
        else if (z == "q" || z == "r") { int m = z == "q" ? 1 : 2, a = rg(num(), 1, c.L), b = rg(num(), 1, c.L), w = rg(num(), 1, c.L), d = rg(num(), -m, m); once(z + std::to_string(a * 1000 + b * 100 + w * 10 + d + 2)); (m == 1 ? c.TH(a, b, w, d) : c.ET(a, b, w, d)) = num(); if (m == 2) c.eta = true; }
        else if (z == "T" || z == "S") { once(z); i64 v; while (in >> v) (z == "T" ? c.T : c.S).push_back(v); in.clear(); }
        else fail("line in " + file + ": " + ln);
        if (in >> rest) fail("extra text in " + file + ": " + ln);
    }
    if (c.g.empty()) fail("no g"); return c;
}

// characters of one shape modulo symmetries, with neighbour statistics
struct Shape { int n, N; vector<int> t, w; vector<i64> size; vector<int> start, nb; vector<std::array<uint8_t, 27 * 5>> cnt; };
// cnt[c]: numbers of neighbours by (t(y)-t(x)+1, w(y)-w(x)+1) at 0..8, of two-step neighbours by (dt+2, dw+2) at 9..33
static Shape prepare(const Node& sh, bool sym) {
    Shape X; int n = sh.size; X.n = n; u32 H = 1u << (n - 1), all = 2 * H - 1; auto t = scores(sh); if (t.size() != H) fail("size");
    auto red = [&](u32 y) { return y >= H ? all ^ y : y; };
    vector<uint8_t> w(H); for (u32 x = 0; x < H; x++) { int b = __builtin_popcount(x); w[x] = std::min(b, n - b); if (x && (t[x] < 1 || t[x] > w[x])) fail("1 <= t <= w"); }
    if (t[0]) fail("constant");
    vector<u32> up(H); std::iota(up.begin(), up.end(), 0u); auto find = [&](u32 x) { while (up[x] != x) x = up[x] = up[up[x]]; return x; };
    if (sym) { vector<std::array<int, 3>> g; swaps(sh, 0, g);
        for (auto [a, b, m] : g) { u32 M = (1u << m) - 1; if (b + m > n || a + m > b) fail("blocks"); for (u32 x = 0; x < H; x++) { u32 A = x >> a & M, B = x >> b & M; u32 y = red((x & ~(M << a | M << b)) | A << b | B << a); if (t[y] != t[x]) fail("not a symmetry"); u32 p = find(x), q = find(y); if (p != q) up[std::max(p, q)] = std::min(p, q); } } }
    vector<int> id(H, -1); X.N = 0; vector<u32> rep; for (u32 x = 1; x < H; x++) if (find(x) == x) { id[x] = X.N++; rep.push_back(x); X.size.push_back(0); X.t.push_back(t[x]); X.w.push_back(w[x]); }
    for (u32 x = 1; x < H; x++) { id[x] = id[find(x)]; X.size[id[x]]++; if (t[x] != X.t[id[x]] || w[x] != X.w[id[x]]) fail("class"); }
    X.cnt.resize(X.N); X.start.push_back(0); vector<int> l;
    for (int c = 0; c < X.N; c++) { u32 x = rep[c]; auto& C = X.cnt[c]; C.fill(0); l.clear();
        for (int i = 0; i < n; i++) { u32 y = red(x ^ 1u << i); if (y) { int a = t[y] - t[x] + 1, b = w[y] - w[x] + 1; if (a < 0 || a > 2 || b < 0 || b > 2) fail("step"); C[a * 3 + b]++; l.push_back(id[y]); }
            for (int j = 0; j < i; j++) { u32 z = red(x ^ 1u << i ^ 1u << j); if (z) { int a = t[z] - t[x] + 2, b = w[z] - w[x] + 2; if (a < 0 || a > 4 || b < 0 || b > 4) fail("step2"); C[9 + a * 5 + b]++; } } }
        std::sort(l.begin(), l.end()); l.erase(std::unique(l.begin(), l.end()), l.end()); for (int d : l) if (d != c) X.nb.push_back(d); X.start.push_back(X.nb.size()); }
    return X;
}

struct Result { i64 lower, upper; };
static Result minimum(const Shape& X, Table& c, bool sideT) {
    int N = X.N; vector<int> off(N + 1, 0); for (int x = 0; x < N; x++) off[x + 1] = off[x] + X.w[x] - 1; int V = off[N];
    vector<i64> d(V); i64 base = 0; i128 total = 0;
    for (int x = 0; x < N; x++) { i64 K[10]; int tx = X.t[x], w = X.w[x]; auto& C = X.cnt[x];
        for (int v = 1; v <= w; v++) { i128 s;
            if (sideT) { s = c.P(tx, v, w); for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) if (C[a * 3 + b]) s += (i128)C[a * 3 + b] * c.TH(tx + a - 1, v, w + b - 1, 1 - b);
                if (c.eta) for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) if (C[9 + a * 5 + b]) s += (i128)C[9 + a * 5 + b] * c.ET(tx + a - 2, v, w + b - 2, 2 - b); }
            else { s = (v == c.k ? (i128)(tx - c.k) * c.Q : 0) + c.g[v] - c.g[tx] - (v < c.k && c.k <= tx ? c.eps : 0) - c.P(v, tx, w);
                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) if (C[a * 3 + b]) s -= (i128)C[a * 3 + b] * c.TH(v, tx + a - 1, w, b - 1);
                if (c.eta) for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) if (C[9 + a * 5 + b]) s -= (i128)C[9 + a * 5 + b] * c.ET(v, tx + a - 2, w, b - 2); }
            s *= X.size[x]; total += 2 * (s < 0 ? -s : s); if (total > (i128)1 << 61) fail("numbers too large"); K[v] = s; }
        base += K[1]; for (int l = 1; l < w; l++) d[off[x] + l - 1] = K[l + 1] - K[l]; }
    // arcs (x,l) -> (y,l-1), y = x or neighbour
    vector<int> st(V + 1, 0), ist(V + 1, 0), to, from, ein;
    for (int x = 0; x < N; x++) for (int l = 1; l < X.w[x]; l++) { if (l > 1) { to.push_back(off[x] + l - 2); for (int e = X.start[x]; e < X.start[x + 1]; e++) { int y = X.nb[e]; if (l - 1 > X.w[y] - 1) fail("range"); to.push_back(off[y] + l - 2); } } st[off[x] + l] = to.size(); }
    int E = to.size(); from.resize(E); ein.resize(E); for (int v = 0; v < V; v++) for (int e = st[v]; e < st[v + 1]; e++) from[e] = v;
    for (int e = 0; e < E; e++) ist[to[e] + 1]++; for (int v = 0; v < V; v++) ist[v + 1] += ist[v]; { auto p = ist; for (int e = 0; e < E; e++) ein[p[to[e]]++] = e; }
    vector<i64> f(E, 0), r = d;            // r = remaining weight: < 0 still to send, > 0 still free
    vector<int> dist(V), cur(V), icur(V), order; order.reserve(V);
    for (;;) {                              // Dinic: distances to a point with r > 0, computed backwards
        std::fill(dist.begin(), dist.end(), -1); order.clear(); for (int v = 0; v < V; v++) if (r[v] > 0) dist[v] = 0, order.push_back(v);
        bool open = false;
        for (size_t h = 0; h < order.size(); h++) { int v = order[h]; if (r[v] < 0) open = true;
            for (int i = ist[v]; i < ist[v + 1]; i++) { int u = from[ein[i]]; if (dist[u] < 0) dist[u] = dist[v] + 1, order.push_back(u); }          // u -> v unbounded
            for (int e = st[v]; e < st[v + 1]; e++) if (f[e] > 0 && dist[to[e]] < 0) dist[to[e]] = dist[v] + 1, order.push_back(to[e]); }           // take back flow
        if (!open) break;
        for (int v = 0; v < V; v++) cur[v] = st[v], icur[v] = ist[v];
        auto dfs = [&](auto&& self, int v, i64 amount) -> i64 {
            i64 done = 0; if (r[v] > 0) { i64 a = std::min(amount, r[v]); r[v] -= a; done += a; if (done == amount) return done; }
            for (; cur[v] < st[v + 1]; cur[v]++) { int e = cur[v], u = to[e]; if (dist[u] != dist[v] - 1) continue; i64 a = self(self, u, amount - done); f[e] += a; done += a; if (done == amount) return done; }
            for (; icur[v] < ist[v + 1]; icur[v]++) { int e = ein[icur[v]], u = from[e]; if (f[e] <= 0 || dist[u] != dist[v] - 1) continue; i64 a = self(self, u, std::min(amount - done, f[e])); f[e] -= a; done += a; if (done == amount) return done; }
            return done; };
        for (int v = 0; v < V; v++) if (r[v] < 0 && dist[v] >= 0) { i64 a = dfs(dfs, v, -r[v]); r[v] += a; }
    }
    // lower bound from the flow alone
    vector<i128> z(V); for (int v = 0; v < V; v++) z[v] = d[v]; for (int e = 0; e < E; e++) { if (f[e] < 0) fail("negative flow"); z[from[e]] += f[e]; z[to[e]] -= f[e]; }
    i128 lo = base; for (auto a : z) if (a < 0) lo += a;
    // explicit sigma: points that cannot reach free room form a closed set
    i128 hi = 0; vector<int> sg(N); hi = base; for (int x = 0; x < N; x++) { int v = 1; while (v < X.w[x] && dist[off[x] + v - 1] < 0) v++; for (int l = v; l < X.w[x]; l++) if (dist[off[x] + l - 1] < 0) fail("not closed"); sg[x] = v; for (int l = 1; l < v; l++) hi += d[off[x] + l - 1]; }
    for (int x = 0; x < N; x++) for (int e = X.start[x]; e < X.start[x + 1]; e++) if (abs(sg[x] - sg[X.nb[e]]) > 1) fail("sigma not admissible");
    if (lo != hi) fail("bound not tight"); return {(i64)lo, (i64)hi};
}

// For T = S the balance gives P + R = 0, hence A + B <= 0 for equal shapes: used below as a test of the program.
int main(int argc, char** argv) {
    int n, th = atoi(argv[2]); auto sh = load_shapes(argv[1], n); bool sym = true; int limit = 1 << 30; vector<Table> tabs;
    for (int i = 3; i < argc; i++) { string a = argv[i]; if (a == "-nosym") sym = false; else if (a == "-limit") limit = atoi(argv[++i]); else tabs.push_back(read_table(a)); }
    int M = sh.size(), T = tabs.size(); int k = tabs[0].k; for (auto& t : tabs) { if (t.n != n || t.k != k) fail("n, k of table"); for (auto* v : {&t.T, &t.S}) { for (int i : *v) if (i < 0 || i >= M) fail("index"); std::sort(v->begin(), v->end()); v->erase(std::unique(v->begin(), v->end()), v->end()); } }
    vector<vector<i64>> A(T, vector<i64>(M)), B = A; std::atomic<int> ready{0};
    parallel(th, M, [&](int i) { if (i >= limit) return; Shape X = prepare(sh[i], sym);
        for (int t = 0; t < T; t++) { if (std::binary_search(tabs[t].T.begin(), tabs[t].T.end(), i)) A[t][i] = minimum(X, tabs[t], true).lower; if (std::binary_search(tabs[t].S.begin(), tabs[t].S.end(), i)) B[t][i] = minimum(X, tabs[t], false).lower; }
        int z = ++ready; if (z % 100 == 0) { fprintf(stderr, "%d shapes done\n", z); } });
    vector<char> cov((size_t)M * M, 0);
    for (int t = 0; t < T; t++) { i64 ma = INT64_MAX, mb = INT64_MAX, worst = INT64_MAX; size_t c = 0; for (int i : tabs[t].T) if (i < limit) ma = std::min(ma, A[t][i]); for (int j : tabs[t].S) if (j < limit) mb = std::min(mb, B[t][j]);
        for (int i : tabs[t].T) for (int j : tabs[t].S) if (i < limit && j < limit) { i128 s = (i128)A[t][i] + B[t][j]; if (i == j && s > 0) fail("A + B > 0 for T = S"); worst = std::min<i64>(worst, s); if (s > -(i128)tabs[t].eps) { cov[(size_t)i * M + j] = 1; c++; } }
        printf("%s: %zu x %zu, accepted %zu, min A = %ld, min B = %ld, min A+B = %ld, eps = %ld\n", tabs[t].name.substr(tabs[t].name.rfind('/') + 1).c_str(), tabs[t].T.size(), tabs[t].S.size(), c, (long)ma, (long)mb, (long)worst, (long)tabs[t].eps); }
    size_t c = 0, diag = 0; for (int i = 0; i < M; i++) { diag += cov[(size_t)i * M + i]; for (int j = 0; j < M; j++) c += cov[(size_t)i * M + j]; }
    printf("n = %d, k = %d%s: %zu of %zu ordered pairs of shapes accepted, %zu of %d pairs (i,i)\n%s\n", n, k, sym ? "" : " (no symmetries)", c, (size_t)M * M, diag, M, c == (size_t)M * M ? "COMPLETE" : "NOT COMPLETE"); return c != (size_t)M * M;
}
