// Exact checker for the certificates of BEWEIS.md.  Integers only; shares no code with the search programs.
//
// usage: check_cert SHAPES THREADS CERT...        exit code 0 and "ALL PAIRS COVERED" iff everything holds
//        option -full (first argument): do not use symmetries of the tree (slow, cross-check)
//
// SHAPES: one binary tree per line, nested brackets, leaves 0..n-1.
//   Checked here: every line is a binary tree on 0..n-1, no two lines are isomorphic as unrooted trees, and
//   sum n!/|Aut| = (2n-5)!!, so the list contains every shape exactly once.
// CERT: text file
//   n k Q eps          (all table entries are integers, to be divided by Q)
//   g  g_1 ... g_L     (L = floor(n/2))
//   p  t s w value     (phi)
//   q  a b w d value   (theta: t(x)=a, s(y)=b, w(x)=w, w(y)=w+d, y = x with one leaf flipped)
//   r  a b w d value   (eta: the same with y = x with two leaves flipped, |d| <= 2)
//   T  indices         (shapes claimed for T, 0-based line numbers)
//   S  indices
// Missing entries are 0.
//
// For a shape T:  A(T) = min over s of  sum_x phi(t,s,w) + sum_{x,i} theta(t(x), s(x^i), w(x), w(x^i)-w(x))
//                                          + sum_{x,i<j} eta(t(x), s(x^ij), w(x), w(x^ij)-w(x)),
// for a shape S:  B(S) = min over t of  sum_x [ (s-k)[t=k] Q + g(t)-g(s) - eps[t<k<=s] - phi(t,s,w) ] - sum_{x,i} theta(...) - sum_{x,i<j} eta(...),
// x over the non-constant characters up to complement, the free function having steps <= 1 and values in 1..w(x).
// Both minima are minimum cuts.  We compute a flow, re-check it arc by arc, and use its value, a lower bound for the cut.
// The pair (T,S) is covered if A(T) + B(S) > -eps.
#include "common.hpp"

// ---------- quotient of the character graph by symmetries of T ----------
struct Quot { int n, N; vector<int> t, w; vector<ll> size; vector<int> a, b; vector<int> nb, nb2; };   // nb[N][3][3], nb2[N][5][5]: characters at distance 1, 2, counted by dt, dw
static void leaves_in_order(const Tree& T, int v, int from, vector<int>& out) {
    if (v < T.n) { out.push_back(v); return; }
    vector<pair<string, int>> c; for (int u : T.adj[v]) if (u != from) c.push_back({canon(T, u, v).s, u});
    sort(c.begin(), c.end()); for (auto& q : c) leaves_in_order(T, q.second, v, out);
}
static Quot quotient(const Tree& T, bool full) {
    int n = T.n; u32 H = 1u << (n - 1), all = 2 * H - 1; auto t = changes(T);
    auto half = [&](u32 y) { return y & H ? all ^ y : y; };
    vector<u32> rep(H); for (u32 x = 0; x < H; x++) rep[x] = x;
    if (!full) {
        // generators: for a node or edge with two isomorphic branches, swap them
        vector<vector<pair<int, int>>> gens;
        auto add = [&](int u, int fu, int v, int fv) {
            if (canon(T, u, fu).s != canon(T, v, fv).s) return;
            vector<int> p, q; leaves_in_order(T, u, fu, p); leaves_in_order(T, v, fv, q);
            vector<pair<int, int>> g; for (size_t i = 0; i < p.size(); i++) g.push_back({p[i], q[i]});
            gens.push_back(g);
        };
        for (int v = n; v < 2 * n - 2; v++) for (int i = 0; i < 3; i++) {
            add(T.adj[v][i], v, T.adj[v][(i + 1) % 3], v);
            int u = T.adj[v][i]; if (u > v) add(u, v, v, u);
        }
        vector<vector<u32>> img;
        for (auto& g : gens) {
            vector<u32> y(H);
            for (u32 x = 0; x < H; x++) {
                u32 z = x; for (auto& q : g) { u32 d = (x >> q.first ^ x >> q.second) & 1; z ^= d << q.first | d << q.second; }
                y[x] = half(z); if (t[y[x]] != t[x]) die("not a symmetry");           // all that is needed
            }
            img.push_back(y);
        }
        for (bool ch = true; ch;) {
            ch = false;
            for (auto& y : img) for (u32 x = 0; x < H; x++) { u32 m = min(rep[x], rep[y[x]]); if (rep[x] != m || rep[y[x]] != m) { rep[x] = rep[y[x]] = m; ch = true; } }
        }
        for (u32 x = 0; x < H; x++) if (rep[rep[x]] != rep[x]) die("orbit");
    }
    Quot q; q.n = n; vector<int> id(H, -1); q.N = 0;
    auto wt = [&](u32 x) { int c = __builtin_popcount(x); return min(c, n - c); };
    for (u32 x = 1; x < H; x++) if (rep[x] == x) { id[x] = q.N++; q.t.push_back(t[x]); q.w.push_back(wt(x)); }
    q.size.assign(q.N, 0); for (u32 x = 1; x < H; x++) q.size[id[rep[x]]]++;
    q.nb.assign((size_t)q.N * 9, 0); q.nb2.assign((size_t)q.N * 25, 0); vector<uint64_t> ed;
    for (u32 x = 1; x < H; x++) if (rep[x] == x) for (int i = 0; i < n; i++) {
        u32 y = half(x ^ 1u << i); if (!y) continue;
        int dt = t[y] - t[x], dw = wt(y) - wt(x); if (abs(dt) > 1 || abs(dw) > 1) die("step");
        q.nb[(size_t)id[x] * 9 + (dt + 1) * 3 + dw + 1]++;
        int u = id[x], v = id[rep[y]]; if (u != v) ed.push_back((uint64_t)min(u, v) << 32 | max(u, v));
    }
    for (u32 x = 1; x < H; x++) if (rep[x] == x) for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) {
        u32 y = half(x ^ 1u << i ^ 1u << j); if (!y) continue;
        int dt = t[y] - t[x], dw = wt(y) - wt(x); if (abs(dt) > 2 || abs(dw) > 2) die("step");
        q.nb2[(size_t)id[x] * 25 + (dt + 2) * 5 + dw + 2]++;
    }
    // the neighbours of a representative meet every neighbouring orbit, so all edges between orbits are found
    sort(ed.begin(), ed.end()); ed.erase(unique(ed.begin(), ed.end()), ed.end());
    for (auto e : ed) { q.a.push_back(e >> 32); q.b.push_back((int)(e & 0xffffffff)); }
    return q;
}

// ---------- certificate ----------
struct Cert {
    int n, k, L; ll Q, eps; vector<ll> g, phi, th, eta; vector<int> Ts, Ss;
    ll& P(int t, int s, int w) { return phi[((size_t)t * (L + 1) + s) * (L + 1) + w]; }
    ll& H(int a, int b, int w, int d) { return th[(((size_t)a * (L + 1) + b) * (L + 1) + w) * 3 + d + 1]; }
    ll& E(int a, int b, int w, int d) { return eta[(((size_t)a * (L + 1) + b) * (L + 1) + w) * 5 + d + 2]; }
};
static Cert read_cert(const char* fn) {
    ifstream f(fn); if (!f) die(string("cannot open ") + fn); Cert c; string line;
    getline(f, line); { stringstream s(line); if (!(s >> c.n >> c.k >> c.Q >> c.eps)) die("header"); }
    if (c.eps <= 0 || c.Q <= 0) die("eps, Q"); c.L = c.n / 2; int L = c.L; c.g.assign(L + 1, 0); c.phi.assign((size_t)(L + 1) * (L + 1) * (L + 1), 0); c.th.assign(c.phi.size() * 3, 0); c.eta.assign(c.phi.size() * 5, 0);
    while (getline(f, line)) {
        stringstream s(line); string h; if (!(s >> h)) continue;
        if (h == "g") { for (int i = 1; i <= L; i++) if (!(s >> c.g[i])) die("g"); }
        else if (h == "p") { int t, u, w; ll v; if (!(s >> t >> u >> w >> v) || t < 1 || u < 1 || w > L || t > w || u > w) die("p"); c.P(t, u, w) = v; }
        else if (h == "q") { int a, b, w, d; ll v; if (!(s >> a >> b >> w >> d >> v) || a < 1 || b < 1 || w < 1 || w > L || w + d < 1 || w + d > L || abs(d) > 1 || a > w || b > w + d) die("q"); c.H(a, b, w, d) = v; }
        else if (h == "r") { int a, b, w, d; ll v; if (!(s >> a >> b >> w >> d >> v) || a < 1 || b < 1 || w < 1 || w > L || w + d < 1 || w + d > L || abs(d) > 2 || a > w || b > w + d) die("r"); c.E(a, b, w, d) = v; }
        else if (h == "T" || h == "S") { int i; while (s >> i) (h == "T" ? c.Ts : c.Ss).push_back(i); }
        else die("line " + line);
    }
    return c;
}

// ---------- minimum cut ----------
static const ll INF = (ll)1 << 58;
static ll bound(const Quot& q, Cert& c, bool sideS) {
    // first[x] = number of cut variables before x;  z(x,l) = [label > l], l = 1..w-1
    vector<int> first(q.N + 1, 0); for (int x = 0; x < q.N; x++) first[x + 1] = first[x] + q.w[x] - 1;
    int s = first[q.N], t = s + 1; Flow F(s + 2); ll base = 0; vector<ll> cost(c.L + 1);
    const ll lim = ((ll)1 << 57) >> (q.n + 1);   // sum over all characters and labels of a node stays below INF
    for (int x = 0; x < q.N; x++) {
        int own = q.t[x], w = q.w[x]; if (own < 1 || own > w) die("range"); ll mn = INT64_MAX;
        for (int l = 1; l <= w; l++) {
            ll v = 0;
            if (!sideS) v = c.P(own, l, w);
            else v = (l == c.k ? (own - c.k) * c.Q : 0) + c.g[l] - c.g[own] - (l < c.k && c.k <= own ? c.eps : 0) - c.P(l, own, w);
            for (int dt = -1; dt <= 1; dt++) for (int dw = -1; dw <= 1; dw++) {
                ll m = q.nb[(size_t)x * 9 + (dt + 1) * 3 + dw + 1]; if (!m) continue;
                // side T: the neighbour y=x^i is the start of the arc y->x, label s(x)=l.  side S: arc x->y, label t(x)=l.
                if (!sideS) v += m * c.H(own + dt, l, w + dw, -dw); else v -= m * c.H(l, own + dt, w, dw);
            }
            for (int dt = -2; dt <= 2; dt++) for (int dw = -2; dw <= 2; dw++) {
                ll m = q.nb2[(size_t)x * 25 + (dt + 2) * 5 + dw + 2]; if (!m) continue;
                if (!sideS) v += m * c.E(own + dt, l, w + dw, -dw); else v -= m * c.E(l, own + dt, w, dw);
            }
            if (v > lim || v < -lim) die("entry too large");
            cost[l] = v * q.size[x]; mn = min(mn, cost[l]);
        }
        base += mn;
        for (int l = 1; l <= w; l++) F.arc(l == 1 ? s : first[x] + l - 2, l == w ? t : first[x] + l - 1, cost[l] - mn, l == 1 || l == w ? 0 : INF);
        // reverse INF: label > l implies label > l-1
    }
    for (size_t e = 0; e < q.a.size(); e++) for (int o = 0; o < 2; o++) {
        int x = o ? q.b[e] : q.a[e], y = o ? q.a[e] : q.b[e];
        for (int l = 2; l <= q.w[x] - 1; l++) { if (l - 1 > q.w[y] - 1) die("weights"); F.arc(first[x] + l - 1, first[y] + l - 2, INF, 0); }   // label(x) > l  =>  label(y) > l-1
    }
    return base + F.run(s, t);
}

int main(int argc, char** argv) {
    bool full = argc > 1 && !strcmp(argv[1], "-full"); if (full) argv++, argc--;
    if (argc < 4) die("usage");
    vector<Tree> tr = read_shapes(argv[1]); int n = tr[0].n, m = tr.size();
    int th = atoi(argv[2]); vector<Cert> cs; for (int i = 3; i < argc; i++) { cs.push_back(read_cert(argv[i])); if (cs.back().n != n || cs.back().k != cs[0].k) die("n, k"); for (auto& v : {cs.back().Ts, cs.back().Ss}) for (int j : v) if (j < 0 || j >= m) die("index"); }
    int C = cs.size(); const ll NO = INT64_MIN; vector<vector<ll>> A(C, vector<ll>(m, NO)), B = A;
    vector<char> need(m, 0); for (auto& c : cs) { for (int j : c.Ts) need[j] = 1; for (int j : c.Ss) need[j] = 1; }
    atomic<int> nx{0}; vector<thread> team;
    for (int h = 0; h < th; h++) team.emplace_back([&] { for (int j; (j = nx++) < m;) if (need[j]) {
        Quot q = quotient(tr[j], full);
        for (int i = 0; i < C; i++) {
            if (find(cs[i].Ts.begin(), cs[i].Ts.end(), j) != cs[i].Ts.end()) A[i][j] = bound(q, cs[i], false);
            if (find(cs[i].Ss.begin(), cs[i].Ss.end(), j) != cs[i].Ss.end()) B[i][j] = bound(q, cs[i], true);
        } } });
    for (auto& t : team) t.join();
    vector<char> cov((size_t)m * m, 0);
    for (int i = 0; i < C; i++) {
        ll a = 0, b = 0, got = 0;
        for (int x : cs[i].Ts) for (int y : cs[i].Ss) if (A[i][x] + B[i][y] > -cs[i].eps) { cov[(size_t)x * m + y] = 1; got++; }
        for (int x : cs[i].Ts) a = min(a, A[i][x]); for (int y : cs[i].Ss) b = min(b, B[i][y]);
        printf("%s: k=%d  %zu x %zu pairs, covered %lld, min A = %lld, min B = %lld, eps = %lld (unit 1/%lld)\n", argv[3 + i], cs[i].k, cs[i].Ts.size(), cs[i].Ss.size(), got, a, b, cs[i].eps, cs[i].Q);
    }
    ll cnt = 0; for (char c : cov) cnt += c;
    printf("n = %d, k = %d: covered %lld of %lld shape pairs%s\n", n, cs[0].k, cnt, (ll)m * m, full ? " (without symmetries)" : "");
    if (cnt == (ll)m * m) { puts("ALL PAIRS COVERED"); return 0; }
    puts("NOT COMPLETE"); return 1;
}
