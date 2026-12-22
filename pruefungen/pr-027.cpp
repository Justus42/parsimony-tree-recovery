// Independent check of umhaengen/BEWEIS.md (pull request 27, commit e3b08224). Shares no code with that folder.
//
//   g++ -O2 -march=native -frounding-math -ffp-contract=off -std=c++17 -pthread pr-027.cpp -o pr-027
//   ./pr-027 brute 16     all tree shapes, all prune-and-regraft moves, all characters, counted directly
//   ./pr-027 finite 24    boundary cases (R1), (R2) for k <= 24, exact integers, from the five-state count, not from (7)
//   ./pr-027 kernel       Lemma K (an optional constant replaces 1/8; 0.8 must fail), interval arithmetic with directed rounding, derivatives in y, no square root in G
//   ./pr-027 tail         Lemma T, same arithmetic, plus the constants that carry it from k = 20 to all k
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <array>
#include <atomic>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <vector>
#include <functional>
#include <mutex>
using namespace std;
typedef __int128 i128;
typedef uint64_t u64;
static const int THREADS = 4;

static string str(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0; if (neg) v = -v;
    string s; while (v) { s += char('0' + int(v % 10)); v /= 10; }
    if (neg) s += '-';
    reverse(s.begin(), s.end()); return s;
}
static void parallel(long n, function<void(long)> f) {
    atomic<long> next(0); vector<thread> t;
    for (int i = 0; i < THREADS; i++) t.emplace_back([&] { fesetround(FE_UPWARD); for (long j; (j = next++) < n;) f(j); });
    for (auto &x : t) x.join();
}

// ---------------------------------------------------------------- polynomials with exact integers
typedef vector<i128> Poly;
static Poly mul(const Poly &a, const Poly &b, int L) {
    Poly r(L, 0);
    for (int i = 0; i < (int)a.size() && i < L; i++) if (a[i] != 0)
        for (int j = 0; j < (int)b.size() && i + j < L; j++) r[i + j] += a[i] * b[j];
    return r;
}
static vector<Poly> make_X(int n, int L) {  // X_{d+1} = X_d + 2z X_{d-1}
    vector<Poly> X(n + 1, Poly(L, 0));
    if (n >= 1) X[1][0] = 1;
    for (int d = 2; d <= n; d++) for (int i = 0; i < L; i++) X[d][i] = X[d - 1][i] + (i ? 2 * X[d - 2][i - 1] : 0);
    return X;
}
static Poly make_Y(const vector<Poly> &X, int d, int L) {
    Poly y(L, 0); if (d == 0) { y[0] = 1; return y; }
    for (int i = 1; i < L; i++) y[i] = 2 * X[d - 1][i - 1];
    return y;
}

// ---------------------------------------------------------------- brute force
struct Tree {               // unrooted, leaves 0..n-1, inner n..2n-3
    int n; vector<vector<int>> adj;
};
static string canon_from(const Tree &t, int v, int p) {
    if (t.adj[v].size() == 1 && p >= 0) return "o";
    vector<string> c; for (int w : t.adj[v]) if (w != p) c.push_back(canon_from(t, w, v));
    sort(c.begin(), c.end()); string s = "("; for (auto &x : c) s += x; return s + ")";
}
static string canon(const Tree &t) { string b; for (int i = 0; i < t.n; i++) { string s = canon_from(t, i, -1); if (b.empty() || s < b) b = s; } return b; }
static vector<Tree> shapes(int n) {
    Tree t; t.n = 3; t.adj = {{3}, {3}, {3}, {0, 1, 2}};
    vector<Tree> cur{t};
    for (int m = 4; m <= n; m++) {
        map<string, Tree> next;
        for (auto &s : cur) {
            // relabel: inner nodes shift by one, new leaf is m-1, new inner node is 2m-3
            Tree b; b.n = m; b.adj.assign(2 * m - 2, {});
            auto f = [&](int v) { return v < m - 1 ? v : v + 1; };
            for (int v = 0; v < (int)s.adj.size(); v++) for (int w : s.adj[v]) b.adj[f(v)].push_back(f(w));
            for (int v = 0; v < 2 * m - 3; v++) for (int w : b.adj[v]) if (v < w) {
                Tree c = b; int x = 2 * m - 3;
                *find(c.adj[v].begin(), c.adj[v].end(), w) = x; *find(c.adj[w].begin(), c.adj[w].end(), v) = x;
                c.adj[x] = {v, w, m - 1}; c.adj[m - 1] = {x};
                next.emplace(canon(c), c);
            }
        }
        cur.clear(); for (auto &x : next) cur.push_back(x.second);
    }
    return cur;
}
struct Counter {            // bit-parallel Fitch over all characters with leaf 0 coloured a
    int n; size_t W; vector<vector<u64>> leaf, A, Bv; vector<vector<u64>> cost;
    Counter(int n) : n(n), W(max<size_t>(1, (size_t(1) << (n - 1)) / 64)), leaf(n, vector<u64>(W)), A(2 * n, vector<u64>(W)), Bv(A), cost(4, vector<u64>(W)) {
        static const u64 pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
        for (int i = 1; i < n; i++) for (size_t w = 0; w < W; w++) leaf[i][w] = i <= 6 ? pat[i - 1] : ((w >> (i - 7)) & 1 ? ~0ull : 0);
    }
    void add(const u64 *e) { u64 *c0 = cost[0].data(), *c1 = cost[1].data(), *c2 = cost[2].data(), *c3 = cost[3].data();
        for (size_t w = 0; w < W; w++) { u64 c = e[w], t; t = c0[w] & c; c0[w] ^= c; c = t; t = c1[w] & c; c1[w] ^= c; c = t; t = c2[w] & c; c2[w] ^= c; c = t; c3[w] ^= c; } }
    vector<u64> e;
    void visit(const Tree &t, int v, int p) {
        if (t.adj[v].size() == 1) { for (size_t w = 0; w < W; w++) { Bv[v][w] = leaf[v][w]; A[v][w] = ~leaf[v][w]; } return; }
        int c[2], k = 0; for (int w : t.adj[v]) if (w != p) c[k++] = w;
        visit(t, c[0], v); visit(t, c[1], v); join(c[0], c[1], v);
    }
    void join(int x, int y, int v) {
        e.resize(W); const u64 *a1 = A[x].data(), *a2 = A[y].data(), *b1 = Bv[x].data(), *b2 = Bv[y].data(); u64 *a = A[v].data(), *b = Bv[v].data(), *ee = e.data();
        for (size_t w = 0; w < W; w++) { u64 ia = a1[w] & a2[w], ib = b1[w] & b2[w], m = ~(ia | ib); ee[w] = m; a[w] = ia | m; b[w] = ib | m; }
        add(ee);
    }
    void run(const Tree &t) {
        for (auto &c : cost) fill(c.begin(), c.end(), 0);
        int r = t.adj[0][0]; visit(t, r, 0);
        e.resize(W); for (size_t w = 0; w < W; w++) e[w] = ~A[r][w];   // leaf 0 is a
        add(e.data());
    }
};
static int leaves(const Tree &t, int from, int to) { if (t.adj[to].size() == 1) return 1; int s = 0; for (int w : t.adj[to]) if (w != from) s += leaves(t, to, w); return s; }
static set<u64> splits(const Tree &t) {
    set<u64> r; function<u64(int, int)> f = [&](int v, int p) -> u64 { u64 m = v < t.n ? 1ull << v : 0; for (int w : t.adj[v]) if (w != p) m |= f(w, v); r.insert(m); return m; };
    f(t.adj[0][0], 0); return r;
}
static int brute_min(const Tree &t, u64 x) {   // minimum over all colourings of the inner nodes, no Fitch
    int n = t.n, best = 99;
    for (u64 in = 0; in < (1ull << (n - 2)); in++) { u64 c = x | in << n; int s = 0; for (int v = 0; v < 2 * n - 2; v++) for (int w : t.adj[v]) if (v < w) s += ((c >> v) ^ (c >> w)) & 1; best = min(best, s); }
    return best;
}
static bool path(const Tree &t, int v, int p, int s, int e, vector<int> &out) {  // path v .. until edge (s,e) leaves v; out = vertices
    out.push_back(v);
    for (int w : t.adj[v]) if (w != p) { if ((v == s && w == e) || (v == e && w == s)) { out.push_back(w); return true; } if (path(t, w, v, s, e, out)) return true; }
    out.pop_back(); return false;
}
static int brute(int nmin, int nmax) {
    bool ok = true;
    for (int n = nmin; n <= nmax; n++) {
        auto S = shapes(n); int L = n; mutex mu;
        auto X = make_X(n + 1, L);
        long moves = 0, mism = 0, same = 0, small_bad = 0, bigB = 0; map<int, pair<i128, string>> mn; map<int, long> nonpos;
        parallel(S.size(), [&](long si) {
            const Tree &T = S[si]; Counter ct(n), cs(n); ct.run(T);
            if (n <= 7) for (u64 x = 0; x < (1ull << n); x += 2) { int l = 0; for (int b = 0; b < 4; b++) l |= ((ct.cost[b][(x >> 1) / 64] >> ((x >> 1) % 64)) & 1) << b; if (l != brute_min(T, x)) { lock_guard<mutex> g(mu); small_bad++; } }
            vector<vector<u64>> mask(n, vector<u64>(ct.W)); vector<long> base(n);
            u64 valid = n - 1 >= 6 ? ~0ull : (1ull << (1 << (n - 1))) - 1;
            for (int k = 0; k <= n / 2; k++) { for (size_t w = 0; w < ct.W; w++) { u64 m = valid; for (int b = 0; b < 4; b++) m &= (k >> b & 1) ? ct.cost[b][w] : ~ct.cost[b][w]; mask[k][w] = m; base[k] += k * __builtin_popcountll(m); } }
            for (int u = n; u < 2 * n - 2; u++) for (int v : T.adj[u]) {      // cut edge uv, move the side of v
                vector<int> o; for (int w : T.adj[u]) if (w != v) o.push_back(w);
                Tree R = T; int p = o[0], r = o[1];
                *find(R.adj[p].begin(), R.adj[p].end(), u) = r; *find(R.adj[r].begin(), R.adj[r].end(), u) = p; R.adj[u] = {v};
                int B = leaves(T, u, v);
                vector<pair<int, int>> edges; vector<int> st{p}; vector<char> seen(2 * n, 0); seen[p] = 1;
                while (!st.empty()) { int a = st.back(); st.pop_back(); for (int b : R.adj[a]) if (!seen[b]) { seen[b] = 1; edges.push_back({a, b}); st.push_back(b); } }
                for (auto [a, b] : edges) {
                    if ((a == p && b == r) || (a == r && b == p)) continue;
                    Tree Q = R; *find(Q.adj[a].begin(), Q.adj[a].end(), b) = u; *find(Q.adj[b].begin(), Q.adj[b].end(), a) = u; Q.adj[u] = {v, a, b};
                    cs.run(Q); bool eq = n <= 10 && splits(Q) == splits(T);
                    // sizes along the path, read off the tree
                    vector<int> pt; int far = r; if (!path(R, p, r, a, b, pt)) { pt.clear(); far = p; path(R, r, p, a, b, pt); }
                    vector<int> d{leaves(R, pt[0], far)};
                    for (size_t i = 0; i + 1 < pt.size(); i++) { int prev = i ? pt[i - 1] : far, nx = pt[i + 1]; for (int w : R.adj[pt[i]]) if (w != prev && w != nx) d.push_back(leaves(R, pt[i], w)); }
                    d.push_back(leaves(R, pt[pt.size() - 2], pt.back()));
                    int A = 0; for (int x : d) A += x;
                    // closed form (7)
                    Poly Pi{1}, de{1}, ga{0};
                    for (int x : d) { Poly Y = make_Y(X, x, L), t1 = mul(de, Y, L), t2 = mul(ga, X[x], L), t3 = mul(ga, Y, L), t4 = mul(de, X[x], L); Pi = mul(Pi, X[x + 1], L);
                        de.assign(L, 0); ga.assign(L, 0); for (int i = 0; i < L; i++) { de[i] = t1[i] + t2[i]; ga[i] = t3[i] + (i ? t4[i - 1] : 0); } }
                    Poly Phi(L); for (int i = 0; i < L; i++) Phi[i] = X[A + 1][i] - (i ? 2 * X[A][i - 1] : 0) - Pi[i] + 2 * ga[i];
                    Poly D = mul(X[B], Phi, L);
                    string desc = "B=" + to_string(B) + " d="; for (int x : d) desc += to_string(x) + ",";
                    lock_guard<mutex> g(mu); moves++; same += eq; bigB += B > A; if (A + B != n || d.size() < 3) mism++;
                    for (int k = 1; k <= n / 2; k++) {      // a character has at most n/2 changes, so four cost bits are enough up to n = 31
                        long s = 0; for (int bt = 0; bt < 4; bt++) { long c = 0; for (size_t w = 0; w < ct.W; w++) c += __builtin_popcountll(mask[k][w] & cs.cost[bt][w]); s += c << bt; }
                        i128 diff = 2 * (i128)(s - base[k]);          // both colours of leaf 0
                        if (diff != D[k]) mism++;
                        if (n >= 3 * k + 2) { if (!mn.count(k) || diff < mn[k].first) mn[k] = {diff, desc}; if (diff <= 0) nonpos[k]++; }
                    }
                }
            }
        });
        printf("n=%d shapes=%zu moves=%ld (moved side larger: %ld) S=T:%ld mismatches with (7):%ld Fitch/min-colouring:%ld\n", n, S.size(), moves, bigB, same, mism, small_bad);
        for (auto &[k, v] : mn) { printf("    k=%d %s min %s at %s non-positive %ld\n", k, n >= 3 * k + 3 ? "n>=3k+3" : "CONTROL n=3k+2", str(v.first).c_str(), v.second.c_str(), nonpos[k]); if (n >= 3 * k + 3 && nonpos[k]) ok = false; }
        ok &= !same && !mism && !small_bad; fflush(stdout);
    }
    puts(ok ? "BRUTE OK" : "BRUTE FAILED"); return !ok;
}

// ---------------------------------------------------------------- finite range, from the five-state count
struct Fin {
    int k, A; vector<Poly> X, Y; vector<vector<Poly>> XX; i128 best = 0; bool any = false; long count = 0; vector<int> arg, cur;
    Fin(int k, int n) : k(k), A(n) { X = make_X(n + 1, k + 1); for (int d = 0; d <= n; d++) Y.push_back(make_Y(X, d, k + 1)); XX.assign(n + 1, vector<Poly>(n + 1)); for (int a = 1; a <= n; a++) for (int b = 1; a + b <= n; b++) XX[a][b] = mul(X[a], X[b], k + 1); }
    typedef array<Poly, 5> St;   // (a,a) (b,b) (b,*) (*,a) (*,*): message without and with the moved part (coloured a) at the start
    St step(const St &s, int d) {
        int L = k + 1; St r; Poly XY(L); for (int i = 0; i < L; i++) XY[i] = X[d][i] + Y[d][i];
        auto sh = [&](Poly p) { for (int i = L - 1; i > 0; i--) p[i] = p[i - 1]; p[0] = 0; return p; };
        auto ad = [&](initializer_list<Poly> q) { Poly o(L, 0); for (auto &x : q) for (int i = 0; i < L; i++) o[i] += x[i]; return o; };
        r[0] = ad({mul(s[0], XY, L), mul(s[3], X[d], L), mul(s[4], X[d], L)});
        r[1] = ad({mul(s[1], XY, L), mul(s[2], X[d], L), mul(s[4], X[d], L)});
        r[2] = ad({mul(s[2], Y[d], L), sh(mul(s[3], X[d], L))});
        r[3] = ad({mul(s[3], Y[d], L), mul(s[2], X[d], L)});
        r[4] = ad({mul(s[4], Y[d], L), sh(mul(s[0], X[d], L)), sh(mul(s[1], X[d], L))});
        return r;
    }
    St start() { St s; for (auto &p : s) p.assign(k + 1, 0); s[3][0] = 1; return s; }
    // acc = [z^k] of the sum over the steps done so far; rem = leaves not yet used
    void rec(const St &s, int rem, int mx, i128 acc) {
        if (rem == 0) { if (cur.size() >= 3) { count++; if (!any || acc < best) { any = true; best = acc; arg = cur; } } return; }
        for (int d = min(rem, mx); d >= 1; d--) {
            i128 a = acc;
            if (!cur.empty() && rem > d) { const Poly &q = XX[d][rem - d]; for (int i = 0; i <= k - 1; i++) a += 2 * (s[0][i] - s[1][i] - s[2][i]) * q[k - 1 - i]; }
            cur.push_back(d);
            if (rem == d) { rec(s, 0, d, a); } else rec(step(s, d), rem - d, d, a);
            cur.pop_back();
        }
    }
};
static int finite(int kmax) {
    bool ok = true; long total = 0;
    for (int k = 1; k <= kmax; k++) {
        int A = 3 * k + 1; mutex mu; i128 best = 0; bool any = false; long cnt = 0; vector<int> arg;
        parallel(A, [&](long f) { Fin F(k, A); F.cur.push_back(f + 1); F.rec(F.step(F.start(), f + 1), A - (f + 1), f + 1, 0);
            lock_guard<mutex> g(mu); cnt += F.count; if (F.any && (!any || F.best < best)) { any = true; best = F.best; arg = F.arg; } });
        // (R2): all parts 1, moved part B, computed with the full product X_B
        i128 w = 0; bool anyw = false; int wa = 0; int n = 3 * k + 3;
        for (int a = 3; a <= n - 3; a++) {
            Fin F(k, n); auto s = F.start(); Poly sum(k + 1, 0);
            for (int i = 0; i < a - 2; i++) { s = F.step(s, 1); Poly V(k + 1); for (int j = 0; j <= k; j++) V[j] = s[0][j] - s[1][j] - s[2][j]; V = mul(V, F.X[a - 2 - i], k + 1); for (int j = 0; j <= k; j++) sum[j] += V[j]; }
            i128 v = 2 * mul(sum, F.X[n - a], k + 1)[k - 1]; if (!anyw || v < w) { anyw = true; w = v; wa = a; }
        }
        ok &= best > 0 && (!anyw || w > 0); total += cnt;
        printf("k=%d A=%d families=%ld min=%s at", k, A, cnt, str(best).c_str()); for (int x : arg) printf(" %d", x);
        printf(" | all ones, B>=3: min=%s (A=%d)\n", anyw ? str(w).c_str() : "none", wa); fflush(stdout);
    }
    printf("total %ld\n", total); puts(ok ? "FINITE OK" : "FINITE FAILED"); return !ok;
}

// ---------------------------------------------------------------- intervals; rounding mode is upward everywhere; m = -lower end
struct I { double m, h; I(double x = 0) : m(-x), h(x) {} I(double lo, double hi) : m(-lo), h(hi) {} double lo() const { return -m; } };
static I raw(double m, double h) { I r; r.m = m; r.h = h; return r; }
static I operator+(I a, I b) { return raw(a.m + b.m, a.h + b.h); }
static I operator-(I a) { return raw(a.h, a.m); }
static I operator-(I a, I b) { return a + (-b); }
static I operator*(I a, I b) {
    double na = -a.m, nb = -b.m, nh = -a.h;
    return raw(max(max(na * b.m, a.m * b.h), max(a.h * b.m, nh * b.h)), max(max(a.m * b.m, na * b.h), max(a.h * nb, a.h * b.h)));
}
static I inv(I a) { if (!(a.m < 0)) { puts("division by interval with 0"); exit(2); } double lo = -a.m; return raw(-1.0 / a.h, 1.0 / lo); }
static I frac(long p, long q) { return I(double(p)) * inv(I(double(q))); }
static I sqr(I a) { double hi = max(fabs(a.m), fabs(a.h)); double lo = (a.m < 0) ? -a.m : (a.h < 0 ? -a.h : 0); double nl = -lo; return raw(nl * lo, hi * hi); }
static I root(I a) { double lo = max(0.0, a.lo()), s = sqrt(lo); /* rounded up */ while (s > 0 && s * s > lo) s = nextafter(s, 0.0); return raw(-s, sqrt(a.h)); }
struct Cx { I re, im; Cx(I r = I(0.0), I i = I(0.0)) : re(r), im(i) {} };
static Cx operator+(Cx a, Cx b) { return {a.re + b.re, a.im + b.im}; }
static Cx operator-(Cx a) { return {-a.re, -a.im}; }
static Cx operator-(Cx a, Cx b) { return {a.re - b.re, a.im - b.im}; }
static Cx operator*(Cx a, Cx b) { return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static Cx operator*(I s, Cx b) { return {s * b.re, s * b.im}; }
static I norm2(Cx a) { return sqr(a.re) + sqr(a.im); }
static double mag(Cx a) { return sqrt(norm2(a).h); }                   // upper bound
static double mig(Cx a) { return root(norm2(a)).lo(); }                // lower bound
// inv(I) accepts positive intervals only and stops otherwise
static Cx inv(Cx a) { I n = inv(norm2(a)); return {a.re * n, -(a.im * n)}; }
static Cx box(double r) { return {I(-r, r), I(-r, r)}; }
// jets: value, first and second derivative with respect to the real variable y
struct J { Cx v[3]; };
static int ORD = 2;
static J jc(Cx c) { return {{c, Cx(), Cx()}}; }
static J operator+(const J &a, const J &b) { return {{a.v[0] + b.v[0], a.v[1] + b.v[1], a.v[2] + b.v[2]}}; }
static J operator-(const J &a, const J &b) { return {{a.v[0] - b.v[0], a.v[1] - b.v[1], a.v[2] - b.v[2]}}; }
static J operator*(I s, const J &a) { return {{s * a.v[0], s * a.v[1], s * a.v[2]}}; }
static J jm(const J &a, const J &b, int o) {
    J r; r.v[0] = a.v[0] * b.v[0];
    if (o) { r.v[1] = a.v[1] * b.v[0] + a.v[0] * b.v[1]; r.v[2] = a.v[2] * b.v[0] + I(2.0) * (a.v[1] * b.v[1]) + a.v[0] * b.v[2]; }
    return r;
}
static J jinv(const J &a, int o) { J r; Cx i = inv(a.v[0]); r.v[0] = i; if (o) { Cx i2 = i * i; r.v[1] = -(a.v[1] * i2); r.v[2] = I(2.0) * (a.v[1] * a.v[1] * i2 * i) - a.v[2] * i2; } return r; }
struct U { double v[3]; };        // upper bounds of the three absolute values, all operations round up
static U mags(const J &a, int o) { U u{{mag(a.v[0]), 0, 0}}; if (o) { u.v[1] = mag(a.v[1]); u.v[2] = mag(a.v[2]); } return u; }
static U operator*(U a, U b) { return {{a.v[0] * b.v[0], a.v[1] * b.v[0] + a.v[0] * b.v[1], a.v[2] * b.v[0] + 2 * (a.v[1] * b.v[1]) + a.v[0] * b.v[2]}}; }
static U umax(U a, U b) { for (int i = 0; i < 3; i++) a.v[i] = max(a.v[i], b.v[i]); return a; }

static const int DB = 14;         // sizes 1..14 one by one, index 15 = every size >= 15
static double upow(double b, int n) { double r = 1; while (n--) r *= b; return r; }

struct Factors { J q, Pi[DB + 2], a[DB + 2], b[DB + 2]; U uP[DB + 2], uE[DB + 2], uF[DB + 2]; };
// q as a jet in the path variable, |q| <= rho < 0.8
static void factors(Factors &F, const J &q, int o) {
    F.q = q; J one = jc(Cx(I(1.0))); double rho = mag(q.v[0]), dq = mag(q.v[1]);
    if (!(rho < 0.8)) { puts("|q| too large"); exit(2); }
    J N = one;
    // H = sqrt(-q/2), principal branch, used for bounds only
    Cx s = I(-0.5) * q.v[0]; I ab = root(norm2(s));
    J H;
    { // Re s may be negative on the right path: use the half with the safe denominator
        if (s.re.lo() > 0) { I x = root(I(0.5) * (ab + s.re)); I y = s.im * inv(I(2.0) * x); H.v[0] = Cx(x, y); }
        else { I y = root(I(0.5) * (ab - s.re)); if (!(s.im.h < 0)) { // near the real axis with s < 0: bound by modulus
                    H.v[0] = box(root(ab).h); goto done; }
               I x = -(s.im * inv(I(2.0) * y)); H.v[0] = Cx(x, -y); } }  // here Im s < 0, so Im H < 0 < Re H
done:
    if (o) { Cx iq = inv(q.v[0]); Cx t = q.v[1] * iq; H.v[1] = I(0.5) * (H.v[0] * t); H.v[2] = I(-0.25) * (H.v[0] * t * t); } // q'' = 0
    for (int d = 1; d <= DB + 1; d++) {
        if (d == DB + 1) {   // N_n = (1 - q^n)/(1-q) for every n >= 15; the bounds n^i rho^(n-i) decrease from n = 15 on because 16/14 * 0.8 < 1
            int n = DB + 1; J p; p.v[0] = Cx(I(1.0)) + box(upow(rho, n));
            if (o) { p.v[1] = box(n * upow(rho, n - 1) * dq); p.v[2] = box(double(n) * (n - 1) * upow(rho, n - 2) * dq * dq); }
            N = jm(p, jinv(one - q, o), o);
        }
        F.Pi[d] = one + jm(q, N, o); F.a[d] = one - N; F.b[d] = N;
        J bH = jm(N, H, o);
        F.uP[d] = mags(F.Pi[d], o); F.uE[d] = mags(F.a[d] + bH, o); F.uF[d] = mags(F.a[d] - bH, o);
        N = one + jm(q, N, o);
    }
}
// sup over n >= 0 of the bounds of a product of n factors, each bounded by u, u.v[0] < 1
static U ext(U u) {
    double r = u.v[0]; if (!(r < 0.98)) return {{INFINITY, INFINITY, INFINITY}};
    double s1 = 0, s2 = 0, pm = 1, pmm = 1;   // pm = r^(n-1), pmm = r^(n-2)
    for (int n = 1; n <= 400; n++) {           // n r^(n-1) and n(n-1) r^(n-2) decrease for n >= 101, since 102/100 * 0.98 < 1
        if (n >= 2) pm *= r; if (n >= 3) pmm *= r;
        double t1 = n * pm, t2 = double(n) * (n - 1) * pmm;
        s1 = max(s1, t1); s2 = max(s2, t1 * u.v[2] + t2 * (u.v[1] * u.v[1]));
    }
    return {{1.0, s1 * u.v[1], s2}};
}
struct Kern {
    int o; double target; Factors F; J c1, c2; U u1, u2; double pre_lo; J pre; U eP[DB + 2], eE[DB + 2], eF[DB + 2]; long seen = 0; int deep = 0; double worst = INFINITY; int mmin, mmax; bool ok = true;
    double low(const J &g) const { return o ? g.v[2].re.lo() : g.v[0].re.lo(); }
    Kern(I y, int o, double target, int mmin, int mmax) : o(o), target(target), mmin(mmin), mmax(mmax) {
        J q; q.v[0] = Cx(I(-0.5), y); q.v[1] = Cx(I(0.0), I(1.0)); factors(F, q, o);
        J one = jc(Cx(I(1.0))), u = one + q, w = one - q, iu = jinv(u, o), iu2 = jm(iu, iu, o);
        pre = jm(one + I(2.0) * q, iu2, o); c1 = jm(w, iu, o); c2 = jm(jm(w, iu2, o), q, o);
        // value of Re (1+2q)/(1+q)^2 is 2y^2/(1/4+y^2)^2
        if (!o) pre.v[0].re = I(2.0) * sqr(y) * sqr(inv(I(0.25) + sqr(y)));
        pre_lo = low(pre); u1 = mags(c1, o);
        // c2*eta = c2/(2H)*(E+ - E-) and q/(2H) = -H
        Cx s = I(-0.5) * q.v[0]; I x = root(I(0.5) * (root(norm2(s)) + s.re)); J H; H.v[0] = Cx(x, s.im * inv(I(2.0) * x));
        if (o) { Cx t = q.v[1] * inv(q.v[0]); H.v[1] = I(0.5) * (H.v[0] * t); H.v[2] = I(-0.25) * (H.v[0] * t * t); }
        u2 = mags(jm(jm(w, iu2, o), H, o), o);
        U a{{0, 0, 0}}, b = a, c = a; for (int d = 1; d <= DB + 1; d++) { a = umax(a, F.uP[d]); b = umax(b, F.uE[d]); c = umax(c, F.uF[d]); eP[d] = ext(a); eE[d] = ext(b); eF[d] = ext(c); }
    }
    void rec(int last, int m, const J &Pi, const J &de, const J &et, U bP, U bE, U bF) {
        if (!ok) return;
        if (m >= mmin) {
            J g = pre - jm(c1, Pi, o) - jm(c2, et, o); double v = low(g); seen++; deep = max(deep, m); worst = min(worst, v);
            if (!(v >= target)) { ok = false; return; }
            if (mmax == 0) { U t1 = u1 * (bP * eP[last]), t2 = u2 * (bE * eE[last]), t3 = u2 * (bF * eF[last]); int i = o ? 2 : 0; double tot = t1.v[i] + t2.v[i] + t3.v[i]; double nl = tot + (-pre_lo); if (-nl >= target) return; }
        }
        if (mmax && m == mmax) return;
        if (m > 40 || seen > 20000000) { ok = false; return; }
        for (int d = last; d >= 1; d--) {
            J bh = jm(F.b[d], I(-0.5) * F.q, o);
            rec(d, m + 1, jm(Pi, F.Pi[d], o), jm(de, F.a[d], o) + jm(et, bh, o), jm(et, F.a[d], o) + jm(de, F.b[d], o), bP * F.uP[d], bE * F.uE[d], bF * F.uF[d]);
            if (mmax && m == 0) break;      // family m = 3, 4: the largest part is >= 15
        }
    }
    void go() { J one = jc(Cx(I(1.0))), z = jc(Cx()); U e{{1, 0, 0}}; rec(DB + 1, 0, one, one, z, e, e, e); }
};
static bool ones_cell(I y, int o, double target, double &worst) {   // F_A for all A >= 3
    J q; q.v[0] = Cx(I(-0.5), y); q.v[1] = Cx(I(0.0), I(1.0)); J one = jc(Cx(I(1.0))), u = one + q, w = one - q, h = I(-0.5) * q;
    J iu = jinv(u, o), fr = jm(jm(jinv(w, o), iu, o), jm(iu, iu, o), o), lin = one + I(2.0) * q;
    auto low = [&](const J &g) { return o ? g.v[2].re.lo() : g.v[0].re.lo(); };
    J qa = jm(jm(q, q, o), jm(q, q, o), o), ua = jm(jm(u, u, o), jm(u, u, o), o), eta = one; bool ok = true;   // q^(A+1), u^(A+1) at A = 3
    for (int A = 3; A <= 60; A++) {
        J in = ua; if (A % 2) { eta = jm(eta, h, o); in = in + jm(q, eta, o); }
        J t = lin - I(2.0) * qa - jm(qa, q, o) - jm(w, in, o); double v = low(jm(fr, t, o)); worst = min(worst, v); ok &= v >= target; qa = jm(qa, q, o); ua = jm(ua, u, o);
    }
    double rho = max(mag(q.v[0]), mag(u.v[0]));   // < 0.75, all bounds decrease in the exponent from here on
    auto sm = [&](double b, double db, int n) { J r; r.v[0] = box(upow(b, n)); if (o) { r.v[1] = box(n * upow(b, n - 1) * db); r.v[2] = box(double(n) * (n - 1) * upow(b, n - 2) * db * db); } return r; };
    J t = lin - I(2.0) * sm(rho, 1, 62) - sm(rho, 1, 63) - jm(w, sm(rho, 1, 62) + jm(q, sm(rho * 0.5, 0.5, 30), o), o);
    double v = low(jm(fr, t, o)); worst = min(worst, v); ok &= v >= target; return ok && rho < 0.75;
}
static int kernel(double C) {
    bool all = true; const double S = 8192;   // 0.1 lies in [819,820]/8192, 0.54 in [4423,4424]/8192
    for (int fam = 0; fam < 3; fam++) for (int o = 2; o >= 0; o -= 2) {
        int a = o ? 0 : 819, b = o ? 820 : 4424, step = fam == 1 ? 2 : 4; long n = (b - a + step - 1) / step; mutex mu; long cells = 0, seen = 0; int deep = 0; double worst = INFINITY; bool ok = true;
        parallel(n, [&](long j) {
            function<bool(double, double, int)> f = [&](double y0, double y1, int depth) {
                double target = o ? 2 * C : C * (y1 * y1), w = INFINITY; bool good; long sn = 0; int dp = 0;
                if (fam < 2) { Kern K(I(y0, y1), o, target, fam ? 3 : 5, fam ? 4 : 0); K.go(); good = K.ok; w = K.worst; sn = K.seen; dp = K.deep; } else good = ones_cell(I(y0, y1), o, target, w);
                if (good) { lock_guard<mutex> g(mu); cells++; seen += sn; deep = max(deep, dp); worst = min(worst, w / (o ? 2 : y1 * y1)); return true; }
                if (depth == 0) return false; double mid = 0.5 * (y0 + y1); return f(y0, mid, depth - 1) && f(mid, y1, depth - 1);
            };
            if (!f((a + j * step) / S, min(a + (j + 1) * step, (long)b + step) / S, 8)) { lock_guard<mutex> g(mu); if (ok) printf("   failed near y=%.5f\n", (a + j * step) / S); ok = false; }
        });
        printf("%-22s y in [%.5f,%.5f] order %d: %s cells %ld, families x cells %ld, most parts %d, smallest constant %.4f (needed %.3f)\n", fam == 0 ? "m>=5" : fam == 1 ? "m=3,4 largest>=15" : "F_A, A>=3", a / S, (a + n * step) / S, o, ok ? "OK" : "FAILED", cells, seen, deep, worst, C);
        fflush(stdout); all &= ok;
    }
    puts(all ? "KERNEL OK" : "KERNEL FAILED"); return !all;
}

static int tail() {
    const int k = 20, NS = 4096; auto X = make_X(1, 1); (void)X;
    // m(20), a(20) exactly: least m with 3^m 2^(3k+1) < 4^m P, least A with 6*2^(3k+1) < 2^A P
    i128 c = 1; for (int i = 1; i <= k; i++) c = c * (2 * k + 2 - i) / i; i128 P = (c << (k + 1)) / (k + 2);
    int mk = 1; { i128 l = (i128)3 << (3 * k + 1), r = 4 * P; while (!(l < r)) { l *= 3; r *= 4; mk++; } }
    int ak = 1; while (!(((i128)6 << (3 * k + 1)) < (P << ak))) ak++;
    I Y0 = frac(54, 100);
    // main part in units 4^(k+1): lower sums up to 4423/8192 < 0.54, upper sums up to 4424/8192
    auto part = [&](int e, bool lower) { I s(0.0); int n = lower ? 4423 : 4424; for (int j = 0; j < n; j++) { I a(j / 8192.0), b((j + 1) / 8192.0); I y = lower ? a : b, t = lower ? b : a, base = inv(I(1.0) + I(4.0) * sqr(t)), p(1.0); for (int i = 0; i < e; i++) p = p * base; s = s + sqr(y) * p; } return I(0.25) * s * I(1 / 8192.0); };
    double M = part(k + 1, true).lo(); double Mup = part(k + 1, false).h; double M1 = part(k + 2, true).lo(); double grow = (I(M1) * inv(I(Mup))).lo();
    double loss = (frac(3, 5) * I(ldexp(1.0, -3 * k - 1))).h;
    Cx pts[3] = {Cx(I(-0.5), Y0), Cx(frac(1, 10), frac(55, 100)), Cx(I(0.5), I(0.0))};
    vector<double> tm(mk, 0.0), ta(ak, 0.0); double ratio_max = 0;
    for (int s = 0; s < 2; s++) { Cx dir = pts[s + 1] - pts[s]; double len = mag(dir) / NS;
        for (int j = 0; j < NS; j++) {
            I t(j / double(NS), (j + 1) / double(NS)); J q; q.v[0] = pts[s] + t * dir; Factors F; factors(F, q, 0);
            Cx u = Cx(I(1.0)) + q.v[0], w = Cx(I(1.0)) - q.v[0]; double W = (I(4.0) * I(mig(q.v[0])) * I(mig(u))).lo(), iW = inv(I(W)).h, wt = 2 * len * upow(iW, k + 1);
            double rp = 0, r1 = 0; for (int d = 1; d <= DB + 1; d++) { rp = max(rp, F.uP[d].v[0]); r1 = max(r1, max(F.uE[d].v[0], F.uF[d].v[0])); }
            double iu = inv(I(mig(u))).h, iw = inv(I(mig(w))).h, wh = mag(w), uh = mag(u), qh = mag(q.v[0]), H = sqrt(qh * 0.5);
            // |w(q)/(1+q)^2| <= |1-q|/|1+q| rp^m + |1-q||H|/|1+q|^2 * 2 r1^m, because q/(2H) = -H
            for (int m = 3; m < mk; m++) tm[m] += wt * (wh * iu * upow(rp, m) + wh * H * (iu * iu) * 2 * upow(r1, m));
            for (int A = 3; A < ak; A++) ta[A] += wt * ((1 + 2 * qh + 2 * upow(qh, A + 1) + upow(qh, A + 2) + wh * (upow(uh, A + 1) + qh * upow(qh * 0.5, (A - 1) / 2))) * iw * iu * iu * iu);
            ratio_max = max(ratio_max, max(max(1.0, uh), max(rp, r1)) * iW);
        } }
    double a = *max_element(tm.begin(), tm.end()), b = *max_element(ta.begin(), ta.end());
    printf("m(20)=%d a(20)=%d  M(20)>=%.6e loss<=%.2e tail parts<=%.4e tail ones<=%.4e\n", mk, ak, M, loss, a, b);
    printf("per step k->k+1: tail factor<=%.4f main factor>=%.4f\n", ratio_max, grow);
    bool ok = a + loss < M && b < M && ratio_max < grow && grow > 0.125; puts(ok ? "TAIL OK" : "TAIL FAILED"); return !ok;
}
static void selftest() {   // directed rounding must really be active
    volatile double one = 1, three = 3, tiny = 1e-30; I t = inv(I(three)); bool ok = t.lo() < t.h && t.h - t.lo() < 1e-15; I s = I(one) + I(tiny); ok &= s.lo() == 1 && s.h > 1; I p = I(0.1) * I(0.1); ok &= p.lo() < p.h; I r = root(I(2.0)); ok &= r.lo() * r.lo() <= 2 && r.lo() < r.h; I n = I(-0.3, 0.2) * I(-0.7, 0.5); ok &= n.lo() <= -0.15 && n.lo() > -0.1500001 && n.h >= 0.21 && n.h < 0.2100001;
    if (!ok) { puts("rounding mode not active"); exit(3); }
}
int main(int c, char **v) {
    fesetround(FE_UPWARD); selftest(); string m = c > 1 ? v[1] : "";
    if (m == "brute") return brute(c > 3 ? atoi(v[3]) : 4, c > 2 ? atoi(v[2]) : 12);
    if (m == "finite") return finite(c > 2 ? atoi(v[2]) : 19);
    if (m == "kernel") return kernel(c > 2 ? atof(v[2]) : 0.125);
    if (m == "tail") return tail();
    puts("brute N | finite K | kernel | tail"); return 1;
}
