// Numerical check of every step of BEWEIS.md on small trees (exact integers).
// g++ -O3 -march=native -std=c++17 -o /tmp/cst check_small_trees.cpp
// /tmp/cst single N        one tree: flip lemma, flow bounds, equal distribution; all shapes, n = 4..N
// /tmp/cst pairs N         all shapes T against all labelled trees S, n = 5..N
// /tmp/cst range n k M s   M random and M neighbour (NNI) pairs with n leaves, seed s
#include <bits/stdc++.h>
using namespace std;
typedef vector<array<int, 2>> Tree;                  // edges; leaves 0..n-1, inner nodes 100,101,...
typedef vector<uint8_t> Vec;
#define REQUIRE(c) do { if (!(c)) { printf("FAILED line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

Tree insert_leaf(const Tree& t, size_t e, int leaf) {
    Tree q = t; int w = 100 + leaf - 2; auto old = q[e];
    q[e] = {old[0], w}; q.push_back({w, old[1]}); q.push_back({leaf, w}); return q;
}
Tree star() { return {{0, 100}, {1, 100}, {2, 100}}; }
map<int, vector<int>> adj(const Tree& t) {
    map<int, vector<int>> a; for (auto& e : t) { a[e[0]].push_back(e[1]); a[e[1]].push_back(e[0]); } return a;
}
string code(map<int, vector<int>>& a, int x, int p) {
    if (x < 100) return "o";
    vector<string> c; for (int y : a[x]) if (y != p) c.push_back(code(a, y, x));
    sort(c.begin(), c.end()); string s = "("; for (auto& q : c) s += q; return s + ")";
}
string shape(const Tree& t) {
    auto a = adj(t); string b; for (auto& p : a) if (p.first >= 100) { string s = code(a, p.first, -1); if (b.empty() || s < b) b = s; }
    return b;
}
vector<Tree> shapes(int n) {
    vector<Tree> cur = {star()};
    for (int l = 3; l < n; l++) {
        map<string, Tree> nx; for (auto& t : cur) for (size_t e = 0; e < t.size(); e++) { Tree q = insert_leaf(t, e, l); nx.emplace(shape(q), q); }
        cur.clear(); for (auto& p : nx) cur.push_back(p.second);
    }
    return cur;
}
set<uint64_t> splits(const Tree& t, int n) {
    auto a = adj(t); set<uint64_t> r;
    function<uint64_t(int, int)> f = [&](int x, int p) { uint64_t m = x < 100 ? 1ull << x : 0; for (int y : a[x]) if (y != p) m |= f(y, x); r.insert(m); return m; };
    f(a[0][0], 0); return r;
}
Vec score(const Tree& t, int n) {                    // Fitch, rooted at leaf 0
    auto a = adj(t); vector<array<int, 3>> ord;
    function<void(int, int)> rec = [&](int x, int p) {
        if (x < 100) return; int c[2], k = 0; for (int y : a[x]) if (y != p) { rec(y, x); c[k++] = y; } ord.push_back({x, c[0], c[1]});
    };
    int r = a[0][0]; rec(r, 0); Vec v(1ull << n); int st[256];
    for (uint64_t x = 0; x < v.size(); x++) {
        for (int i = 0; i < n; i++) st[i] = 1 + ((x >> i) & 1);
        int s = 0; for (auto& o : ord) { int m = st[o[1]] & st[o[2]]; if (!m) { m = 3; s++; } st[o[0]] = m; }
        v[x] = s + !(st[r] & st[0]);
    }
    return v;
}
void single(int N) {
    for (int n = 4; n <= N; n++) {
        auto S = shapes(n); vector<long long> dist; long long edges = 0; int tight = -99;
        for (auto& t : S) {
            Vec v = score(t, n), u(v.size()), d(v.size()); vector<long long> h(n / 2 + 2);
            for (uint64_t x = 0; x < v.size(); x++) {
                h[v[x]]++;
                for (int i = 0; i < n; i++) { int q = v[x ^ (1ull << i)] - (int)v[x]; REQUIRE(abs(q) <= 1); u[x] += q > 0; d[x] += q < 0; }
            }
            if (dist.empty()) dist = h; REQUIRE(dist == h);
            for (uint64_t x = 1; x + 1 < v.size(); x++) {
                int w = v[x]; REQUIRE(n - u[x] <= 4 * w && d[x] <= 2 * w && u[x] - d[x] >= n - 4 * w);
                double in = 0;
                for (int i = 0; i < n; i++) {
                    uint64_t y = x ^ (1ull << i);
                    if (v[y] == w + 1) { int q = (n - u[x]) + d[y] - 4 * w - 2; REQUIRE(q <= 0); tight = max(tight, q); edges++; }   // flip lemma
                    if (v[y] + 1 == w && n >= 4 * (w - 1) + 2 && w > 1) in += 1.0 / u[y];
                }
                if (w > 1 && n >= 4 * (w - 1) + 2) REQUIRE(in <= (2.0 * w) / (n - 2 * (w - 1)) + 1e-9);                     // flow bound
            }
        }
        printf("n=%d shapes=%zu flips checked=%lld, flip lemma max excess=%d\n", n, S.size(), edges, tight); fflush(stdout);
    }
}
struct Stat { map<int, long long> minG; map<int, bool> Uok, Lok; long long pairs = 0; };
void pair_check(const Vec& t, const Vec& s, int n, Stat& st, bool range) {
    int H = n / 2 + 2; vector<vector<long long>> a(H + 1, vector<long long>(H + 1));
    for (size_t x = 0; x < t.size(); x++) a[t[x]][s[x]]++;
    for (int m = 1; m <= n / 2; m++) { long long p = 0, q = 0; for (int j = 0; j <= H; j++) { p += a[m][j]; q += a[j][m]; } REQUIRE(p == q); }
    for (int v = 1; n >= 4 * v + 2; v++) for (int m = 1; m <= n / 2; m++) {        // consequences of the flow lemma, in both trees
        long long l[4] = {0, 0, 0, 0}, r[4] = {0, 0, 0, 0};
        for (int j = 1; j <= H; j++) {
            if (j <= m) { l[0] += a[v][j]; l[1] += a[j][v]; } else { l[2] += a[v][j]; l[3] += a[j][v]; }
            if (j <= m + 1) { r[0] += a[v + 1][j]; r[1] += a[j][v + 1]; } if (j > m - 1) { r[2] += a[v + 1][j]; r[3] += a[j][v + 1]; }
        }
        for (int q = 0; q < 4; q++) REQUIRE(l[q] * (n - 2 * v) <= r[q] * (2 * v + 2));
    }
    st.pairs++;
    for (int k = 1; k <= n / 2; k++) {
        long long P = 0, M = 0, c = 0, c2 = 0;
        for (int j = 0; j <= H; j++) { if (j > k) P += (j - k) * a[k][j]; else M += (k - j) * a[k][j]; }
        for (int i = 0; i <= H; i++) for (int j = 0; j <= H; j++) { if (i < k && j >= k) c += a[i][j]; if (i >= k && j < k) c2 += a[i][j]; }
        REQUIRE(c == c2);
        bool U = k == 1 ? P > 0 : P > c, L = M <= c;
        if (n >= 5 * k + 3) { REQUIRE(U && L && P - M > 0); if (range && k > 1) printf("  k=%d  P=%lld > c=%lld >= N=%lld  gap=%lld\n", k, P, c, M, P - M); }
        if (!st.minG.count(k) || st.minG[k] > P - M) st.minG[k] = P - M;
        if (!U) st.Uok[k] = false; if (!L) st.Lok[k] = false;
    }
}
int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "";
    if (mode == "single") single(atoi(argv[2]));
    else if (mode == "pairs") {
        for (int n = 5; n <= atoi(argv[2]); n++) {
            Stat st; auto S = shapes(n); vector<Vec> vt; for (auto& t : S) vt.push_back(score(t, n));
            function<void(const Tree&, int)> rec = [&](const Tree& q, int l) {
                if (l < n) { for (size_t e = 0; e < q.size(); e++) rec(insert_leaf(q, e, l), l + 1); return; }
                Vec s = score(q, n); auto sp = splits(q, n);
                for (size_t i = 0; i < S.size(); i++) if (splits(S[i], n) != sp) pair_check(vt[i], s, n, st, false);
            };
            rec(star(), 3);
            printf("n=%d pairs=%lld\n", n, st.pairs);
            for (auto& p : st.minG) printf("  k=%d min gap=%lld  P>c: %s  c>=N: %s%s\n", p.first, p.second, st.Uok.count(p.first) ? "not always" : "always",
                st.Lok.count(p.first) ? "not always" : "always", n >= 5 * p.first + 3 ? "  (range of the theorem)" : "");
            fflush(stdout);
        }
    } else if (mode == "range") {
        int n = atoi(argv[2]), M = atoi(argv[4]); mt19937 g(atoi(argv[5])); Stat st; (void)argv[3];
        auto rnd = [&]() { Tree t = star(); for (int l = 3; l < n; l++) t = insert_leaf(t, g() % t.size(), l); return t; };
        for (int i = 0; i < 2 * M; i++) {
            Tree t = rnd(), s;
            if (i % 2) s = rnd(); else {             // NNI across a random inner edge
                vector<int> in; for (size_t e = 0; e < t.size(); e++) if (t[e][0] >= 100 && t[e][1] >= 100) in.push_back(e);
                auto e = t[in[g() % in.size()]]; s = t; int A = -1, B = -1;
                for (size_t q = 0; q < s.size(); q++) { if (s[q] == e) continue; if (A < 0 && (s[q][0] == e[0] || s[q][1] == e[0])) A = q; if (B < 0 && (s[q][0] == e[1] || s[q][1] == e[1])) B = q; }
                for (int& y : s[A]) if (y == e[0]) y = -1; for (int& y : s[B]) if (y == e[1]) y = e[0]; for (int& y : s[A]) if (y == -1) y = e[1];
            }
            if (splits(t, n) == splits(s, n)) continue;
            printf("%s\n", i % 2 ? "random" : "nni"); pair_check(score(t, n), score(s, n), n, st, true);
        }
        printf("n=%d pairs=%lld ok\n", n, st.pairs);
    } else puts("usage: see header");
}
