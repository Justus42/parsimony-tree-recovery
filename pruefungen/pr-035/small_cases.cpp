// Direct check from the definitions (reviewer's program): all characters f: X -> {a,b}, Fitch on full unrooted binary trees.
//
//   small_cases n k            every tree S against one tree T of every shape; result by least number of common blocks
//   small_cases n k N seed     N random pairs with at most seven blocks, random sizes, random block shapes
// Mode 1: bit-parallel Fitch, 64 characters per word.  Mode 2: two-colour cost table (Sankoff), a second method.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef long long ll;
int n, k;
struct Tree { int ch[40][2], root, cnt; };  // leaves 0..n-1, inner n..; leaf 0 is joined to the root of the rest at the end
// edge insertion on parent arrays: rooted tree on leaves 1..n-1, leaf 0 above the root
struct R { int c[40][2], p[40], top, next; };
R start() { R r; memset(&r, -1, sizeof r); r.top = 1; r.next = n; r.p[1] = -1; return r; }
void insert(R& r, int leaf, int at) {  // on the edge above node `at`
    int v = r.next++, p = r.p[at];
    r.c[v][0] = at; r.c[v][1] = leaf; r.p[v] = p; r.p[at] = v; r.p[leaf] = v;
    if (p < 0) r.top = v; else r.c[p][r.c[p][1] == at] = v;
}
int words;
vector<u64> lf;  // leaf bits
struct Cost { vector<u64> b[4]; };
void fitch(const R& r, vector<unsigned char>& out) {
    // bit planes of the number of changes
    out.assign(size_t(1) << n, 0);
    static thread_local vector<array<u64, 2>> st(40);
    vector<int> ord;
    function<void(int)> f = [&](int v) { if (v >= n) { f(r.c[v][0]); f(r.c[v][1]); ord.push_back(v); } };
    f(r.top);
    for (int w = 0; w < words; w++) {
        u64 pl[4] = {0, 0, 0, 0};
        auto leaf = [&](int i) { u64 x = lf[size_t(i) * words + w]; return array<u64, 2>{~x, x}; };
        for (int i = 0; i < n; i++) st[i] = leaf(i);
        auto join = [&](array<u64, 2> a, array<u64, 2> b) {
            u64 x = a[0] & b[0], y = a[1] & b[1], e = ~(x | y);
            u64 c = e;
            for (int i = 0; i < 4; i++) { u64 t = pl[i] & c; pl[i] ^= c; c = t; }
            return array<u64, 2>{x | e, y | e};  // empty intersection of nonempty subsets of {a,b}: union is {a,b}
        };
        for (int v : ord) st[v] = join(st[r.c[v][0]], st[r.c[v][1]]);
        join(st[r.top], st[0]);
        for (int b = 0; b < 64 && (size_t(w) * 64 + b) < out.size(); b++)
            out[size_t(w) * 64 + b] = (pl[0] >> b & 1) | (pl[1] >> b & 1) << 1 | (pl[2] >> b & 1) << 2 | (pl[3] >> b & 1) << 3;
    }
}
void prepare() {
    words = max(1, (1 << n) / 64);
    lf.assign(size_t(n) * words, 0);
    for (int i = 0; i < n; i++) for (size_t x = 0; x < size_t(1) << n; x++) if (x >> i & 1) lf[i * size_t(words) + x / 64] |= 1ull << (x % 64);
}
// clusters not containing leaf 0 (all edges)
int clusters(const R& r, int v, vector<int>& c) { int s = v < n ? 1 << v : clusters(r, r.c[v][0], c) | clusters(r, r.c[v][1], c); c.push_back(s); return s; }

// Least number of common blocks: a block is a side A of an edge in both trees such that all rooted clusters inside A agree.
int blocks(const R& a, const R& b) {
    int full = (1 << n) - 1;
    auto sides = [&](const R& r) { vector<int> c; clusters(r, r.top, c); set<int> s; for (int x : c) { s.insert(x); s.insert(full ^ x); } return s; };
    set<int> A = sides(a), B = sides(b);
    vector<int> good;
    for (int s : A) if (B.count(s)) {
        bool ok = true;
        for (int x : A) if ((x & ~s) == 0 && !B.count(x)) { ok = false; break; }
        if (ok) good.push_back(s);
    }
    // maximal good sides are disjoint unless T = S; greedy from large to small
    sort(good.begin(), good.end(), [](int x, int y) { return __builtin_popcount(x) > __builtin_popcount(y); });
    int used = 0, m = 0;
    for (int s : good) if (!(s & used)) { used |= s; m++; }
    if (used != full) abort();
    return m;
}
string shape(const R& r) {  // canonical form of the unlabelled unrooted tree: minimum over all rootings at a leaf
    vector<vector<int>> nb(40);
    for (int v = n; v < r.next; v++) for (int c : r.c[v]) { nb[v].push_back(c); nb[c].push_back(v); }
    nb[0].push_back(r.top); nb[r.top].push_back(0);
    function<string(int, int)> f = [&](int v, int p) -> string {
        if (v < n && p >= 0) return "o";
        vector<string> s;
        for (int w : nb[v]) if (w != p) s.push_back(f(w, v));
        sort(s.begin(), s.end());
        string o = "(";
        for (auto& x : s) o += x;
        return o + ")";
    };
    string best;
    for (int l = 0; l < n; l++) { string s = f(l, -1); if (best.empty() || s < best) best = s; }
    return best;
}
void all(R r, int leaf, const function<void(const R&)>& f) {
    if (leaf == n) { f(r); return; }
    vector<int> at;
    for (int v = 1; v < leaf; v++) at.push_back(v);
    for (int v = n; v < r.next; v++) at.push_back(v);
    for (int v : at) { R s = r; insert(s, leaf, v); all(s, leaf + 1, f); }
}
int main(int argc, char** argv) {
    n = atoi(argv[1]); k = atoi(argv[2]);
    prepare();
    if (argc == 3) {
        map<string, R> shapes;
        vector<R> S;
        all(start(), 2, [&](const R& r) { S.push_back(r); });
        // trees whose shape is new, looked for in the full list until the known number of shapes is reached
        map<int, int> known = {{4, 1}, {5, 1}, {6, 2}, {7, 2}, {8, 4}, {9, 6}, {10, 11}};
        for (size_t i = 0; i < S.size() && int(shapes.size()) < known.at(n); i++) shapes.emplace(shape(S[i]), S[i]);
        if (int(shapes.size()) != known.at(n)) abort();
        map<int, array<ll, 4>> res;  // blocks -> pairs, not positive, minimum, zero
        for (auto& [name, T] : shapes) {
            vector<unsigned char> t;
            fitch(T, t);
            vector<int> A;
            for (size_t x = 0; x < t.size(); x++) if (t[x] == k) A.push_back(x);
#pragma omp parallel for schedule(dynamic, 256)
            for (size_t i = 0; i < S.size(); i++) {
                vector<unsigned char> s;
                fitch(S[i], s);
                ll d = -ll(k) * A.size();
                for (int x : A) d += s[x];
                int m = blocks(T, S[i]);
#pragma omp critical
                {
                    auto it = res.emplace(m, array<ll, 4>{0, 0, LLONG_MAX, 0}).first;
                    it->second[0]++; it->second[1] += d < 0; it->second[3] += d == 0; it->second[2] = min(it->second[2], d);
                }
            }
        }
        printf("n=%d k=%d (3k+%d): %zu shapes of T, %zu trees S\n", n, k, n - 3 * k, shapes.size(), S.size());
        for (auto& [m, a] : res) printf("  %d blocks: %lld pairs, minimum %lld, %lld negative, %lld zero\n", m, a[0], a[2], a[1], a[3]);
        return 0;
    }
    int N = atoi(argv[3]);
    mt19937 rng(atoi(argv[4]));
    ll neg = 0, least = LLONG_MAX, zero = 0;
    map<int, ll> hist;
    int nn = n;
    for (int it = 0; it < N;) {
        // random trees on m <= 7 blocks, then every block leaf is expanded by the same random rooted tree in T and S
        int m = 4 + rng() % 4;
        n = m;
        R a = start(), b = start();
        auto grow = [&](R& r) { for (int l = 2; l < m; l++) { vector<int> at; for (int v = 1; v < l; v++) at.push_back(v); for (int v = n; v < r.next; v++) at.push_back(v); insert(r, l, at[rng() % at.size()]); } };
        grow(a); grow(b);
        vector<int> sz(m, 1);
        for (int i = 0; i < nn - m; i++) sz[rng() % m]++;
        // rename inner nodes to nn.., expand
        vector<vector<int>> leaves(m);
        int c = 0;
        for (int i = 0; i < m; i++) for (int j = 0; j < sz[i]; j++) leaves[i].push_back(c++);
        vector<vector<array<int, 2>>> how(m);  // successive joins: indices into a pool, same for both trees
        for (int i = 0; i < m; i++) { int p = sz[i]; while (p > 1) { int x = rng() % p, y = rng() % (p - 1); if (y >= x) y++; how[i].push_back({x, y}); p--; } }
        auto expand = [&](const R& r) {
            R o; memset(&o, -1, sizeof o); o.next = nn;
            vector<int> top(m);
            for (int i = 0; i < m; i++) {
                vector<int> pool = leaves[i];
                for (auto [x, y] : how[i]) { int v = o.next++; o.c[v][0] = pool[x]; o.c[v][1] = pool[y]; int lo = min(x, y), hi = max(x, y); pool[lo] = v; pool.erase(pool.begin() + hi); }
                top[i] = pool[0];
            }
            vector<int> id(40, -1);
            function<int(int)> f = [&](int v) -> int { if (v < m) return top[v]; int x = f(r.c[v][0]), y = f(r.c[v][1]), w = o.next++; o.c[w][0] = x; o.c[w][1] = y; return w; };
            o.top = f(r.top);
            // block 0 sits above the root: make the full rooted tree with root edge between top and block 0
            return make_pair(o, top[0]);
        };
        auto [A, ta] = expand(a);
        auto [B, tb] = expand(b);
        n = nn;
        // cost by a plain two-colour table for a rooted tree whose root joins `top` and block 0
        auto cost = [&](const R& r, int t0, int x) {
            function<array<int, 2>(int)> f = [&](int v) -> array<int, 2> { if (v < nn) return x >> v & 1 ? array<int, 2>{99, 0} : array<int, 2>{0, 99}; auto p = f(r.c[v][0]), q = f(r.c[v][1]); return {min(p[0], p[1] + 1) + min(q[0], q[1] + 1), min(p[1], p[0] + 1) + min(q[1], q[0] + 1)}; };
            auto p = f(r.top), q = f(t0);
            return min(min(p[0], p[1] + 1) + min(q[0], q[1] + 1), min(p[1], p[0] + 1) + min(q[1], q[0] + 1));
        };
        ll d = 0;
        bool same = true;
#pragma omp parallel for reduction(+ : d) reduction(&& : same)
        for (int x = 0; x < 1 << (nn - 1); x++) {  // colour swap: leaf nn-1 fixed, factor 2
            int t = cost(A, ta, x), s = cost(B, tb, x);
            if (s != t) same = false;
            if (t == k) d += 2 * (s - t);
        }
        it++;
        if (same) { hist[0]++; continue; }
        hist[m]++;
        neg += d < 0; zero += d == 0; least = min(least, d);
    }
    printf("n=%d k=%d (3k+%d): %d random pairs, minimum %lld, %lld negative, %lld zero; block numbers drawn:", n, k, n - 3 * k, N, least, neg, zero);
    for (auto& [m, c] : hist) printf(" %s%lld", m ? (to_string(m) + ":").c_str() : "S=T:", c);
    puts("");
}
