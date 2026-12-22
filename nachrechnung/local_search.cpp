// Sampling for larger n: steepest-descent leaf-and-subtree regrafting (SPR),
// looking for T' != T with  sum_{f in A_k(T)} l(f,T') <= sum l(f,T).
// T itself is forbidden as a target, so the search does not get stuck in it but
// reports the best tree different from T. This is evidence, not a proof.
//
// All sums run over A_k(T) up to complement (half of the full sum).
// Starts: half uniformly random insertion trees, half T after 2-6 random SPRs.
//
// stdin: lines "<k> <nested tree>".  usage: local_search seconds_per_tree seed
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef vector<u64> V;
struct Set { V a, b; };

static int n, W;
static vector<V> X;
static long long scored;

// Unrooted tree as adjacency lists; leaves 0..n-1, inner nodes n..2n-3.
struct Tree { vector<vector<int>> g; };

static void link(Tree& t, int a, int b) { t.g[a].push_back(b); t.g[b].push_back(a); }
static void cut(Tree& t, int a, int b) {
    t.g[a].erase(find(t.g[a].begin(), t.g[a].end(), b));
    t.g[b].erase(find(t.g[b].begin(), t.g[b].end(), a));
}

static vector<unsigned> splits(const Tree& t) {
    vector<unsigned> out;
    struct R { static unsigned go(const Tree& t, int v, int p, vector<unsigned>& out) {
        if (v < n && p >= 0) return 1u << v;
        unsigned m = 0;
        for (int w : t.g[v]) if (w != p) m |= go(t, w, v, out);
        if (p >= 0 && __builtin_popcount(m) < n - 1) out.push_back(m);
        return m;
    } };
    R::go(t, 0, -1, out);
    sort(out.begin(), out.end());
    return out;
}
static string text(const Tree& t, int v, int p) {
    if (v < n && p >= 0) return to_string(v);
    vector<string> s;
    for (int w : t.g[v]) if (w != p) s.push_back(text(t, w, v));
    return p < 0 ? "(" + to_string(v) + "," + s[0] + ")" : "(" + s[0] + "," + s[1] + ")";
}

static long long combine(const Set& p, const Set& q, Set& r) {
    long long c = 0;
    for (int w = 0; w < W; w++) {
        u64 i = p.a[w] & q.a[w], j = p.b[w] & q.b[w], e = ~(i | j);
        r.a[w] = i | e; r.b[w] = j | e; c += __builtin_popcountll(e);
    }
    return c;
}
static long long meet(const Set& p, const Set& q) {
    long long c = 0;
    for (int w = 0; w < W; w++) c += __builtin_popcountll(~((p.a[w] & q.a[w]) | (p.b[w] & q.b[w])));
    return c;
}

// S[v] = set of the side of v when looking from p
static vector<Set> down, up;
static long long post(const Tree& t, int v, int p) {
    if (v < n) { for (int w = 0; w < W; w++) { down[v].a[w] = ~X[v][w]; down[v].b[w] = X[v][w]; } return 0; }
    int c[2], i = 0;
    for (int w : t.g[v]) if (w != p) c[i++] = w;
    long long s = post(t, c[0], v) + post(t, c[1], v);
    return s + combine(down[c[0]], down[c[1]], down[v]);
}
static long long length(const Tree& t) {
    int r = t.g[0][0];
    long long s = post(t, r, 0);
    post(t, 0, r);
    scored++;
    return s + meet(down[r], down[0]);
}

struct Move { long long len; int v, p, a, b; };   // prune v (neighbour p), regraft on edge a-b
static void pre(const Tree& t, int v, int p, const Set& moved, long long base, int pv, int pp, vector<Move>& out) {
    // up[v]: set of everything on p's side of the edge v-p
    static Set mid; mid.a.resize(W); mid.b.resize(W);
    combine(down[v], up[v], mid);
    out.push_back({base + meet(mid, moved), pv, pp, p, v}); scored++;
    if (v < n) return;
    int c[2], i = 0;
    for (int w : t.g[v]) if (w != p) c[i++] = w;
    combine(up[v], down[c[1]], up[c[0]]); combine(up[v], down[c[0]], up[c[1]]);
    pre(t, c[0], v, moved, base, pv, pp, out); pre(t, c[1], v, moved, base, pv, pp, out);
}
static Tree regraft(const Tree& t, const Move& m) {
    Tree r = t;
    int o[2], i = 0;
    for (int w : t.g[m.p]) if (w != m.v) o[i++] = w;
    cut(r, m.p, o[0]); cut(r, m.p, o[1]); link(r, o[0], o[1]);
    cut(r, m.a, m.b); link(r, m.a, m.p); link(r, m.p, m.b);
    return r;
}
static vector<Move> neighbours(const Tree& t) {
    vector<Move> out;
    for (int p = n; p < 2 * n - 2; p++) for (int v : t.g[p]) {
        int o[2], i = 0;
        for (int w : t.g[p]) if (w != v) o[i++] = w;
        // rest = t without v's side and without p, seen as edge o0-o1
        Tree r = t; cut(r, p, v); cut(r, p, o[0]); cut(r, p, o[1]); link(r, o[0], o[1]);
        int leaf = o[0] < n ? o[0] : o[1] < n ? o[1] : -1;
        if (leaf < 0) { // any leaf of the rest
            int x = o[0], q = o[1];
            while (x >= n) { int y = r.g[x][0] == q ? r.g[x][1] : r.g[x][0]; q = x; x = y; }
            leaf = x;
        }
        int top = r.g[leaf][0];
        long long s = post(t, v, p);
        Set moved = down[v];
        if (top < n) continue;                 // rest is a single edge
        s += post(r, top, leaf); post(r, leaf, top);
        s += meet(down[top], down[leaf]);
        up[top] = down[leaf];
        vector<Move> mv; pre(r, top, leaf, moved, s, v, p, mv);
        for (auto& m : mv) if (!((m.a == o[0] && m.b == o[1]) || (m.a == o[1] && m.b == o[0]))) out.push_back(m);
    }
    return out;
}

static int parse(const string& s, size_t& p, Tree& t, int& next) {
    if (s[p] == '(') {
        p++; int a = parse(s, p, t, next); p++; int b = parse(s, p, t, next); p++;
        int v = next++; link(t, v, a); link(t, v, b); return v;
    }
    int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
    return v;
}
static int fitch(const Tree& t, int v, int p, unsigned f, int& c) {
    if (v < n && p >= 0) return 1 << (f >> v & 1);
    int s = p < 0 ? 1 << (f >> v & 1) : 3; bool first = p >= 0;
    for (int w : t.g[v]) if (w != p) {
        int q = fitch(t, w, v, f, c);
        if (first) { s = q; first = false; } else if (s & q) s &= q; else { s = 3; c++; }
    }
    return s;
}

int main(int argc, char** argv) {
    double seconds = atof(argv[1]); mt19937_64 rng(atoll(argv[2]));
    auto rnd = [&](int m) { return (int)(rng() % m); };
    int k; string s;
    while (cin >> k >> s) {
        n = count(s.begin(), s.end(), ',') + 1;
        Tree T; T.g.resize(2 * n); size_t p = 0; int next = n;
        // the outer pair is an edge, not a node
        p = 1; int a = parse(s, p, T, next); p++; int b = parse(s, p, T, next); link(T, a, b);
        T.g.resize(2 * n - 2);
        vector<unsigned> A;
        for (unsigned f = 0; f < 1u << n; f += 2) { int c = 0; fitch(T, 0, -1, f, c); if (c == k) A.push_back(f); }
        W = (A.size() + 63) / 64; X.assign(n, V(W));
        // padding characters are constant and cost nothing
        for (int i = 0; i < n; i++) for (size_t j = 0; j < A.size(); j++) if (A[j] >> i & 1) X[i][j / 64] |= 1ull << (j % 64);
        Set z{V(W), V(W)}; down.assign(2 * n, z); up = down;
        long long target = (long long)k * A.size();
        if (length(T) != target) { fprintf(stderr, "inconsistent sum for T\n"); return 3; }
        auto own = splits(T);
        long long best = 1LL << 60, starts = 0, descents = 0; Tree bestTree; scored = 0;
        auto end = chrono::steady_clock::now() + chrono::milliseconds((long long)(seconds * 1000));
        while (chrono::steady_clock::now() < end) {
            Tree t;
            if (starts++ % 2) {
                t = T;
                for (int r = 2 + rnd(5); r > 0; r--) { auto m = neighbours(t); t = regraft(t, m[rnd(m.size())]); }
            } else {
                t.g.assign(2 * n - 2, {}); vector<int> perm(n);
                for (int i = 0; i < n; i++) perm[i] = i;
                shuffle(perm.begin(), perm.end(), rng);
                link(t, perm[0], perm[1]); vector<pair<int, int>> E{{perm[0], perm[1]}};
                for (int i = 2; i < n; i++) {
                    int e = rnd(E.size()), v = n + i - 2; auto [x, y] = E[e];
                    cut(t, x, y); link(t, x, v); link(t, v, y); link(t, v, perm[i]);
                    E[e] = {x, v}; E.push_back({v, y}); E.push_back({v, perm[i]});
                }
            }
            long long len = length(t);
            if (splits(t) == own) continue;
            bool finished = false;
            while (chrono::steady_clock::now() < end) {
                auto m = neighbours(t);
                shuffle(m.begin(), m.end(), rng);
                stable_sort(m.begin(), m.end(), [](const Move& x, const Move& y) { return x.len < y.len; });
                bool moved = false;
                for (auto& q : m) {
                    if (q.len >= len) break;
                    Tree u = regraft(t, q);
                    if (splits(u) == own) continue;
                    t = u; len = q.len; moved = true; break;
                }
                if (!moved) { finished = true; break; }
            }
            descents += finished;
            if (length(t) != len) { fprintf(stderr, "inconsistent incremental length\n"); return 3; }
            if (len < best) { best = len; bestTree = t; }
        }
        printf("n=%d k=%d |A_k|=%zu min_excess=%lld descents=%lld scored=%lld T=%s T'=%s\n", n, k, 2 * A.size(),
               2 * (best - target), descents, scored, s.c_str(), text(bestTree, 0, -1).c_str());
        fflush(stdout);
    }
}
