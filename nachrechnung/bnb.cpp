// Exhaustive branch and bound: for a tree T and a number k, find EVERY binary
// tree T' on the same leaves with  sum_{f in A_k(T)} l(f,T') <= sum l(f,T).
//
// T' is built by inserting leaves into edges. Restricting a tree to fewer
// leaves never increases l(f,.), so a partial tree is discarded only if
//   current sum + (characters constant so far but not constant overall) > bound.
// The next leaf is the one with the fewest admissible edges. The choice depends
// on the partial tree only, so each T' is reached along exactly one path.
//
// Characters are stored up to complement (leaf 0 has state 0), which halves
// both sums.
//
// stdin: lines "<k> <nested tree>", e.g. "2 ((0,1),(2,(3,4)))".
// usage: bnb [seconds per tree]
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
static const int MAXN = 20;

struct Nest { int leaf = -1, l = -1, r = -1; };
static vector<Nest> nest;
static int parse(const string& s, size_t& p) {
    if (s[p] == '(') {
        p++; int a = parse(s, p);
        if (s[p++] != ',') { fprintf(stderr, "bad tree\n"); exit(2); }
        int b = parse(s, p);
        if (s[p++] != ')') { fprintf(stderr, "bad tree\n"); exit(2); }
        nest.push_back({-1, a, b});
    } else {
        int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
        nest.push_back({v, -1, -1});
    }
    return (int)nest.size() - 1;
}
static int fitch(int v, unsigned f, int& changes) {
    if (nest[v].leaf >= 0) return 1 << ((f >> nest[v].leaf) & 1);
    int a = fitch(nest[v].l, f, changes), b = fitch(nest[v].r, f, changes);
    if (a & b) return a & b;
    changes++; return 3;
}
static unsigned nest_splits(int v, unsigned all, set<unsigned>& out) {
    unsigned m = nest[v].leaf >= 0 ? 1u << nest[v].leaf
                                   : nest_splits(nest[v].l, all, out) | nest_splits(nest[v].r, all, out);
    unsigned c = (m & 1) ? all & ~m : m;
    if (__builtin_popcount(c) > 1 && c != (all & ~1u)) out.insert(c);
    return m;
}

static int n, W;
static vector<u64> X[MAXN];                 // X[i]: states of leaf i
typedef vector<u64> V;
struct Set { V a, b; };                     // contains 0 / contains 1

// Partial tree rooted at leaf `root`; node v > root stands for the edge above it.
struct Level { vector<Set> down, up, mid; V zero, one; };
static Level lev[MAXN + 1];
static int par[2 * MAXN], ch[2 * MAXN][2], leafOf[2 * MAXN], nodes, top;
static long long target, visited, evaluated;
static long long nBetter, nEqual, bestOther, nOwn;
static bool timeout_; static chrono::steady_clock::time_point deadline;
static set<unsigned> own; static vector<string> examples;

static inline void combine(const Set& p, const Set& q, Set& r) {
    const u64 *pa = p.a.data(), *pb = p.b.data(), *qa = q.a.data(), *qb = q.b.data();
    u64 *ra = r.a.data(), *rb = r.b.data();
    for (int w = 0; w < W; w++) {
        u64 i = pa[w] & qa[w], j = pb[w] & qb[w], e = ~(i | j);
        ra[w] = i | e; rb[w] = j | e;
    }
}
static void downs(Level& L, int v) {
    if (leafOf[v] >= 0) {
        const V& x = X[leafOf[v]];
        for (int w = 0; w < W; w++) { L.down[v].a[w] = ~x[w]; L.down[v].b[w] = x[w]; }
        return;
    }
    downs(L, ch[v][0]); downs(L, ch[v][1]);
    combine(L.down[ch[v][0]], L.down[ch[v][1]], L.down[v]);
}
static void ups(Level& L, int v) {
    combine(L.down[v], L.up[v], L.mid[v]);
    if (leafOf[v] >= 0) return;
    int c = ch[v][0], d = ch[v][1];
    combine(L.up[v], L.down[d], L.up[c]); combine(L.up[v], L.down[c], L.up[d]);
    ups(L, c); ups(L, d);
}
static unsigned tree_splits(int v, set<unsigned>& out, string& s) {
    unsigned m; unsigned all = (1u << n) - 1;
    if (leafOf[v] >= 0) { m = 1u << leafOf[v]; s += to_string(leafOf[v]); }
    else { s += "("; m = tree_splits(ch[v][0], out, s); s += ","; m |= tree_splits(ch[v][1], out, s); s += ")"; }
    unsigned c = (m & 1) ? all & ~m : m;
    if (__builtin_popcount(c) > 1 && c != (all & ~1u)) out.insert(c);
    return m;
}
static int attach(int v, int x) {           // returns new inner node
    int w = nodes++, y = nodes++;
    leafOf[y] = x; leafOf[w] = -1; par[w] = par[v];
    if (par[v] < 0) top = w; else ch[par[v]][ch[par[v]][1] == v] = w;
    ch[w][0] = v; ch[w][1] = y; par[v] = par[y] = w;
    return w;
}
static void detach(int v) {
    int w = par[v]; par[v] = par[w];
    if (par[w] < 0) top = v; else ch[par[w]][ch[par[w]][1] == w] = v;
    nodes -= 2;
}
static int rootLeaf;
static void report(long long total) {
    set<unsigned> sp; string s = "(" + to_string(rootLeaf) + ",";
    tree_splits(top, sp, s); s += ")";
    if (sp == own) { nOwn++; if (total != target) { fprintf(stderr, "inconsistent sum for T\n"); exit(3); } return; }
    if (total < target) nBetter++; else nEqual++;
    if (examples.size() < 3 || total < bestOther) examples.insert(examples.begin(), s + " diff " + to_string(total - target));
    if (examples.size() > 3) examples.pop_back();
    bestOther = min(bestOther, total);
}
static void search(int depth, unsigned rest, long long cur) {
    visited++;
    if ((visited & 1023) == 0 && chrono::steady_clock::now() > deadline) timeout_ = true;
    if (timeout_) return;
    Level& L = lev[depth];
    const V& r = X[rootLeaf];
    for (int w = 0; w < W; w++) { L.up[top].a[w] = ~r[w]; L.up[top].b[w] = r[w]; }
    downs(L, top); ups(L, top);
    int bestLeaf = -1; vector<pair<long long, int>> bestMoves, moves;
    for (int x = 0; x < n; x++) if (rest >> x & 1) {
        const u64* s = X[x].data();
        long long pending = 0;               // still constant after adding x
        for (int w = 0; w < W; w++)
            pending += __builtin_popcountll(~((L.one[w] | s[w]) & (L.zero[w] | ~s[w])));
        moves.clear();
        for (int v = 0; v < nodes; v++) {
            const u64 *a = L.mid[v].a.data(), *b = L.mid[v].b.data();
            long long c = 0;
            for (int w = 0; w < W; w++) c += __builtin_popcountll((s[w] & ~b[w]) | (~s[w] & ~a[w]));
            evaluated++;
            if (cur + c + pending <= target) moves.push_back({cur + c, v});
        }
        if (bestLeaf < 0 || moves.size() < bestMoves.size()) { bestLeaf = x; bestMoves = moves; }
        if (moves.empty()) return;           // x fits nowhere
    }
    Level& M = lev[depth + 1];
    for (int w = 0; w < W; w++) { M.zero[w] = L.zero[w] | ~X[bestLeaf][w]; M.one[w] = L.one[w] | X[bestLeaf][w]; }
    unsigned rest2 = rest & ~(1u << bestLeaf);
    sort(bestMoves.begin(), bestMoves.end());
    for (auto& m : bestMoves) {
        attach(m.second, bestLeaf);
        if (rest2) search(depth + 1, rest2, m.first); else report(m.first);
        detach(m.second);
        if (timeout_) return;
    }
}

int main(int argc, char** argv) {
    double limit = argc > 1 ? atof(argv[1]) : 1e9;
    int k; string s;
    while (cin >> k >> s) {
        nest.clear(); size_t p = 0; int root = parse(s, p);
        n = ((int)nest.size() + 1) / 2;
        if (n > MAXN || p != s.size()) { fprintf(stderr, "bad input\n"); return 2; }
        vector<unsigned> A;
        for (unsigned f = 0; f < 1u << n; f += 2) { int c = 0; fitch(root, f, c); if (c == k) A.push_back(f); }
        // pad with copies of the constant character: cost 0, but it would count as pending
        W = (A.size() + 63) / 64;
        size_t padded = W * 64 - A.size();
        for (int i = 0; i < n; i++) {
            X[i].assign(W, 0);
            for (size_t j = 0; j < A.size(); j++) if (A[j] >> i & 1) X[i][j / 64] |= 1ull << (j % 64);
        }
        own.clear(); nest_splits(root, (1u << n) - 1, own);
        target = (long long)k * A.size();
        for (auto& L : lev) {
            Set z{V(W), V(W)}; L.down.assign(2 * n, z); L.up = L.mid = L.down; L.zero.assign(W, 0); L.one.assign(W, 0);
        }
        // padding bits: mark both states as seen so they are never pending
        auto pad = [&](V& v) { if (padded) v[W - 1] |= ~0ull << (64 - padded); };
        pad(lev[0].zero); pad(lev[0].one);
        // start from the triple with the largest guaranteed sum
        int b[3] = {0, 1, 2}; long long bv = -1;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int l = j + 1; l < n; l++) {
            long long c = 0;
            for (int w = 0; w < W; w++) c += __builtin_popcountll((X[i][w] | X[j][w] | X[l][w]) & ~(X[i][w] & X[j][w] & X[l][w]));
            if (c > bv) { bv = c; b[0] = i; b[1] = j; b[2] = l; }
        }
        for (int t = 0; t < 3; t++) for (int w = 0; w < W; w++) { lev[0].one[w] |= X[b[t]][w]; lev[0].zero[w] |= ~X[b[t]][w]; }
        rootLeaf = b[0]; nodes = 1; top = 0; par[0] = -1; leafOf[0] = b[1]; attach(0, b[2]);
        visited = evaluated = nBetter = nEqual = nOwn = 0; bestOther = 1LL << 60; examples.clear(); timeout_ = false;
        auto t0 = chrono::steady_clock::now();
        deadline = t0 + chrono::milliseconds((long long)min(limit * 1000, 1e12));
        search(0, ((1u << n) - 1) & ~(1u << b[0] | 1u << b[1] | 1u << b[2]), bv);
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        // self-check: a complete search must meet T itself exactly once
        if (!timeout_ && nOwn != 1) { fprintf(stderr, "T was not found\n"); return 3; }
        printf("n=%d k=%d |A_k|=%zu better=%lld equal=%lld %s nodes=%lld insertions=%lld sec=%.1f T=%s",
               n, k, 2 * A.size(), nBetter, nEqual, timeout_ ? "TIMEOUT" : "complete", visited, evaluated, sec, s.c_str());
        for (auto& e : examples) printf(" | T'=%s", e.c_str());
        printf("\n"); fflush(stdout);
    }
}
