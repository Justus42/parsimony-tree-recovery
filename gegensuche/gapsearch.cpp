// Complete search: for a tree T and k, find every tree T' != T with
//     excess(T') = sum_{f in A_k(T)} l(f,T') - l(f,T)  <=  excess of T's best NNI neighbour.
// If nothing but T and NNI neighbours with exactly that excess turns up, then T beats every
// tree (if the best NNI excess is positive) and no tree is better than the best neighbour.
//
// Method. T' is built leaf by leaf. For a partial tree P on the leaf set S let
//   c_x(e) = characters whose length grows when leaf x is put on edge e of P,
//   Const  = characters constant on S (they change at least once on T').
// In a completed T' every missing leaf x sits on one edge e_x of P, and restricting a tree
// never increases a length, so   length(T') >= length(P) + | Const u c_x(e_x) u c_y(e_y) u ... |.
// P with x on e is discarded only if no choice of edges for the other leaves keeps this bound
// within the limit (searched exhaustively, or not discarded once the effort cap is reached).
// Symmetry: the first D leaves are a fixed set S, and the first D+2 leaves a fixed set S2.
// Let H2 = {g in Aut(T): g(S2) = S2} and H = {g in H2: g(S) = S}. Partial trees Q on S2 are ordered
// by (Q restricted to S, Q). In each orbit of H2 only the smallest Q is continued, and already on S
// a partial tree is dropped if some g in H makes it smaller, since then every extension to S2
// becomes smaller too. Hence every T' is found up to automorphisms of T; the output counts are
// orbit-expanded.
//
// Self-checks in every run: T is found exactly once with excess 0, and the best NNI neighbours,
// computed separately, are all found.
//
// Characters are stored up to complement; printed excesses are full sums (twice the stored ones).
// stdin: "<k> <nested tree>" per line.  usage: gapsearch [D] [extra] [threads]
//   extra: added to the limit (full-sum units), only for tests.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <atomic>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef vector<int> Perm;
typedef vector<unsigned> Splits;
static const int MAXN = 20, MAXE = 2 * MAXN;

// ---------- trees as rooted binary trees below leaf `rootLeaf` ----------
struct Tree {
    int par[2 * MAXN], ch[2 * MAXN][2], leaf[2 * MAXN], nodes, top, root;
    int attach(int v, int x) {
        int w = nodes++, y = nodes++;
        leaf[y] = x; leaf[w] = -1; par[w] = par[v];
        if (par[v] < 0) top = w; else ch[par[v]][ch[par[v]][1] == v] = w;
        ch[w][0] = v; ch[w][1] = y; par[v] = par[y] = w;
        return w;
    }
    void detach(int v) {
        int w = par[v]; par[v] = par[w];
        if (par[w] < 0) top = v; else ch[par[w]][ch[par[w]][1] == w] = v;
        nodes -= 2;
    }
    unsigned collect(int v, unsigned all, unsigned low, Splits& out) const {
        unsigned m = leaf[v] >= 0 ? 1u << leaf[v] : collect(ch[v][0], all, low, out) | collect(ch[v][1], all, low, out);
        unsigned c = (m & low) ? all & ~m : m;
        if (__builtin_popcount(c) > 1 && __builtin_popcount(c) < __builtin_popcount(all) - 1) out.push_back(c);
        return m;
    }
    Splits splits(unsigned all) const {
        Splits s; collect(top, all, all & -all, s);
        sort(s.begin(), s.end()); s.erase(unique(s.begin(), s.end()), s.end());
        return s;
    }
    string text(int v) const { return leaf[v] >= 0 ? to_string(leaf[v]) : "(" + text(ch[v][0]) + "," + text(ch[v][1]) + ")"; }
};
static Splits image(const Splits& s, const Perm& g, unsigned all) {
    unsigned low = all & -all; Splits r;
    for (unsigned m : s) {
        unsigned c = 0;
        for (unsigned q = m; q; q &= q - 1) c |= 1u << g[__builtin_ctz(q)];
        r.push_back((c & low) ? all & ~c : c);
    }
    sort(r.begin(), r.end());
    return r;
}

// ---------- input tree ----------
struct Nest { int leaf, l, r; };
static vector<Nest> nest;
static int parse(const string& s, size_t& p) {
    if (s[p] == '(') {
        p++; int a = parse(s, p); p++; int b = parse(s, p); p++;
        nest.push_back({-1, a, b});
    } else {
        int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
        nest.push_back({v, -1, -1});
    }
    return (int)nest.size() - 1;
}
static int fitch(int v, unsigned f, int& c) {
    if (nest[v].leaf >= 0) return 1 << ((f >> nest[v].leaf) & 1);
    int a = fitch(nest[v].l, f, c), b = fitch(nest[v].r, f, c);
    if (a & b) return a & b;
    c++; return 3;
}
static unsigned nest_splits(int v, unsigned all, Splits& out) {
    unsigned m = nest[v].leaf >= 0 ? 1u << nest[v].leaf : nest_splits(nest[v].l, all, out) | nest_splits(nest[v].r, all, out);
    unsigned c = (m & 1) ? all & ~m : m;
    if (__builtin_popcount(c) > 1 && c != (all & ~1u)) out.push_back(c);
    return m;
}

// ---------- globals of one run ----------
static int n, W, D, D2;
static unsigned ALL;
static vector<u64> X[MAXN];
static long long limit_;
static vector<Perm> aut, stab, stab2;       // Aut(T), H, H2
static unsigned setS, setS2;
static Splits own;
static vector<int> order_;
static thread_local map<Splits, long long> found;
static thread_local long long visited, tested, capped, reps2;
static long long levelD, levelDkept;

struct Level {
    vector<u64> da, db, ua, ub, ma, mb;     // down / up / middle sets per node
    vector<u64> cons;                       // characters constant on S
    vector<u64> c;                          // c_x(e) \ Const, per leaf and edge
    u64* C(int x, int e) { return &c[(size_t)(x * MAXE + e) * W]; }
    int cnt[MAXN][MAXE];
    vector<vector<u64>> uni;                // unions in the bound search
};
static thread_local vector<Level> lev;
static thread_local Tree P;
struct Task { Tree P; int depth; unsigned rest; long long cur; vector<u64> cons; };
static vector<Task> tasks;                  // partial trees on S that survive the symmetry test

static inline int uncount(const u64* p, const u64* q) {
    long long c = 0; for (int w = 0; w < W; w++) c += __builtin_popcountll(p[w] | q[w]);
    return (int)c;
}
static inline void comb(const u64* pa, const u64* pb, const u64* qa, const u64* qb, u64* ra, u64* rb) {
    for (int w = 0; w < W; w++) {
        u64 i = pa[w] & qa[w], j = pb[w] & qb[w], e = ~(i | j);
        ra[w] = i | e; rb[w] = j | e;
    }
}
#define DA(v) (L.da.data() + (size_t)(v) * W)
#define DB(v) (L.db.data() + (size_t)(v) * W)
#define UA(v) (L.ua.data() + (size_t)(v) * W)
#define UB(v) (L.ub.data() + (size_t)(v) * W)
#define MA(v) (L.ma.data() + (size_t)(v) * W)
#define MB(v) (L.mb.data() + (size_t)(v) * W)
static void downs(Level& L, int v) {
    if (P.leaf[v] >= 0) {
        const u64* x = X[P.leaf[v]].data(); u64 *a = DA(v), *b = DB(v);
        for (int w = 0; w < W; w++) { a[w] = ~x[w]; b[w] = x[w]; }
        return;
    }
    int c = P.ch[v][0], d = P.ch[v][1];
    downs(L, c); downs(L, d); comb(DA(c), DB(c), DA(d), DB(d), DA(v), DB(v));
}
static void ups(Level& L, int v) {
    comb(DA(v), DB(v), UA(v), UB(v), MA(v), MB(v));
    if (P.leaf[v] >= 0) return;
    int c = P.ch[v][0], d = P.ch[v][1];
    comb(UA(v), UB(v), DA(d), DB(d), UA(c), UB(c)); comb(UA(v), UB(v), DA(c), DB(c), UA(d), UB(d));
    ups(L, c); ups(L, d);
}

// Candidates of the missing leaves: dom[i] = bit set of edges, ok[i][e][j] = edges of leaf j
// compatible with leaf i on edge e (union bound for the pair).
struct Doms { int m; int x[MAXN]; unsigned dom[MAXN]; unsigned ok[MAXN][MAXE][MAXN]; };

// Is there a choice of edges for the leaves not in `done` with |cur u ...| <= budget?
// Returns true if the effort cap is hit.
static thread_local int effort;
static bool completable(Level& L, const Doms& Q, unsigned done, const unsigned* dom, const u64* cur, int budget) {
    int i = -1, few = 99, open = 0;
    for (int j = 0; j < Q.m; j++) if (!(done >> j & 1)) { open++; int c = __builtin_popcount(dom[j]); if (c < few) { few = c; i = j; } }
    if (!open) return true;
    for (unsigned q = dom[i]; q; q &= q - 1) {
        int e = __builtin_ctz(q);
        unsigned d2[MAXN]; bool ok = true;
        for (int j = 0; j < Q.m && ok; j++) if (j != i && !(done >> j & 1)) { d2[j] = dom[j] & Q.ok[i][e][j]; ok = d2[j] != 0; }
        if (!ok) continue;
        if (--effort < 0) return true;
        const u64* s = L.C(Q.x[i], e);
        if (uncount(cur, s) > budget) continue;
        if (open == 1) return true;
        u64* u = L.uni[open].data();
        for (int w = 0; w < W; w++) u[w] = cur[w] | s[w];
        if (completable(L, Q, done | 1u << i, d2, u, budget)) return true;
    }
    return false;
}

static thread_local Doms pool[MAXN];
static Splits restricted(const Splits& s, unsigned S) {
    Splits r; unsigned low = S & -S;
    for (unsigned m : s) {
        unsigned c = m & S; if (c & low) c = S & ~c;
        int z = __builtin_popcount(c); if (z > 1 && z < __builtin_popcount(S) - 1) r.push_back(c);
    }
    sort(r.begin(), r.end()); r.erase(unique(r.begin(), r.end()), r.end());
    return r;
}
static bool smallest2(const Splits& me) {
    Splits part = restricted(me, setS);
    for (auto& g : stab2) {
        Splits im = image(me, g, setS2), ip = restricted(im, setS);
        if (ip < part || (ip == part && im < me)) return false;
    }
    return true;
}
static void search(int depth, unsigned rest, long long cur) {
    visited++;
    Level& L = lev[depth];
    const u64* r = X[P.root].data();
    { u64 *a = UA(P.top), *b = UB(P.top); for (int w = 0; w < W; w++) { a[w] = ~r[w]; b[w] = r[w]; } }
    downs(L, P.top); ups(L, P.top);
    long long nc = 0;
    for (int w = 0; w < W; w++) nc += __builtin_popcountll(L.cons[w]);
    int budget = (int)min(limit_ - cur - nc, (long long)1 << 30);
    if (budget < 0) return;
    int fixedLeaf = depth + 3 < max(D, D2) ? order_[depth + 3] : -1;       // static order up to D leaves
    Doms& Q = pool[depth]; Q.m = 0;
    for (unsigned q = rest; q; q &= q - 1) {
        int x = __builtin_ctz(q), i = Q.m++; const u64 *s = X[x].data(), *k = L.cons.data();
        Q.x[i] = x; Q.dom[i] = 0;
        for (int v = 0; v < P.nodes; v++) {
            const u64 *a = MA(v), *b = MB(v); u64* c = L.C(x, v); long long m = 0;
            for (int w = 0; w < W; w++) { c[w] = ((s[w] & ~b[w]) | (~s[w] & ~a[w])) & ~k[w]; m += __builtin_popcountll(c[w]); }
            L.cnt[x][v] = m;
            if (m <= budget) Q.dom[i] |= 1u << v;
        }
        if (!Q.dom[i]) return;
    }
    int m = Q.m;
    if (m == 1) {                           // last leaf: c is exact, and Const is now used up
        for (unsigned q = Q.dom[0]; q; q &= q - 1) {
            int e = __builtin_ctz(q);
            P.attach(e, Q.x[0]); found[P.splits(ALL)] = cur + nc + L.cnt[Q.x[0]][e]; P.detach(e);
        }
        return;
    }
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
        for (unsigned t = Q.dom[j]; t; t &= t - 1) Q.ok[j][__builtin_ctz(t)][i] = 0;
        for (unsigned q = Q.dom[i]; q; q &= q - 1) {
            int e = __builtin_ctz(q); unsigned g = 0; const u64* c = L.C(Q.x[i], e);
            for (unsigned t = Q.dom[j]; t; t &= t - 1) {
                int f = __builtin_ctz(t);
                if (uncount(c, L.C(Q.x[j], f)) <= budget) { g |= 1u << f; Q.ok[j][f][i] |= 1u << e; }
            }
            Q.ok[i][e][j] = g;
            if (!g) Q.dom[i] &= ~(1u << e);
        }
        if (!Q.dom[i]) return;
    }
    for (bool change = true; change;) {     // drop edges without a partner for some other leaf
        change = false;
        for (int i = 0; i < m; i++) {
            for (unsigned q = Q.dom[i]; q; q &= q - 1) {
                int e = __builtin_ctz(q); bool ok = true;
                for (int j = 0; j < m && ok; j++) if (j != i) ok = Q.ok[i][e][j] & Q.dom[j];
                if (!ok) { Q.dom[i] &= ~(1u << e); change = true; }
            }
            if (!Q.dom[i]) return;
        }
    }
    int pick = -1;
    for (int i = 0; i < m; i++)
        if (fixedLeaf >= 0 ? Q.x[i] == fixedLeaf : pick < 0 || __builtin_popcount(Q.dom[i]) < __builtin_popcount(Q.dom[pick])) pick = i;
    Level& M = lev[depth + 1]; int px = Q.x[pick];
    const u64 *x = X[px].data(), *x0 = X[P.root].data();
    long long nc2 = 0;
    for (int w = 0; w < W; w++) { M.cons[w] = L.cons[w] & ~(x[w] ^ x0[w]); nc2 += __builtin_popcountll(M.cons[w]); }
    unsigned rest2 = rest & ~(1u << px);
    for (unsigned q = Q.dom[pick]; q; q &= q - 1) {
        int e = __builtin_ctz(q);
        tested++;
        if (m > 2) {                        // for m = 2 the pair table has already decided
            unsigned d2[MAXN];
            for (int j = 0; j < m; j++) if (j != pick) d2[j] = Q.dom[j] & Q.ok[pick][e][j];
            effort = 20000;
            bool ok = completable(L, Q, 1u << pick, d2, L.C(px, e), budget);
            if (effort < 0) capped++;
            if (!ok) continue;
        }
        // true increase: c_x(e) plus the characters of Const in which x differs
        long long inc = L.cnt[px][e] + nc - nc2;
        P.attach(e, px);
        if (depth + 4 == D) {
            unsigned S = ALL & ~rest2; levelD++; bool go = true;
            Splits me = P.splits(S);
            for (auto& g : stab) if (image(me, g, S) < me) { go = false; break; }
            levelDkept += go;
            if (go) tasks.push_back({P, depth + 1, rest2, cur + inc, M.cons});
        } else if (depth + 4 == D2) {
            if (smallest2(P.splits(setS2))) { reps2++; search(depth + 1, rest2, cur + inc); }
        } else search(depth + 1, rest2, cur + inc);
        P.detach(e);
    }
}

static void automorphisms(const Splits& s, vector<Perm>& out) {
    vector<vector<int>> d(n, vector<int>(n, 0));
    for (unsigned m : s) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) d[i][j] += ((m >> i) ^ (m >> j)) & 1;
    Perm p; unsigned used = 0;
    auto rec = [&](auto&& self) -> void {
        int i = p.size();
        if (i == n) { if (image(s, p, ALL) != s) { fprintf(stderr, "bad automorphism\n"); exit(3); } out.push_back(p); return; }
        for (int x = 0; x < n; x++) if (!(used >> x & 1)) {
            bool ok = true;
            for (int j = 0; j < i && ok; j++) ok = d[i][j] == d[x][p[j]];
            if (ok) { used |= 1u << x; p.push_back(x); self(self); p.pop_back(); used &= ~(1u << x); }
        }
    };
    rec(rec);
}

static void allocate() {
    lev.assign(n, {});
    for (auto& L : lev) {
        size_t z = (size_t)2 * n * W; for (auto* v : {&L.da, &L.db, &L.ua, &L.ub, &L.ma, &L.mb}) v->assign(z, 0);
        L.cons.assign(W, 0); L.c.assign((size_t)n * MAXE * W, 0); L.uni.assign(n, vector<u64>(W));
    }
}

int main(int argc, char** argv) {
    int wantD = argc > 1 ? atoi(argv[1]) : 8; long long extra = argc > 2 ? atoll(argv[2]) : 0; int threads = argc > 3 ? atoi(argv[3]) : 1;
    int k; string s;
    while (cin >> k >> s) {
        nest.clear(); size_t p = 0; int root = parse(s, p);
        n = ((int)nest.size() + 1) / 2; ALL = (1u << n) - 1; D = min(wantD, n - 1);
        vector<unsigned> A;
        for (unsigned f = 0; f < 1u << n; f += 2) { int c = 0; fitch(root, f, c); if (c == k) A.push_back(f); }
        W = ((A.size() + 63) / 64 + 7) / 8 * 8;
        for (int i = 0; i < n; i++) {
            X[i].assign(W, 0);
            for (size_t j = 0; j < A.size(); j++) if (A[j] >> i & 1) X[i][j / 64] |= 1ull << (j % 64);
        }
        // unused bits are constant characters and must not count as "changes at least once"
        vector<u64> real(W, 0); for (size_t j = 0; j < A.size(); j++) real[j / 64] |= 1ull << (j % 64);
        long long target = (long long)k * A.size();
        own.clear(); nest_splits(root, ALL, own); sort(own.begin(), own.end()); own.erase(unique(own.begin(), own.end()), own.end());

        // NNI neighbours of T by direct Fitch: at split ab|cd replace ab by ac and by bc
        long long bestN = 1LL << 60; vector<pair<Splits, long long>> nb;
        for (unsigned m : own) {
            auto parts = [&](unsigned side) {                    // the two maximal clades inside a side
                vector<unsigned> cl; for (int i = 0; i < n; i++) if (side >> i & 1) cl.push_back(1u << i);
                for (unsigned q : own) for (unsigned c : {q, ALL & ~q}) if ((c & side) == c && c != side) cl.push_back(c);
                for (unsigned c : cl) for (unsigned e : cl) if ((c | e) == side && !(c & e)) return make_pair(c, e);
                fprintf(stderr, "parts\n"); exit(3);
            };
            auto [a, b] = parts(m); auto [c, d] = parts(ALL & ~m); (void)d;
            for (unsigned repl : {a | c, b | c}) {
                Splits t; for (unsigned q : own) if (q != m) t.push_back(q);
                t.push_back(repl & 1 ? ALL & ~repl : repl); sort(t.begin(), t.end());
                // length via Fitch on the split system: process clades (sides without leaf 0) by size
                vector<unsigned> cl = t; sort(cl.begin(), cl.end(), [](unsigned x, unsigned y) { int p = __builtin_popcount(x), q = __builtin_popcount(y); return p != q ? p < q : x < y; });
                cl.push_back(ALL & ~1u);
                map<unsigned, vector<u64>> SA, SB; long long len = 0; vector<unsigned> open;
                for (int i = 1; i < n; i++) { SB[1u << i] = X[i]; auto z = X[i]; for (auto& w : z) w = ~w; SA[1u << i] = z; open.push_back(1u << i); }
                for (unsigned q : cl) {
                    vector<unsigned> in, rest; for (unsigned o : open) ((o & q) == o ? in : rest).push_back(o);
                    if (in.size() != 2) { fprintf(stderr, "not binary\n"); exit(3); }
                    vector<u64> ra(W), rb(W); auto &a0 = SA[in[0]], &b0 = SB[in[0]], &a1 = SA[in[1]], &b1 = SB[in[1]];
                    for (int w = 0; w < W; w++) { u64 i = a0[w] & a1[w], j = b0[w] & b1[w], e = ~(i | j); len += __builtin_popcountll(e); ra[w] = i | e; rb[w] = j | e; }
                    SA[q] = ra; SB[q] = rb; rest.push_back(q); open = rest;
                }
                auto &fa = SA[ALL & ~1u];                         // leaf 0 has state 0
                for (int w = 0; w < W; w++) len += __builtin_popcountll(~fa[w]);
                nb.push_back({t, len}); bestN = min(bestN, len);
            }
        }
        limit_ = max(bestN, target) + extra / 2;

        aut.clear(); automorphisms(own, aut);
        // Fixed leaf sets S2 and S inside it: large symmetry first, then few constant characters.
        auto group = [&](const vector<Perm>& G, unsigned S) {
            vector<Perm> r;
            for (auto& g : G) { unsigned im = 0; for (int i = 0; i < n; i++) if (S >> i & 1) im |= 1u << g[i]; if (im == S) r.push_back(g); }
            return r;
        };
        auto choose = [&](const vector<Perm>& G, unsigned inside, int size) {
            unsigned bestS = 0; double bestV = -1;
            for (unsigned S = 0; S <= ALL; S++) if (__builtin_popcount(S) == size && (S & inside) == S) {
                set<unsigned long long> act;                    // action of the stabiliser on S, as a number
                for (auto& g : G) {
                    unsigned im = 0; unsigned long long a = 0;
                    for (int i = 0; i < n; i++) if (S >> i & 1) { im |= 1u << g[i]; a = a * 23 + g[i]; }
                    if (im == S) act.insert(a);
                }
                long long cons = 0;
                for (int w = 0; w < W; w++) { u64 o = 0, z = ~0ull; for (int i = 0; i < n; i++) if (S >> i & 1) { o |= X[i][w]; z &= X[i][w]; } cons += __builtin_popcountll(~(o & ~z) & real[w]); }
                double v = act.size() * (1 - (double)cons / A.size());
                if (v > bestV) { bestV = v; bestS = S; }
            }
            return bestS;
        };
        D2 = D + 2 < n ? D + 2 : 0;
        setS2 = D2 ? choose(aut, ALL, D2) : ALL; stab2 = group(aut, setS2);
        setS = choose(stab2, setS2, D); stab = group(stab2, setS);
        order_.clear();
        for (int i = 0; i < n; i++) if (setS >> i & 1) order_.push_back(i);
        for (int i = 0; i < n; i++) if ((setS2 & ~setS) >> i & 1) order_.push_back(i);

        allocate();
        int a = order_[0], b = order_[1], c = order_[2]; long long len = 0;
        for (int w = 0; w < W; w++) {
            u64 o = X[a][w] | X[b][w] | X[c][w], z = X[a][w] & X[b][w] & X[c][w];
            len += __builtin_popcountll(o & ~z); lev[0].cons[w] = ~(o & ~z) & real[w];
        }
        P.root = a; P.nodes = 1; P.top = 0; P.par[0] = -1; P.leaf[0] = b; P.attach(0, c);
        found.clear(); visited = tested = capped = reps2 = 0; tasks.clear(); levelD = levelDkept = 0;
        auto t0 = chrono::steady_clock::now();
        search(0, ALL & ~(1u << a | 1u << b | 1u << c), len);
        {
            atomic<size_t> nextTask{0}; vector<thread> team; vector<map<Splits, long long>> part(threads);
            vector<array<long long, 4>> stats(threads);
            for (int i = 0; i < threads; i++) team.emplace_back([&, i] {
                allocate(); visited = tested = capped = reps2 = 0; found.clear();
                for (size_t j; (j = nextTask++) < tasks.size();) {
                    const Task& t = tasks[j]; P = t.P; lev[t.depth].cons = t.cons; search(t.depth, t.rest, t.cur);
                }
                part[i] = found; stats[i] = {visited, tested, capped, reps2};
            });
            for (auto& t : team) t.join();
            for (int i = 0; i < threads; i++) { found.insert(part[i].begin(), part[i].end()); visited += stats[i][0]; tested += stats[i][1]; capped += stats[i][2]; reps2 += stats[i][3]; }
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

        map<Splits, long long> all;
        for (auto& f : found) for (auto& g : aut) {
            auto r = all.insert({image(f.first, g, ALL), f.second});
            if (!r.second && r.first->second != f.second) { fprintf(stderr, "orbit mismatch\n"); return 3; }
        }
        if (!all.count(own) || all[own] != target) { fprintf(stderr, "T was not found\n"); return 3; }
        for (auto& q : nb) if (q.second <= limit_ && (!all.count(q.first) || all[q.first] != q.second)) { fprintf(stderr, "NNI neighbour missed\n"); return 3; }
        long long q1b = 0, q1e = 0, q2 = 0, same = 0; string ex;
        for (auto& f : all) if (f.first != own) {
            q1b += f.second < target; q1e += f.second == target; q2 += f.second < bestN; same += f.second == bestN;
            if (f.second < bestN && ex.empty()) { ex = " | splits(T')="; for (unsigned m : f.first) { ex += "{"; for (int i = 0; i < n; i++) if (m >> i & 1) ex += to_string(i) + ","; ex.back() = '}'; } ex += " excess " + to_string(2 * (f.second - target)); }
        }
        long long nniSame = 0; { set<Splits> u; for (auto& q : nb) if (q.second == bestN) u.insert(q.first); nniSame = u.size(); }
        printf("n=%d k=%d |A_k|=%zu best_NNI_excess=%lld better_than_T=%lld tie_with_T=%lld better_than_NNI=%lld equal_NNI=%lld of_which_NNI=%lld trees_within_limit=%zu "
               "aut=%zu H2=%zu H=%zu S_trees=%lld/%lld S2_trees=%lld nodes=%lld tested=%lld capped=%lld sec=%.2f T=%s%s\n",
               n, k, 2 * A.size(), 2 * (bestN - target), q1b, q1e, q2, same, nniSame, all.size() - 1, aut.size(), stab2.size(), stab.size(), levelDkept, levelD, reps2, visited, tested, capped, sec, s.c_str(), ex.c_str());
        fflush(stdout);
    }
}
