// Search for a counterexample at n = 3k+3 with NO assumption about common subtrees: T and S are
// arbitrary trees on n single leaves. All characters with exactly k changes on T (leaf 0 has state 0,
// so half of A_k) are held as bit planes, one bit per character; lengths are exact popcounts.
//
// stdin: one nested tree T per line.   usage: full k seconds_per_T seed [threads]
// Per T, exact:   nni  = smallest excess of an NNI neighbour of T
//                 spr  = smallest excess of the other regrafting neighbours of T
//        sampled: far  = smallest excess found among trees that are at least two regraftings away
//                 traps = descents over all S != T that got stuck before T (would refute claim D)
// excess(S) = sum over A_k(T) of l(f,S) - k, both signs of characters counted. excess <= 0 is a
// counterexample to the conjecture. Descents: steepest, by subtree regrafting.
#include <algorithm>
#include <array>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
#include <immintrin.h>
#include <omp.h>
using namespace std;
typedef vector<array<int, 3>> Tree;                  // leaves 0..n-1 (one neighbour, rest -1), inner nodes n..2n-3
typedef uint64_t u64;

static void link(Tree& t, int a, int b) { for (int& x : t[a]) if (x < 0) { x = b; break; } for (int& x : t[b]) if (x < 0) { x = a; break; } }
static void cut(Tree& t, int a, int b) { for (int& x : t[a]) if (x == b) { x = -1; break; } for (int& x : t[b]) if (x == a) { x = -1; break; } }
static Tree blank(int n) { return Tree(2 * n - 2, {-1, -1, -1}); }
static int parse(const string& s, size_t& p, Tree& t, int& next) {
    if (s[p] == '(') { p++; int a = parse(s, p, t, next); p++; int b = parse(s, p, t, next); p++; int v = next++; link(t, v, a); link(t, v, b); return v; }
    int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
    return v;
}
static string text(const Tree& t, int v, int p) {
    if (t[v][1] < 0 && t[v][2] < 0) return to_string(v);
    string s; for (int w : t[v]) if (w != p) s += (s.empty() ? "(" : ",") + text(t, w, v);
    return s + ")";
}

struct Move { long len; int v, p, a, b; };
struct Engine {
    int n, k; size_t N = 0, W = 0; long base = 0;    // W = 512-bit words per plane, base = length of T
    u64* mem = nullptr; vector<u64> z;               // z: hash value of each leaf, for tree identity
    vector<int> dn, up; int midp;                    // plane numbers
    u64* plane(int i) { return mem + (size_t)i * W * 16; }           // plane pair: a then b
    ~Engine() { free(mem); }

    long join(int p, int q, int r) {
        const __m512i *A = (__m512i*)plane(p), *B = (__m512i*)plane(q); __m512i* R = (__m512i*)plane(r); __m512i c = _mm512_setzero_si512();
        for (size_t i = 0; i < W; i++) {
            __m512i a = A[i] & B[i], b = A[W + i] & B[W + i], e = ~(a | b);
            c = _mm512_add_epi64(c, _mm512_popcnt_epi64(e)); R[i] = a | e; R[W + i] = b | e;
        }
        return _mm512_reduce_add_epi64(c);
    }
    long meet(int p, int q) {
        const __m512i *A = (__m512i*)plane(p), *B = (__m512i*)plane(q); __m512i c = _mm512_setzero_si512();
        for (size_t i = 0; i < W; i++) c = _mm512_add_epi64(c, _mm512_popcnt_epi64(~((A[i] & B[i]) | (A[W + i] & B[W + i]))));
        return _mm512_reduce_add_epi64(c);
    }
    long insertion(int p, int q, int x) {            // cost of hanging x into the edge with sides p and q
        const __m512i *A = (__m512i*)plane(p), *B = (__m512i*)plane(q), *X = (__m512i*)plane(x); __m512i c = _mm512_setzero_si512();
        for (size_t i = 0; i < W; i++) {
            __m512i a = A[i] & B[i], b = A[W + i] & B[W + i], e = ~(a | b);
            c = _mm512_add_epi64(c, _mm512_popcnt_epi64(~(((a | e) & X[i]) | ((b | e) & X[W + i]))));
        }
        return _mm512_reduce_add_epi64(c);
    }
    long post(const Tree& t, int v, int p) {
        if (v < n) { dn[v] = v; return 0; }
        int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w;
        long s = post(t, c[0], v) + post(t, c[1], v);
        dn[v] = v; return s + join(dn[c[0]], dn[c[1]], dn[v]);
    }
    long length(const Tree& t) { int r = t[0][0]; long s = post(t, r, 0); return s + meet(dn[r], 0); }
    void pre(const Tree& t, int v, int p, int moved, long cost, int pv, int pp, vector<Move>& out) {
        out.push_back({cost + insertion(dn[v], up[v], moved), pv, pp, p, v});
        if (v < n) return;
        int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w;
        for (int j = 0; j < 2; j++) { up[c[j]] = 2 * n + c[j]; join(up[v], dn[c[1 - j]], up[c[j]]); }
        pre(t, c[0], v, moved, cost, pv, pp, out); pre(t, c[1], v, moved, cost, pv, pp, out);
    }
    static Tree regraft(const Tree& t, const Move& q) {
        Tree r = t; int o[2], i = 0; for (int w : t[q.p]) if (w != q.v) o[i++] = w;
        cut(r, q.p, o[0]); cut(r, q.p, o[1]); link(r, o[0], o[1]);
        cut(r, q.a, q.b); link(r, q.a, q.p); link(r, q.p, q.b);
        return r;
    }
    vector<Move> moves(const Tree& t) {
        vector<Move> out;
        for (int p = n; p < 2 * n - 2; p++) for (int v : t[p]) {
            int o[2], i = 0; for (int w : t[p]) if (w != v) o[i++] = w;
            Tree r = t; cut(r, p, v); cut(r, p, o[0]); cut(r, p, o[1]); link(r, o[0], o[1]);
            int leaf = o[0], q = o[1];
            while (leaf >= n) { int y = -1; for (int w : r[leaf]) if (w != q) { y = w; break; } q = leaf; leaf = y; }
            int top = r[leaf][0]; if (top < 0 || top < n) continue;
            long s = post(t, v, p); s += post(r, top, leaf); s += meet(dn[top], leaf);
            up[top] = leaf; size_t from = out.size();
            pre(r, top, leaf, dn[v], s, v, p, out);
            out.erase(remove_if(out.begin() + from, out.end(), [&](const Move& x) { return (x.a == o[0] && x.b == o[1]) || (x.a == o[1] && x.b == o[0]); }), out.end());
        }
        return out;
    }
    // hash of the split set, independent of node names
    static u64 mix(u64 x) { x ^= x >> 31; x *= 0x9E3779B97F4A7C15ull; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; x ^= x >> 32; return x; }
    u64 splitHash(const Tree& t, vector<u64>* list = nullptr) {
        u64 h = 0;
        auto go = [&](auto&& self, int v, int p) -> u64 { if (v < n) return z[v]; u64 s = 0; for (int w : t[v]) if (w != p) s += self(self, w, v); h += mix(s); if (list) list->push_back(s); return s; };
        go(go, t[0][0], 0); return h;
    }
    void setT(const Tree& t) {
        z.resize(n); mt19937_64 g(12345); for (auto& x : z) x = g();
        // characters with exactly k changes, enumerated by leaf states with leaf 0 = 0
        vector<int> order, l(2 * n), r(2 * n);
        auto go = [&](auto&& self, int v, int p) -> void { if (v < n) return; int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w; self(self, c[0], v); self(self, c[1], v); l[v] = c[0]; r[v] = c[1]; order.push_back(v); };
        go(go, t[0][0], 0); int root = t[0][0]; vector<uint32_t> keep; vector<uint8_t> f(2 * n);
        // recursion over the subtree states would be faster; the plain loop is easier to trust. 64 characters at once.
        vector<u64> a(2 * n), b(2 * n); size_t total = (size_t)1 << (n - 1);
        for (size_t block = 0; block < total; block += 64) {
            static const u64 low[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
            a[0] = ~0ull; b[0] = 0;
            for (int i = 1; i < n; i++) { b[i] = i <= 6 ? low[i - 1] : (block >> (i - 1) & 1) ? ~0ull : 0; a[i] = ~b[i]; }
            u64 c[6] = {0, 0, 0, 0, 0, 0}; auto add = [&](u64 e) { for (int j = 0; j < 6 && e; j++) { u64 g2 = c[j] & e; c[j] ^= e; e = g2; } };
            for (int v : order) { u64 x = a[l[v]] & a[r[v]], y = b[l[v]] & b[r[v]], e = ~(x | y); a[v] = x | e; b[v] = y | e; add(e); }
            add(~((a[root] & a[0]) | (b[root] & b[0])));
            u64 ok = ~0ull; for (int j = 0; j < 6; j++) ok &= (k >> j & 1) ? c[j] : ~c[j];
            while (ok) { int j = __builtin_ctzll(ok); ok &= ok - 1; keep.push_back((uint32_t)(block + j)); }
        }
        N = keep.size(); size_t w = (N + 511) / 512;
        if (w != W || !mem) { W = w; free(mem); mem = (u64*)aligned_alloc(64, (size_t)(4 * n + 1) * W * 128); }
        for (int i = 0; i < n; i++) {
            u64* q = plane(i); for (size_t j = 0; j < W * 16; j++) q[j] = ~0ull;                 // padding: both states allowed, never a change
            for (size_t j = 0; j < N; j++) { bool x = i && (keep[j] >> (i - 1) & 1); (x ? q : q + W * 8)[j / 64] &= ~(1ull << (j % 64)); }
        }
        dn.assign(2 * n, 0); up.assign(2 * n, 0); base = length(t);
        if (base != (long)N * k) { puts("SELF-CHECK FAILED"); exit(1); }
    }
};

static Tree randomTree(int n, mt19937_64& g) {
    Tree t = blank(n); vector<int> pm(n); for (int i = 0; i < n; i++) pm[i] = i; shuffle(pm.begin(), pm.end(), g);
    link(t, pm[0], pm[1]); vector<pair<int, int>> E{{pm[0], pm[1]}};
    for (int i = 2; i < n; i++) { int e = g() % E.size(), v = n + i - 2; auto [x, y] = E[e]; cut(t, x, y); link(t, x, v); link(t, v, y); link(t, v, pm[i]); E[e] = {x, v}; E.push_back({v, y}); E.push_back({v, pm[i]}); }
    return t;
}
static Tree caterpillar(int n, vector<int> o) {      // leaves in this order, o[0], o[1] and o[n-2], o[n-1] are the cherries
    Tree t = blank(n); int prev = o[0]; for (int i = 1; i < n - 1; i++) { int v = n + i - 1; link(t, prev, v); link(t, v, o[i]); prev = v; } link(t, prev, o[n - 1]); return t;
}

int main(int argc, char** argv) {
    int k = atoi(argv[1]); double seconds = atof(argv[2]); u64 seed = atoll(argv[3]); if (argc > 4) omp_set_num_threads(atoi(argv[4]));
    vector<string> in; string s; while (getline(cin, s)) if (s.size()) in.push_back(s);
#pragma omp parallel
    {
        Engine e;
#pragma omp for schedule(dynamic, 1)
        for (size_t q = 0; q < in.size(); q++) {
            int n = 1 + count(in[q].begin(), in[q].end(), ','); mt19937_64 g(seed * 1000003 + q);
            if (n != e.n) { free(e.mem); e.mem = nullptr; e.W = 0; }
            e.n = n; e.k = k; Tree T = blank(n); size_t p = 1; int next = n, a = parse(in[q], p, T, next); p++; int b = parse(in[q], p, T, next); link(T, a, b);
            e.setT(T); u64 hT = e.splitHash(T);
            // leaves in planar order of T, for structured starts
            vector<int> planar; { auto go = [&](auto&& self, int v, int from) -> void { if (v < n) { planar.push_back(v); return; } for (int w : T[v]) if (w != from) self(self, w, v); }; planar.push_back(0); go(go, T[0][0], 0); }
            unordered_set<u64> near, reach; vector<u64> own; e.splitHash(T, &own); sort(own.begin(), own.end());
            long nni = LONG_MAX, spr = LONG_MAX, far = LONG_MAX, any = LONG_MAX; string tn, ts, tf;
            for (auto& x : e.moves(T)) {
                Tree r = Engine::regraft(T, x); vector<u64> l; u64 h = e.splitHash(r, &l); sort(l.begin(), l.end()); vector<u64> d; set_difference(l.begin(), l.end(), own.begin(), own.end(), back_inserter(d));
                if (h == hT) continue;
                reach.insert(h); long E = x.len - e.base;
                if (d.size() == 1) { near.insert(h); if (E < nni) nni = E, tn = text(r, r[0][0], 0); } else if (E < spr) spr = E, ts = text(r, r[0][0], 0);
            }
            long traps = 0, descents[2] = {0, 0}; string trap; auto end = chrono::steady_clock::now() + chrono::milliseconds((long)(seconds * 1000));
            for (long it = 0; chrono::steady_clock::now() < end; it++) {
                bool restricted = it % 3 != 0;         // two thirds of the descents avoid T and its regrafting neighbours
                Tree t; int kind = g() % 5;
                if (kind == 0) t = randomTree(n, g);
                else if (kind == 1) { vector<int> pm(n); for (int i = 0; i < n; i++) pm[i] = i; shuffle(pm.begin(), pm.end(), g); t = blank(n); for (int v = n; v < 2 * n - 2; v++) for (int w : T[v]) if (w < n) link(t, v, pm[w]); else if (w > v) link(t, v, w); }
                else if (kind == 2) { vector<int> o; for (int i = 0, j = n - 1; i <= j; i++, j--) { o.push_back(planar[i]); if (i < j) o.push_back(planar[j]); } for (int c = g() % 4; c > 0; c--) swap(o[g() % n], o[g() % n]); t = caterpillar(n, o); }   // ladder
                else {
                    t = T;
                    for (int c = 2 + g() % (kind == 3 ? 3 : 8); c > 0; c--) { Tree r; do {                                         // random regrafting: target edge outside the moved part
                            int P = n + g() % (n - 2), v = t[P][g() % 3]; int A = g() % (2 * n - 2), B = t[A][A < n ? 0 : g() % 3];
                            bool in_ = false; auto go = [&](auto&& self, int x, int from) -> void { if (x == A || x == B) in_ = true; for (int w : t[x]) if (w >= 0 && w != from) self(self, w, x); }; go(go, v, P); 
                            if (in_ || A == P || B == P) continue;
                            r = Engine::regraft(t, {0, v, P, A, B}); } while (r.empty()); t = r; } }
                u64 h = e.splitHash(t); if (h == hT || (restricted && reach.count(h))) continue;
                long len = e.length(t); bool atT = false, done = false;
                while (chrono::steady_clock::now() < end) {
                    auto mv = e.moves(t); sort(mv.begin(), mv.end(), [](const Move& x, const Move& y) { return x.len < y.len; }); bool go = false;
                    for (auto& x : mv) { if (x.len >= len) break; Tree r = Engine::regraft(t, x); u64 y = e.splitHash(r); if (restricted ? (y == hT || reach.count(y)) : y == hT) { if (!restricted) { atT = true; go = true; break; } continue; } t = r; len = x.len; h = y; go = true; break; }
                    if (atT) break;
                    if (!go) { done = true; break; }
                }
                if (len - e.base < any) any = len - e.base;
                if (!reach.count(h) && len - e.base < far) far = len - e.base, tf = text(t, t[0][0], 0);
                if (atT || done) descents[restricted]++;
                if (done && !restricted) { traps++; trap = text(t, t[0][0], 0); }
            }
#pragma omp critical
            {
                printf("k=%d n=%d half=%zu nni=%ld spr=%ld far=%ld min=%ld traps=%ld descents=%ld+%ld | T=%s | nni:(0,%s) | spr:(0,%s) | far:(0,%s)%s%s\n", k, n, e.N, 2 * nni, 2 * spr, far == LONG_MAX ? -1 : 2 * far, 2 * min(min(nni, spr), min(far, any)), traps,
                       descents[0], descents[1], in[q].c_str(), tn.c_str(), ts.c_str(), tf.c_str(), traps ? " | trap:(0," : "", traps ? (trap + ")").c_str() : "");
                fflush(stdout);
            }
        }
    }
}
