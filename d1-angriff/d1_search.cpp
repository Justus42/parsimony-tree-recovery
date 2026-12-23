// Attack on conjecture D1 (versuche/behauptung-d-mittel.md): S != T on m common blocks; a move takes ONE block B and puts it at
// an edge whose split exists in S - B and in T - B and which is at most R inner nodes away from the true place of B in T.
// D1: for k >= 6, n >= 3k+3 some move with R = 1 strictly lowers the sum of l(x,S) over A_k(T).
//
// Exact counting: every block enters only through its Fitch message (a, b or *) and the number of characters behind it.
// Block states are packed into bit planes, sorted by weight; sums are integers held in double (exact below 2^53).
// With F(e) = Fitch set of S - B at edge e, attaching B at e costs l(S-B) + [message of B misses F(e)], so
//     gain of moving B to e = missed(current edge) - missed(e).
// The same formula holds for a whole subtree of S instead of B, which gives the check of D (every regrafting).
//
//   d1_search eval                      stdin: "k sizes T S" per line; prints best gain by distance and over all regraftings
//   d1_search fixed SECONDS SEED [R]    stdin: "k sizes T" per line; annealing over S for each T, SECONDS each
//        R = 0, 1, 2, ..: rule with radius R;  R = 100: one block anywhere;  R = 101: any regrafting, i.e. claim D itself
//   d1_search joint M K N SECONDS SEED [R [MAXSIZE]]   annealing over S, T and the block sizes together
//   d1_search grow K M SECONDS SEED [R [MAXSIZE]]      stdin: pairs "k sizes T S"; blocks are inserted or enlarged until k = K,
//                                       n = 3K+3 with at most M blocks, then the joint annealing starts from there
// Values: best gain times n / |A_k(T)|. A value <= 0 refutes the rule for that pair. Annealing is sampling, not proof.
#include <algorithm>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <immintrin.h>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
typedef uint32_t Mask;
typedef vector<array<int, 3>> Tree;                   // leaves 0..m-1 use entry 0; inner nodes m..2m-3
static const int CH = 32;                             // vectors per chunk

static int deg(int m, int v) { return v < m ? 1 : 3; }
static void swapNb(Tree& t, int x, int a, int b) { for (int& y : t[x]) if (y == a) { y = b; return; } abort(); }
static Mask below(const Tree& t, int m, int v, int p) { if (v < m) return 1u << v; Mask r = 0; for (int w : t[v]) if (w != p) r |= below(t, m, w, v); return r; }
static string text(const Tree& t, int m, int v, int p) { if (v < m) return to_string(v); string s; for (int w : t[v]) if (w != p) s += (s.empty() ? "(" : ",") + text(t, m, w, v); return s + ")"; }
static string text(const Tree& t, int m) { return "(0," + text(t, m, t[0][0], 0) + ")"; }
static Tree parse(const string& s, int m) {
    Tree t(2 * m - 2, {-1, -1, -1}); int next = m; size_t p = 0;
    auto link = [&](int a, int b) { for (int x : {0, 1}) { int u = x ? b : a, v = x ? a : b; for (int& y : t[u]) if (y < 0) { y = v; break; } } };
    function<int()> go = [&]() { if (s[p] == '(') { p++; int a = go(); p++; int b = go(); p++; int v = next++; link(v, a); link(v, b); return v; } int x = 0; while (isdigit(s[p])) x = 10 * x + s[p++] - '0'; return x; };
    p = 1; int a = go(); p++; int b = go(); link(a, b); return t;
}
// move the part behind v (seen from p) to the edge x-y of the rest
static void regraft(Tree& t, int v, int p, int x, int y) { int o[2], c = 0; for (int w : t[p]) if (w != v) o[c++] = w; swapNb(t, o[0], p, o[1]); swapNb(t, o[1], p, o[0]); swapNb(t, x, y, p); swapNb(t, y, x, p); t[p] = {v, x, y}; }
static bool behind(const Tree& t, int m, int v, int p, int q) { if (v == q) return true; if (v < m) return false; for (int w : t[v]) if (w != p && behind(t, m, w, v, q)) return true; return false; }
static bool randomMove(Tree& t, int m, mt19937_64& g, bool leaf, bool near) {
    for (int tr = 0; tr < 60; tr++) {
        int v = g() % (leaf ? m : 2 * m - 2), p = t[v][g() % deg(m, v)]; if (p < m) continue;
        int x, y; if (near) { int o = t[p][g() % 3]; if (o == v || o < m) continue; x = o; y = t[o][g() % 3]; if (y == p) continue; } else { x = g() % (2 * m - 2); y = t[x][g() % deg(m, x)]; }
        if (x == p || y == p || behind(t, m, v, p, x) || behind(t, m, v, p, y)) continue;
        regraft(t, v, p, x, y); return true;
    }
    return false;
}
static bool isCherry(const Tree& t, int i, int j) { return t[i][0] == t[j][0]; }
static bool commonCherry(const Tree& a, const Tree& b, int m) { for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (isCherry(a, i, j) && isCherry(b, i, j)) return true; return false; }

struct Planes {                                       // the block states of A_k(T)
    int m = 0, k = 0, n = 0, vecs = 0; double total = 0; long states = 0;
    struct Chunk { int from, len; double w; }; vector<Chunk> chunks; vector<__m512i> a, b;   // [leaf * vecs + v]
    void build(const Tree& T, int m_, int k_, const vector<int>& size) {
        m = m_; k = k_; n = 0; for (int s : size) n += s;
        vector<vector<double>> X(n + 1, vector<double>(k + 1, 0)), Y = X; X[1][0] = 1;
        for (int d = 2; d <= n; d++) for (int j = 0; j <= k; j++) { X[d][j] = X[d - 1][j] + Y[d - 1][j]; Y[d][j] = j ? 2 * X[d - 1][j - 1] : 0; }
        vector<array<int, 3>> order; function<int(int, int)> go = [&](int v, int p) { if (v < m) return v; int c[2], z = 0; for (int w : T[v]) if (w != p) c[z++] = go(w, v); order.push_back({v, c[0], c[1]}); return v; };
        int top = go(T[0][0], 0); order.push_back({2 * m - 2, top, 0});
        map<double, vector<uint32_t>> group; vector<unsigned char> st(2 * m - 1); vector<vector<double>> pol(m + 1, vector<double>(k + 1, 0)); pol[0][0] = 1; total = 0; states = 0;
        function<void(int, bool, uint32_t)> rec = [&](int i, bool any, uint32_t code) {
            if (i == m) {
                int c = 0; for (auto& o : order) { unsigned char z = st[o[1]] & st[o[2]]; if (!z) z = 3, c++; st[o[0]] = z; }
                if (c <= k && pol[m][k - c] > 0) { double w = pol[m][k - c] * (any ? 2 : 1); group[w].push_back(code); total += w; states++; } return; }
            for (int s = 1; s <= 3; s++) {
                if (s == 2 && !any) continue;         // colours swapped: count once, weight 2
                const auto& q = s == 3 ? Y[size[i]] : X[size[i]]; bool nz = false;
                for (int j = 0; j <= k; j++) { double v = 0; for (int h = 0; h <= j; h++) v += pol[i][h] * q[j - h]; pol[i + 1][j] = v; nz |= v > 0; }
                if (nz) { st[i] = s; rec(i + 1, any || s == 1, code | (uint32_t)(s - 1) << 2 * i); }
            } };
        rec(0, false, 0);
        vecs = 0; for (auto& g : group) vecs += (g.second.size() + 511) / 512;
        __m512i ones = _mm512_set1_epi64(-1); a.assign((size_t)m * vecs, ones); b.assign((size_t)m * vecs, ones); chunks.clear();
        int at = 0; for (auto& g : group) {           // unused bits: all blocks *, cost 0 in every tree
            for (size_t z = 0; z < g.second.size(); z++) for (int i = 0; i < m; i++) { int s = (g.second[z] >> 2 * i & 3) + 1; auto* pa = (uint64_t*)&a[(size_t)i * vecs + at + z / 512] + z % 512 / 64; auto* pb = (uint64_t*)&b[(size_t)i * vecs + at + z / 512] + z % 512 / 64; if (!(s & 1)) *pa &= ~(1ull << z % 64); if (!(s & 2)) *pb &= ~(1ull << z % 64); }
            int l = (g.second.size() + 511) / 512; for (int f = 0; f < l; f += CH) chunks.push_back({at + f, min(CH, l - f), g.first}); at += l; }
    }
};
struct Program {                                      // joins on registers, then weighted counts of misses
    struct Join { int o, x, y; }; struct Miss { int z, x, y; }; vector<Join> joins; vector<Miss> miss; int regs = 0; vector<double> out;
    void run(const Planes& P) {
        static thread_local vector<__m512i> ra, rb; if ((int)ra.size() < regs * CH) ra.resize(regs * CH), rb.resize(regs * CH);
        out.assign(miss.size(), 0); __m512i zero = _mm512_setzero_si512();
        for (auto& c : P.chunks) {
            for (int i = 0; i < P.m; i++) for (int v = 0; v < c.len; v++) ra[i * CH + v] = P.a[(size_t)i * P.vecs + c.from + v], rb[i * CH + v] = P.b[(size_t)i * P.vecs + c.from + v];
            for (auto& j : joins) { __m512i *oa = &ra[j.o * CH], *ob = &rb[j.o * CH], *xa = &ra[j.x * CH], *xb = &rb[j.x * CH], *ya = &ra[j.y * CH], *yb = &rb[j.y * CH];
                for (int v = 0; v < c.len; v++) { __m512i p = _mm512_and_si512(xa[v], ya[v]), q = _mm512_and_si512(xb[v], yb[v]), e = _mm512_ternarylogic_epi64(p, q, zero, 0x03); oa[v] = _mm512_or_si512(p, e); ob[v] = _mm512_or_si512(q, e); } }
            // empty intersection gives {a,b}: with disjoint nonempty sets the union is always {a,b}
            for (size_t h = 0; h < miss.size(); h++) { auto& j = miss[h]; __m512i s = zero, *za = &ra[j.z * CH], *zb = &rb[j.z * CH], *xa = &ra[j.x * CH], *xb = &rb[j.x * CH], *ya = &ra[j.y * CH], *yb = &rb[j.y * CH];
                for (int v = 0; v < c.len; v++) { __m512i p = _mm512_and_si512(xa[v], ya[v]), q = _mm512_and_si512(xb[v], yb[v]), e = _mm512_ternarylogic_epi64(p, q, zero, 0x03); p = _mm512_or_si512(p, e); q = _mm512_or_si512(q, e); __m512i hit = _mm512_or_si512(_mm512_and_si512(p, za[v]), _mm512_and_si512(q, zb[v])); s = _mm512_add_epi64(s, _mm512_popcnt_epi64(_mm512_xor_si512(hit, _mm512_set1_epi64(-1)))); }
                out[h] += c.w * _mm512_reduce_add_epi64(s); }
        }
    }
};
// true places: for block i the splits of T - i (side without the lowest other block) with distance from the true place
typedef vector<vector<pair<Mask, int>>> Places;
static Places places(const Tree& T, int m, int R) {
    Places P(m); Mask all = (1u << m) - 1;
    for (int i = 0; i < m; i++) { Mask rest = all & ~(1u << i), ref = rest & -rest; auto norm = [&](Mask x) { return x & ref ? rest & ~x : x; }; int p = T[i][0]; bool first = true;
        function<void(int, int, int)> go = [&](int v, int q, int d) { P[i].push_back({norm(below(T, m, v, q)), d}); if (v >= m && d < R) for (int w : T[v]) if (w != q) go(w, v, d + 1); };
        for (int o : T[p]) if (o != i) { if (first) P[i].push_back({norm(below(T, m, o, p)), 0}); first = false; if (o >= m && R > 0) for (int w : T[o]) if (w != p) go(w, o, 1); } }
    return P;
}
struct Move { int v, p, x, y, d; double gain; };      // part v behind p goes to edge x-y; d = distance from true place or -1
// all = false: D1 moves only. all = true: every regrafting of S, distances where defined
static vector<Move> gains(const Tree& S, const Planes& P, const Places* pl, bool all, bool parts = true) {
    static thread_local Program G; G.joins.clear(); G.miss.clear(); int m = P.m, N = 2 * m - 2; G.regs = m; vector<Move> mv; vector<int> cur;
    static thread_local vector<int> reg; reg.assign(N * 3, -1); auto slot = [&](int v, int to) { for (int j = 0; j < 3; j++) if (S[v][j] == to) return 3 * v + j; abort(); };
    function<int(int, int)> msg = [&](int v, int to) -> int { if (v < m) return v; int& r = reg[slot(v, to)]; if (r >= 0) return r; int c[2], z = 0; for (int w : S[v]) if (w != to) c[z++] = msg(w, v); int o = G.regs++; G.joins.push_back({o, c[0], c[1]}); return reg[slot(v, to)] = o; };
    Mask full = (1u << m) - 1;
    for (int v = 0; v < (all && parts ? N : m); v++) for (int j = 0; j < deg(m, v); j++) {
        int p = S[v][j]; if (p < m) continue; int o[2], c = 0; for (int w : S[p]) if (w != v) o[c++] = w; int zr = -1, base = -1;
        Mask rest = v < m ? full & ~(1u << v) : 0, ref = rest & -rest;
        function<Mask(int, int, function<int()>)> go = [&](int y, int x, function<int()> up) -> Mask {   // edge x-y, up() = message of x's side without v
            int have = -1; auto upc = [&]() { return have >= 0 ? have : have = up(); }; Mask b = 0;
            if (y >= m) { int w[2], z = 0; for (int q : S[y]) if (q != x) w[z++] = q; for (int h = 0; h < 2; h++) b |= go(w[h], y, [&, h]() { int u = upc(), s = msg(w[1 - h], y), r = G.regs++; G.joins.push_back({r, u, s}); return r; }); } else b = 1u << y;
            if (x == p) return b; int d = -1;
            if (v < m && pl) { Mask q = b & ref ? rest & ~b : b; for (auto& e : (*pl)[v]) if (e.first == q) d = e.second; }
            if (d >= 0 || all) { if (zr < 0) { zr = msg(v, p); base = G.miss.size(); G.miss.push_back({zr, msg(o[0], p), msg(o[1], p)}); } int u = upc(); G.miss.push_back({zr, u, msg(y, x)}); mv.push_back({v, p, x, y, d, 0}); cur.push_back(base); }
            return b; };
        for (int h = 0; h < 2; h++) go(o[h], p, [&, h]() { return msg(o[1 - h], p); });
    }
    G.run(P); size_t at = 0;
    for (size_t h = 0; h < mv.size(); h++) { if (h == 0 || cur[h] != cur[h - 1]) at++; mv[h].gain = G.out[cur[h]] - G.out[at + h]; }
    return mv;
}
static double best(const Tree& S, const Planes& P, const Places& pl, int R) { double g = -1e300; for (auto& x : gains(S, P, &pl, R >= 100, R > 100)) g = max(g, x.gain); return g * P.n / P.total; }
static Tree randomTree(int m, mt19937_64& g, int style) {
    Tree t(2 * m - 2, {-1, -1, -1}); vector<int> p(m); for (int i = 0; i < m; i++) p[i] = i; shuffle(p.begin(), p.end(), g); t[p[0]][0] = p[1]; t[p[1]][0] = p[0]; int last = p[1];
    for (int i = 2; i < m; i++) { int c = m + i - 2, x, y; if (style == 0 && g() % 5) x = last, y = t[x][0]; else do { x = g() % (2 * m - 2); y = t[x][0]; if (y >= 0) y = t[x][g() % deg(m, x)]; } while (y < 0); swapNb(t, x, y, c); swapNb(t, y, x, c); t[c] = {x, y, p[i]}; t[p[i]][0] = c; last = p[i]; }
    return t;
}
static void swapLeaves(Tree& t, int i, int j) { int a = t[i][0], b = t[j][0]; if (a == b) return; swapNb(t, a, i, j); swapNb(t, b, j, i); swap(t[i][0], t[j][0]); }
// start for S: random / few regraftings of T / T with leaves of distant cherries exchanged into ((a,d),(b,c)) + few regraftings
static Tree startS(const Tree& T, int m, mt19937_64& g) {
    int z = g() % 4; if (z == 0) return randomTree(m, g, g() % 2); Tree S = T;
    if (z >= 2) { vector<pair<int, int>> c; for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (isCherry(T, i, j)) c.push_back({i, j}); shuffle(c.begin(), c.end(), g);
        for (size_t h = 0; h + 1 < c.size() && (h == 0 || g() % 2); h += 2) { auto [a, b] = c[h]; auto [d, e] = c[h + 1]; swapLeaves(S, b, e); if (g() % 2) { int p = S[a][0], x = -1, y = S[d][0]; for (int w : S[p]) if (w != a && w != e) x = w; if (x != y && x >= 0 && y >= m) { int q = -1; for (int w : S[y]) if (w != d && w != b) q = w; if (q != p && q != x) { int v = y; /* bring the two new cherries together */ int s = q; if (!behind(S, m, v, s, p) && s >= m) { regraft(S, v, s, p, x); } } } } } }
    for (int r = g() % (z == 1 ? m : 4); r > 0; r--) randomMove(S, m, g, g() % 2, g() % 3 == 0);
    return S;
}
struct Pair { int k; vector<int> size; Tree T, S; };
// insert a new block (its label becomes m) at a random edge
static void insertBlock(Tree& t, int m, int x, int y) {
    Tree u(2 * m, {-1, -1, -1}); auto id = [&](int v) { return v < 0 ? v : v < m ? v : v + 1; };      // leaves 0..m, inner m+1..2m-1
    for (int v = 0; v < 2 * m - 2; v++) for (int j = 0; j < 3; j++) u[id(v)][j] = id(t[v][j]);
    x = id(x); y = id(y); int c = 2 * m - 1; swapNb(u, x, y, c); swapNb(u, y, x, c); u[c] = {x, y, m}; u[m][0] = c; t = u;
}
static bool growTo(Pair& q, int K, int M, int maxSize, mt19937_64& g) {
    int n = 0; for (int s : q.size) n += s; int left = 3 * K + 3 - n; q.k = K;
    for (int guard = 0; left > 0 && guard < 500; guard++) {
        int m = q.size.size(), s = min<int>(left, 1 + (g() % 4 > 0)); if (m < M && g() % 3) {
            int x = g() % (2 * m - 2), y = q.T[x][g() % deg(m, x)], x2, y2;
            if (g() % 2 || x >= m) { x2 = g() % (2 * m - 2); y2 = q.S[x2][g() % deg(m, x2)]; } else { int b = x; x2 = b; y2 = q.S[b][0]; int d = g() % (m); if (d == b) continue; if (g() % 2) x2 = d, y2 = q.S[d][0]; }
            insertBlock(q.T, m, x, y); insertBlock(q.S, m, x2, y2); q.size.push_back(s); left -= s;
        } else { int i = g() % m; if (q.size[i] < maxSize) q.size[i]++, left--; }
    }
    return left == 0;
}
int main(int argc, char** argv) {
    string mode = argv[1], line;
    if (mode == "eval") { while (getline(cin, line)) { stringstream ss(line); int k; string z, t, s; if (!(ss >> k >> z >> t >> s)) continue; vector<int> size; stringstream q(z); string x; while (getline(q, x, ',')) size.push_back(stoi(x)); int m = size.size(); Tree T = parse(t, m), S = parse(s, m); Planes P; P.build(T, m, k, size); Places pl = places(T, m, 99);
            map<int, double> by; double block = -1e300, any = -1e300; string how; for (auto& g : gains(S, P, &pl, true)) { if (g.d >= 0) { auto it = by.emplace(g.d, -1e300).first; it->second = max(it->second, g.gain); } if (g.v < m) block = max(block, g.gain); if (g.gain > any) { any = g.gain; Tree u = S; regraft(u, g.v, g.p, g.x, g.y); how = text(u, m); } }
            printf("k=%d n=%d m=%d |A_k|=%.0f states=%ld by distance:", k, P.n, m, P.total, P.states); for (auto& b : by) printf(" %d:%.0f", b.first, b.second); printf(" | one block anywhere %.0f | any regrafting %.0f -> %s%s\n", block, any, how.c_str(), commonCherry(T, S, m) ? "  (common cherry!)" : ""); } return 0; }
    bool grow = mode == "grow", joint = mode == "joint" || grow; int a = grow ? 4 : joint ? 5 : 2; double seconds = atof(argv[a]); long seed = atol(argv[a + 1]); int R = argc > a + 2 ? atoi(argv[a + 2]) : 1, maxSize = argc > a + 3 ? atoi(argv[a + 3]) : 99;
    struct Job { int k; vector<int> size; string T; }; vector<Job> jobs;
    vector<Pair> seeds;
    if (grow) while (getline(cin, line)) { stringstream ss(line); Pair q; string z, t, s2, x; if (!(ss >> q.k >> z >> t >> s2)) continue; stringstream w(z); while (getline(w, x, ',')) q.size.push_back(stoi(x)); q.T = parse(t, q.size.size()); q.S = parse(s2, q.size.size()); seeds.push_back(q); }
    if (joint) jobs.assign(omp_get_max_threads(), {atoi(argv[grow ? 2 : 3]), {}, ""}); else while (getline(cin, line)) { stringstream ss(line); Job j; string z, x; ss >> j.k >> z >> j.T; stringstream q(z); while (getline(q, x, ',')) j.size.push_back(stoi(x)); jobs.push_back(j); }
    #pragma omp parallel for schedule(dynamic, 1)
    for (size_t jb = 0; jb < jobs.size(); jb++) {
        Job J = jobs[jb]; mt19937_64 g(seed * 1000003 + jb); int m = grow ? 0 : joint ? atoi(argv[2]) : J.size.size(), n = grow ? 3 * J.k + 3 : joint ? atoi(argv[4]) : 0; auto t0 = chrono::steady_clock::now(); auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
        auto unif = [&]() { return (g() >> 11) * 0x1p-53; }; Tree T = joint ? Tree() : parse(J.T, m); vector<int> size = J.size; Planes P; Places pl; if (!joint) P.build(T, m, J.k, size), pl = places(T, m, min(R, 99));
        double low = 1e9, shown = 1e9; string lowText; long evals = 0, found = 0, runs = 0; double buildTime = 0; bool hot = false; vector<double> ends;
        while (el() < seconds) {
            Tree S;
            if (grow) {                                // best of 12 lengthened pairs
                double top = 1e9;
                int now = 0; for (int x : seeds[0].size) now += x;
                for (int h = 0; h < (now == n ? 1 : 12); h++) {     // without growth: just another run from a seed
                    hot = now == n;
                    Pair q = seeds[g() % seeds.size()]; if (!growTo(q, J.k, atoi(argv[3]), maxSize, g)) continue;
                    int l = q.size.size(); if (commonCherry(q.T, q.S, l)) continue;
                    static thread_local Planes Q; Q.build(q.T, l, J.k, q.size); Places z = places(q.T, l, min(R, 99)); double v = best(q.S, Q, z, R);
                    if (v < top) { top = v; T = q.T; S = q.S; size = q.size; m = l; swap(P, Q); pl = z; }
                }
                if (top > 1e8) continue;
            }
            else if (joint) { T = randomTree(m, g, g() % 2); size.assign(m, 1); int left = n - m; for (int i = 0; i < m && left > 0; i++) if (g() % 8) size[i]++, left--; for (int guard = 0; left > 0; guard++) { int i = g() % m; if (size[i] < maxSize) size[i]++, left--; } P.build(T, m, J.k, size); pl = places(T, m, min(R, 99)); }
            if (!grow) S = startS(T, m, g);
            if (commonCherry(T, S, m)) continue; runs++; double v = best(S, P, pl, R), temp = grow ? hot ? 0.08 : 0.01 : 0.25; evals++; int idle = 0; double top = v;
            while (idle < 60 * m && el() < seconds) {
                Tree S2 = S, T2 = T; vector<int> z2 = size; int w = g() % 20; if (w >= 18 && buildTime > 0.4 * el()) w = g() % 18; bool changed = false;   // rebuilding is expensive for many blocks
                if (!joint || w < 18) { if (w < 13) randomMove(S2, m, g, g() % 2, g() % 2); else if (w < 15) swapLeaves(S2, g() % m, g() % m); else { randomMove(S2, m, g, true, false); randomMove(S2, m, g, true, false); } }
                else if (w < 19) changed = randomMove(T2, m, g, g() % 2, g() % 2);
                else { int i = g() % m, j = g() % m; if (i == j) continue; if (g() % 2) swap(z2[i], z2[j]); else if (z2[i] > 1 && z2[j] < maxSize) z2[i]--, z2[j]++; changed = z2 != size; if (!changed) continue; }
                if (commonCherry(T2, S2, m)) { idle++; continue; }
                static thread_local Planes Q; Places pq; double u; if (changed) { double b0 = el(); Q.build(T2, m, J.k, z2); buildTime += el() - b0; pq = places(T2, m, min(R, 99)); u = best(S2, Q, pq, R); } else u = best(S2, P, pl, R);
                evals++; temp = max(1e-4, temp * 0.997); if (u <= v || unif() < exp((v - u) / temp)) { S = S2; v = u; if (changed) { T = T2; size = z2; swap(P, Q); pl = pq; } }
                if (v < top - 1e-9) top = v, idle = 0; else idle++;
                if (v < low - 1e-9) { low = v; lowText = ""; for (int s : size) lowText += (lowText.empty() ? "" : ",") + to_string(s); lowText = to_string(J.k) + " " + lowText + " " + text(T, m) + " " + text(S, m); }
                if (v <= 1e-12) {
                    if (v < shown - 1e-9)
                    #pragma omp critical
                    { shown = v; string z; for (int s : size) z += (z.empty() ? "" : ",") + to_string(s); printf("FOUND %.5f %d %s %s %s\n", v, J.k, z.c_str(), text(T, m).c_str(), text(S, m).c_str()); fflush(stdout); }
                    found++; break; }
            }
            ends.push_back(top);
        }
        sort(ends.begin(), ends.end()); int same = 0; for (double e : ends) same += e < low + 1e-9;
        #pragma omp critical
        { printf("low %.5f reached %d/%ld evals %ld found %ld states %ld  %s\n", low, same, runs, evals, found, P.states, lowText.c_str()); fflush(stdout); }
    }
}
