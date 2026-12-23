// Search for pairs (T, S) with many blocks on which a regrafting rule fails; frontier method of frontier.py in floating point.
// Blocks are added one by one; for every state of the messages on the edges between added and missing blocks
// (in T and in S) the polynomials sum z^t and sum s z^t are kept up to z^k. Findings are recounted exactly by frontier.py.
//
//   chain_search grow K_TO TRIES ROUNDS SEED RADIUS [MAXWIDTH [new]] < pairs "k sizes T S"
//       (with "new" every step adds at least one block)
//       k -> k+1 (three more leaves) with TRIES random extensions, then ROUNDS * TRIES mutations at fixed k, pool of 6
//   chain_search eval RADIUS < pairs
// RADIUS 0,1,..,99: one block to a split common to S - B and T - B at that distance from its true place at most;
// 100: one block to any place; 101: any regrafting (claim D). Value: best gain * n / |A_k(T)|; <= 0 refutes the rule.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
typedef uint64_t Mask;
typedef vector<array<int, 3>> Tree;                   // leaves 0..m-1, inner m..2m-3
static const int KM = 48;
static int maxWidth = 12; static bool force = false;
static int deg(int m, int v) { return v < m ? 1 : 3; }
static void sub(Tree& t, int x, int a, int b) { for (int& y : t[x]) if (y == a) { y = b; return; } abort(); }
static string text(const Tree& t, int m, int v, int p) { if (v < m) return to_string(v); string s; for (int w : t[v]) if (w != p) s += (s.empty() ? "(" : ",") + text(t, m, w, v); return s + ")"; }
static string text(const Tree& t, int m) { return "(0," + text(t, m, t[0][0], 0) + ")"; }
static Tree parse(const string& s, int m) {
    Tree t(2 * m - 2, {-1, -1, -1}); int next = m; size_t p = 1;
    auto half = [&](int u, int v) { for (int& y : t[u]) if (y < 0) { y = v; return; } };
    function<int()> go = [&]() { if (s[p] == '(') { p++; int a = go(); p++; int b = go(); p++; int v = next++; half(v, a); half(a, v); half(v, b); half(b, v); return v; } int x = 0; while (isdigit(s[p])) x = 10 * x + s[p++] - '0'; return x; };
    int a = go(); p++; int b = go(); half(a, b); half(b, a); return t;
}
static void regraft(Tree& t, int v, int p, int x, int y) { int o[2], c = 0; for (int w : t[p]) if (w != v) o[c++] = w; sub(t, o[0], p, o[1]); sub(t, o[1], p, o[0]); sub(t, x, y, p); sub(t, y, x, p); t[p] = {v, x, y}; }
static Mask side(const Tree& t, int m, int v, int p) { if (v < m) return Mask(1) << v; Mask r = 0; for (int w : t[v]) if (w != p) r |= side(t, m, w, v); return r; }

struct Blocks { vector<array<vector<double>, 2>> f; };
static const array<vector<double>, 2>& block(int d) {
    static const vector<array<vector<double>, 2>> tab = [] { vector<array<vector<double>, 2>> t(200); vector<double> x(KM, 0), y(KM, 0); x[0] = 1; t[1] = {x, y};
        for (int d = 2; d < 200; d++) { vector<double> a(KM), b(KM, 0); for (int j = 0; j < KM; j++) a[j] = x[j] + y[j]; for (int j = 1; j < KM; j++) b[j] = 2 * x[j - 1]; x = a; y = b; t[d] = {x, y}; } return t; }();
    return tab[d];
}
// scaled by 2^-n: |A_k| and sum of l(x,S) minus changes inside blocks
static pair<double, double> count(const Tree& T, const Tree& S, const vector<int>& size, int k, int limit) {
    int m = size.size(); const Tree* tr[2] = {&T, &S};
    // greedy order with small frontier
    static thread_local vector<Mask> ms[2]; for (int h = 0; h < 2; h++) { ms[h].clear(); const Tree& t = *tr[h]; function<Mask(int, int)> go = [&](int v, int p) { Mask r = 0; if (v < m) r = Mask(1) << v; else for (int w : t[v]) if (w != p) r |= go(w, v); ms[h].push_back(r); return r; }; go(t[0][0], 0); size_t z = ms[h].size(); Mask all = m == 64 ? ~Mask(0) : (Mask(1) << m) - 1; for (size_t i = 0; i < z; i++) ms[h].push_back(all & ~ms[h][i]); sort(ms[h].begin(), ms[h].end(), [](Mask a, Mask b) { return __builtin_popcountll(a) > __builtin_popcountll(b); }); }
    auto width = [&](Mask have) { int w = 0; for (int h = 0; h < 2; h++) { Mask seen = 0; for (Mask x : ms[h]) if (!(x & ~have) && !(x & seen)) { seen |= x; w++; if (seen == have) break; } } return w; };
    vector<int> order; Mask have = 0; while ((int)order.size() < m) { int bi = -1, bw = 1 << 20; for (int i = 0; i < m; i++) if (!(have >> i & 1)) { int w = width(have | Mask(1) << i); if (w < bw) bw = w, bi = i; } order.push_back(bi); have |= Mask(1) << bi; }
    struct Join { int h, a, b, c; }; struct Step { int i, own; vector<Join> j; vector<int> alive; };
    static thread_local vector<int> open[2]; for (int h = 0; h < 2; h++) open[h].assign((2 * m - 2) * 3, -1);
    auto slot = [&](int h, int v, int to) -> int& { const auto& a = (*tr[h])[v]; return open[h][3 * v + (a[0] == to ? 0 : a[1] == to ? 1 : 2)]; };
    int slots = 0; vector<Step> steps; vector<char> live(8 * m, 0);
    for (int i : order) {
        Step st; st.i = i; st.own = slots++; 
        for (int h = 0; h < 2; h++) { const Tree& t = *tr[h]; int v = i, to = t[i][0], cur = st.own; bool closed = false;
            while (true) {
                int& back = slot(h, to, v); if (back >= 0) { st.j.push_back({h, cur, back, -1}); back = -1; closed = true; break; }
                if (to < m) break; int hit = -1, rest = -1; for (int w : t[to]) if (w != v) { if (hit < 0 && slot(h, w, to) >= 0) hit = w; else rest = w; }
                if (hit < 0) break; int& o = slot(h, hit, to); st.j.push_back({h, cur, o, slots}); o = -1; cur = slots++; v = to; to = rest; }
            if (!closed) slot(h, v, to) = cur; }
        fill(live.begin(), live.end(), 0); for (int h = 0; h < 2; h++) for (int x : open[h]) if (x >= 0) live[x] = 1;
        for (int x = 0; x < slots; x++) if (live[x]) st.alive.push_back(x);
        steps.push_back(st);
    }
    int K = k + 1; static thread_local vector<double> data, next; static thread_local vector<uint32_t> keys, nkeys; static thread_local vector<int> index; vector<int> names; data.assign(2 * K, 0); data[0] = 1; keys.assign(1, 0); vector<unsigned char> reg(slots + 1);
    for (auto& st : steps) {
        int w = st.alive.size(); if (w > limit) return {-1, 0}; /* pair too entangled */ if (index.size() < size_t(1) << 2 * w) index.assign(size_t(1) << 2 * w, -1); nkeys.clear(); next.clear(); const auto& f = block(size[st.i]); double sc = exp2(-size[st.i]); vector<double> p(2 * K);
        for (size_t e = 0; e < keys.size(); e++) { const double* q = &data[e * 2 * K];
            for (int s = 1; s <= 3; s++) { const auto& g = f[s == 3]; if (s == 3 && size[st.i] == 1) continue;
                for (size_t x = 0; x < names.size(); x++) reg[names[x]] = keys[e] >> 2 * x & 3;
                reg[st.own] = s; int ct = 0, cs = 0; for (auto& j : st.j) { int r = reg[j.a] & reg[j.b]; if (!r) r = 3, (j.h ? cs : ct)++; if (j.c >= 0) reg[j.c] = r; }
                uint32_t key = 0, alt = 0; for (int x = 0; x < w; x++) { uint32_t r = reg[st.alive[x]]; key |= r << 2 * x; alt |= (r == 3 ? 3 : 3 - r) << 2 * x; } key = min(key, alt);
                if (index[key] < 0) { index[key] = nkeys.size(); nkeys.push_back(key); next.resize(next.size() + 2 * K, 0); } double* o = &next[(size_t)index[key] * 2 * K];
                for (int j = 0; j + ct <= k; j++) if (g[j]) { double c = g[j] * sc; int l = K - j - ct; double *a = o + j + ct, *b = o + K + j + ct; const double *x = q, *y = q + K; for (int h = 0; h < l; h++) a[h] += c * x[h], b[h] += c * (y[h] + cs * x[h]); } } }
        for (uint32_t x : nkeys) index[x] = -1; swap(keys, nkeys); swap(data, next); names = st.alive;
    }
    return {data[k], data[K + k]};
}
struct Pair { int k = 0; vector<int> size; Tree T, S; double v = 1e9; };
struct Move { int v, p, x, y, d; uint64_t key; };     // key: part and target, only blocks 0..11, to recognise similar moves
static vector<Move> moves(const Pair& q, int R) {
    vector<Move> out; int m = q.size.size(); const Tree& S = q.S; Mask all = m == 64 ? ~Mask(0) : (Mask(1) << m) - 1;
    for (int v = 0; v < (R > 100 ? 2 * m - 2 : m); v++) for (int j = 0; j < deg(m, v); j++) { int p = S[v][j]; if (p < m) continue; map<Mask, int> dist; Mask rest = v < m ? all & ~(Mask(1) << v) : 0; auto norm = [&](Mask x) { x &= rest; return min(x, rest & ~x); };
        if (v < m) { int P = q.T[v][0]; vector<pair<int, int>> fr; for (int w : q.T[P]) if (w != v) dist[norm(side(q.T, m, w, P))] = 0, fr.push_back({w, P}); for (int d = 1; d <= min(R, 99) && !fr.empty(); d++) { vector<pair<int, int>> nx; for (auto [a, b] : fr) if (a >= m) for (int w : q.T[a]) if (w != b) nx.push_back({w, a}), dist.emplace(norm(side(q.T, m, w, a)), d); fr = nx; } }
        function<void(int, int)> go = [&](int y, int x) { int d = -1; if (v < m) { auto it = dist.find(norm(side(S, m, y, x))); if (it != dist.end()) d = it->second; } if (x != p && (R >= 100 || d >= 0)) out.push_back({v, p, x, y, d, (side(S, m, v, p) & 4095) << 12 | (side(S, m, y, x) & 4095)}); if (y >= m) for (int w : S[y]) if (w != x) go(w, y); };
        for (int w : S[p]) if (w != v) go(w, p); }
    return out;
}
// stops as soon as the value exceeds stop; moves that stopped earlier pairs are tried first
static double value(const Pair& q, int R, double stop, mt19937_64& g) {
    int m = q.size.size(), n = 0; for (int s : q.size) n += s; for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (q.T[i][0] == q.T[j][0] && q.S[i][0] == q.S[j][0]) return 1e9;
    auto mv = moves(q, R); shuffle(mv.begin(), mv.end(), g);
    static thread_local map<uint64_t, double> hits;       // moves that settled earlier pairs come first
    { vector<pair<double, int>> o; for (size_t i = 0; i < mv.size(); i++) { auto it = hits.find(mv[i].key); o.push_back({it == hits.end() ? 0 : -it->second, (int)i}); } sort(o.begin(), o.end()); vector<Move> z; for (auto& x : o) z.push_back(mv[x.second]); mv = z; for (auto& h : hits) h.second *= 0.98; }
    auto [A, base] = count(q.T, q.S, q.size, q.k, maxWidth); if (A < 0) return 1e9; double top = -1e9;
    for (auto& x : mv) { Tree s = q.S; regraft(s, x.v, x.p, x.x, x.y); auto [a, b] = count(q.T, s, q.size, q.k, 13); if (a < 0) return 1e9; top = max(top, (base - b) / A * n); if (top > stop) { hits[x.key] += 1; return top; } }
    return top;
}
static void insertBlock(Tree& t, int m, int x, int y) { Tree u(2 * m, {-1, -1, -1}); auto id = [&](int v) { return v < 0 ? v : v < m ? v : v + 1; }; for (int v = 0; v < 2 * m - 2; v++) for (int j = 0; j < 3; j++) u[id(v)][j] = id(t[v][j]); x = id(x); y = id(y); int c = 2 * m - 1; sub(u, x, y, c); sub(u, y, x, c); u[c] = {x, y, m}; u[m][0] = c; t = u; }
static bool nearMove(Tree& t, int m, mt19937_64& g) {   // regraft a random part by one or two nodes, or anywhere
    for (int tr = 0; tr < 40; tr++) { int v = g() % 3 ? g() % m : g() % (2 * m - 2), p = t[v][g() % deg(m, v)]; if (p < m) continue; int x = t[p][g() % 3], from = p; if (x == v || x < m) continue; if (g() % 2) { int z = t[x][g() % 3]; if (z != p && z >= m) from = x, x = z; } int y = t[x][g() % 3]; if (y == from || y == p) continue; regraft(t, v, p, x, y); return true; } return false; }
static void leafSwap(Tree& t, int i, int j) { int a = t[i][0], b = t[j][0]; if (a == b) return; sub(t, a, i, j); sub(t, b, j, i); swap(t[i][0], t[j][0]); }
static Pair extend(Pair q, mt19937_64& g) {
    q.k++; int left = 3; while (left) { int m = q.size.size(), z = 1 + g() % left; if (((force && left == 3) || g() % 5 < 3) && m < 40) { int b = g() % m; auto pick = [&](const Tree& t) { int p = t[b][0]; if (g() % 3 == 0) return make_pair(b, p); int w; do w = t[p][g() % 3]; while (w == b); return make_pair(p, w); }; auto e = pick(q.T), f = pick(q.S); insertBlock(q.T, m, e.first, e.second); insertBlock(q.S, m, f.first, f.second); q.size.push_back(z); } else q.size[g() % m] += z; left -= z; }
    if (g() % 3 == 0) nearMove(q.S, q.size.size(), g); return q;
}
static Pair mutate(Pair q, mt19937_64& g) {
    int m = q.size.size(); for (int r = 1 + g() % 2; r > 0; r--) { int w = g() % 10; if (w < 4) nearMove(q.S, m, g); else if (w < 5) nearMove(q.T, m, g); else if (w < 6) leafSwap(q.S, g() % m, g() % m); else if (w < 9) { int i = g() % m, j = g() % m; if (g() % 2) swap(q.size[i], q.size[j]); else if (i != j && q.size[i] > 1) q.size[i]--, q.size[j]++; } else { int i = g() % m; Tree a = q.S; if (nearMove(a, m, g)) q.S = a; leafSwap(q.T, i, g() % m); } } return q; }
static string show(const Pair& q) { string z; for (int s : q.size) z += (z.empty() ? "" : ",") + to_string(s); int m = q.size.size(); return to_string(q.k) + " " + z + " " + text(q.T, m) + " " + text(q.S, m); }
int main(int argc, char** argv) {
    vector<Pair> pool; string line; while (getline(cin, line)) { stringstream ss(line); Pair q; string z, t, s, x; if (!(ss >> q.k >> z >> t >> s)) continue; stringstream w(z); while (getline(w, x, ',')) q.size.push_back(stoi(x)); q.T = parse(t, q.size.size()); q.S = parse(s, q.size.size()); pool.push_back(q); }
    block(2);
    if (string(argv[1]) == "eval") { int R = atoi(argv[2]); mt19937_64 g(1); for (auto& q : pool) printf("%.6f  %s\n", value(q, R, 1e9, g), show(q).c_str()); return 0; }
    maxWidth = argc > 7 ? atoi(argv[7]) : 8; force = argc > 8; int K = atoi(argv[2]), tries = atoi(argv[3]), rounds = atoi(argv[4]), seed = atoi(argv[5]), R = atoi(argv[6]);
    for (int k = pool[0].k + 1; k <= K; k++) {
        vector<Pair> old = pool; pool.clear(); double t0 = omp_get_wtime();
        for (int r = 0; r <= rounds; r++) {
            #pragma omp parallel
            { mt19937_64 g(seed * 1000003ull + k * 10007 + r * 101 + omp_get_thread_num());
              #pragma omp for schedule(dynamic, 1)
              for (int i = 0; i < tries; i++) {
                Pair q; double stop;
                #pragma omp critical
                { q = r == 0 ? old[g() % old.size()] : pool[g() % pool.size()]; stop = pool.size() < 6 ? 1e8 : pool.back().v; }
                q = r == 0 ? extend(q, g) : mutate(q, g); q.v = value(q, R, stop, g);
                if (q.v < stop) {
                    #pragma omp critical
                    { bool dup = false; for (auto& x : pool) dup |= fabs(x.v - q.v) < 1e-9; if (!dup) { pool.push_back(q); sort(pool.begin(), pool.end(), [](const Pair& a, const Pair& b) { return a.v < b.v; }); if (pool.size() > 6) pool.pop_back(); } }
                } } }
        }
        if (pool.empty()) { puts("no admissible pair"); return 1; }
        printf("%s value %.6f m=%zu R=%d  %.0f s\n", show(pool[0]).c_str(), pool[0].v, pool[0].size.size(), R, omp_get_wtime() - t0); fflush(stdout);
    }
}
