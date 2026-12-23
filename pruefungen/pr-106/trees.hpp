// Independent review of pull request 106.  Shares no code with kleine-k/.
// Trees, shapes, scores of all characters (Sankoff's two-cost recursion on blocks of bits).
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using std::string; using std::vector; using std::pair; using i64 = int64_t; using i128 = __int128; using u32 = uint32_t;
[[noreturn]] inline void fail(const string& s) { fprintf(stderr, "FAIL: %s\n", s.c_str()); exit(2); }

struct Tree {                       // unrooted; vertices 0..n-1 are the leaves
    int n = 0; vector<vector<int>> nb;
    void link(int a, int b) { nb[a].push_back(b); nb[b].push_back(a); }
    void unlink(int a, int b) { auto e = [&](int p, int q) { nb[p].erase(std::find(nb[p].begin(), nb[p].end(), q)); }; e(a, b); e(b, a); }
};
inline void check_tree(const Tree& T) {
    if ((int)T.nb.size() != 2 * T.n - 2) fail("vertex count");
    size_t deg = 0; for (int v = 0; v < (int)T.nb.size(); v++) { if (T.nb[v].size() != (v < T.n ? 1u : 3u)) fail("degree"); deg += T.nb[v].size(); }
    if (deg != 2 * T.nb.size() - 2) fail("edge count");
    vector<int> st{0}; vector<char> seen(T.nb.size()); seen[0] = 1; size_t c = 0;
    while (!st.empty()) { int v = st.back(); st.pop_back(); c++; for (int u : T.nb[v]) if (!seen[u]) seen[u] = 1, st.push_back(u); }
    if (c != T.nb.size()) fail("not connected");
}
// nested brackets, two branches at every bracket; the outermost pair is an edge
inline Tree parse(const string& s) {
    Tree T; size_t p = 0; int leaves = 0; for (size_t i = 0; i < s.size(); i++) if (isdigit(s[i]) && (i == 0 || !isdigit(s[i - 1]))) leaves++;
    T.n = leaves; T.nb.resize(2 * leaves - 2); int next = leaves; vector<char> used(leaves);
    auto want = [&](char c) { if (p >= s.size() || s[p] != c) fail("syntax: " + s); p++; };
    auto rec = [&](auto&& self) -> int {
        if (p < s.size() && isdigit(s[p])) { int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + s[p++] - '0'; if (v >= leaves || used[v]) fail("leaf name"); used[v] = 1; return v; }
        want('('); int a = self(self); want(','); int b = self(self); want(')');
        if (next >= 2 * leaves - 2) fail("too many vertices"); int v = next++; T.link(v, a); T.link(v, b); return v;
    };
    want('('); int a = rec(rec); want(','); int b = rec(rec); want(')'); if (p != s.size()) fail("trailing text"); T.link(a, b); check_tree(T); return T;
}

// canonical layout, rooted at the centroid (a vertex, or the edge that halves the leaves)
struct Node { string code; int size; vector<Node> ch; };
inline Node below(const Tree& T, int v, int from) {
    Node r; if (v < T.n) { r.code = "."; r.size = 1; return r; }
    r.size = 0; for (int u : T.nb[v]) if (u != from) { r.ch.push_back(below(T, u, v)); r.size += r.ch.back().size; }
    std::sort(r.ch.begin(), r.ch.end(), [](const Node& a, const Node& b) { return a.size != b.size ? a.size > b.size : a.code < b.code; });
    r.code = "("; for (auto& c : r.ch) r.code += c.code; r.code += ")"; return r;
}
inline Node layout(const Tree& T) {
    for (int v = T.n; v < (int)T.nb.size(); v++) { Node r = below(T, v, -1); if (2 * r.ch[0].size < T.n) return r; }
    for (int v = T.n; v < (int)T.nb.size(); v++) for (int u : T.nb[v]) if (u > v) {
        Node a = below(T, v, u), b = below(T, u, v); if (a.size != b.size) continue;
        if (b.code < a.code) std::swap(a, b);
        Node r; r.size = T.n; r.code = "[" + a.code + b.code + "]"; r.ch = {a, b}; return r;
    }
    fail("no centroid");
}
// all shapes with n leaves: attach a leaf to every edge of every shape with n-1 leaves
inline std::map<string, Tree> all_shapes(int n) {
    Tree T3; T3.n = 3; T3.nb.resize(4); for (int i = 0; i < 3; i++) T3.link(3, i);
    std::map<string, Tree> cur; cur[layout(T3).code] = T3;
    for (int m = 4; m <= n; m++) {
        std::map<string, Tree> nxt;
        for (auto& [c, T] : cur) for (int v = 0; v < (int)T.nb.size(); v++) for (int u : T.nb[v]) if (u > v) {
            Tree S; S.n = m; S.nb.resize(2 * m - 2); auto f = [&](int a) { return a < m - 1 ? a : a + 1; };
            for (int a = 0; a < (int)T.nb.size(); a++) for (int b : T.nb[a]) if (b > a && !(a == v && b == u)) S.link(f(a), f(b));
            int w = 2 * m - 3; S.link(w, f(v)); S.link(w, f(u)); S.link(w, m - 1);
            string code = layout(S).code; if (!nxt.count(code)) { check_tree(S); nxt[code] = S; }
        }
        cur.swap(nxt);
    }
    return cur;
}

// scores: leaves are numbered along the layout, so a subtree is a block of consecutive bits.
// c0, c1: least cost of the block, seen through the edge above it, if the far end of that edge has colour 0 / 1
// (so they differ by at most 1).  entry = 4*min(c0,c1) + 1 + sign(c0-c1).
inline uint8_t enc(int c0, int c1) { if (abs(c0 - c1) > 1) fail("cost gap"); return 4 * std::min(c0, c1) + 1 + (c0 > c1) - (c0 < c1); }
inline void dec(uint8_t e, int& c0, int& c1) { int m = e / 4, s = e % 4 - 1; c0 = m + (s > 0); c1 = m + (s < 0); }
struct Comb { uint8_t t[128][128]; Comb() { for (int a = 0; a < 128; a++) for (int b = 0; b < 128; b++) { t[a][b] = 255; if (a % 4 == 3 || b % 4 == 3 || a / 4 + b / 4 > 28) continue;
    int a0, a1, b0, b1; dec(a, a0, a1); dec(b, b0, b1); int c0 = a0 + b0, c1 = a1 + b1; t[a][b] = enc(std::min(c0, c1 + 1), std::min(c1, c0 + 1)); } } };
inline const Comb COMB;
inline vector<uint8_t> join(const vector<uint8_t>& lo, const vector<uint8_t>& hi) {
    vector<uint8_t> r(lo.size() * hi.size()); size_t p = 0;
    for (size_t h = 0; h < hi.size(); h++) { const uint8_t* row = COMB.t[hi[h]]; for (size_t l = 0; l < lo.size(); l++) r[p++] = row[lo[l]]; } return r;
}
// a leaf of colour 0 costs nothing if the far end has colour 0, and one change otherwise
inline vector<uint8_t> costs(const Node& v) {
    if (v.ch.empty()) return {enc(0, 1), enc(1, 0)};
    vector<uint8_t> r = costs(v.ch[0]); for (size_t i = 1; i < v.ch.size(); i++) r = join(r, costs(v.ch[i])); return r;
}
// score of every character with last leaf coloured 0 (one of each complementary pair); bit i = colour of leaf i
inline vector<uint8_t> scores(const Node& root) {
    vector<uint8_t> r = costs(root.ch[0]);
    if (root.ch.size() == 3) r = join(r, costs(root.ch[1]));
    auto last = costs(root.ch.back()); last.resize(last.size() / 2); vector<uint8_t> out(r.size() * last.size()); size_t p = 0;
    if (root.ch.size() == 3) { for (auto h : last) for (auto l : r) out[p++] = COMB.t[h][l] / 4; return out; }
    for (auto h : last) for (auto l : r) { int a0, a1, b0, b1; dec(h, a0, a1); dec(l, b0, b1); out[p++] = std::min(a0 + b0, a1 + b1); }   // both halves seen from the middle of the central edge
    return out;
}
// generators of the symmetry group: swap neighbouring equal branches.  (start of block 1, start of block 2, length)
inline void swaps(const Node& v, int start, vector<std::array<int, 3>>& out) {
    int p = start; for (size_t i = 0; i < v.ch.size(); i++) { swaps(v.ch[i], p, out);
        if (i + 1 < v.ch.size() && v.ch[i].code == v.ch[i + 1].code) out.push_back({p, p + v.ch[i].size, v.ch[i].size}); p += v.ch[i].size; }
}
inline vector<string> read_list(const string& file) { std::ifstream f(file); if (!f) fail("cannot read " + file); vector<string> r; string s; while (std::getline(f, s)) if (!s.empty()) r.push_back(s); return r; }
// reads a list of shapes, demands that it is exactly the own list, returns the layouts in the order of the file
inline vector<Node> load_shapes(const string& file, int& n) {
    auto lines = read_list(file); vector<Node> r; std::set<string> seen; n = parse(lines[0]).n;
    for (auto& s : lines) { Tree T = parse(s); if (T.n != n) fail("n"); r.push_back(layout(T)); if (!seen.insert(r.back().code).second) fail("shape twice"); }
    auto own = all_shapes(n); if (own.size() != seen.size()) fail("number of shapes: own " + std::to_string(own.size())); for (auto& [c, T] : own) if (!seen.count(c)) fail("missing shape " + c);
    printf("n = %d: %zu shapes, same set as the own enumeration\n", n, r.size()); fflush(stdout); return r;
}
template <class F> void parallel(int threads, int N, F f) { std::atomic<int> next{0}; vector<std::thread> v; for (int i = 0; i < threads; i++) v.emplace_back([&] { for (int j; (j = next++) < N;) f(j); }); for (auto& t : v) t.join(); }
