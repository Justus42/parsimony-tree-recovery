// Sampling for large n and distant trees. T is a tree t on m blocks (see blocks.py), given with
// block sizes and k. Steepest descent by subtree regrafting over all trees t' on the blocks,
// where t AND ITS NNI NEIGHBOURS ARE FORBIDDEN, looks for the best tree that is not adjacent to T.
// Weighted states instead of single characters, so n may be large. Evidence, not proof.
//
// stdin: "<k> <size,size,...> <nested tree>".  usage: far_search seconds seed
// Output: excess / |A_k(T)| of the best NNI neighbour at the edges between blocks and of the best
// non-adjacent tree, relative rounding error about 1e-12.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned char u8;
typedef vector<vector<int>> Tree;                    // leaves 0..m-1, inner nodes m..2m-3
typedef vector<unsigned> Splits;
static int m, N;                                     // N = number of block states
static vector<vector<u8>> leafSet;
static vector<double> wt;
static vector<vector<u8>> down, up;
static long long scored;

static void link(Tree& t, int a, int b) { t[a].push_back(b); t[b].push_back(a); }
static void cut(Tree& t, int a, int b) { t[a].erase(find(t[a].begin(), t[a].end(), b)); t[b].erase(find(t[b].begin(), t[b].end(), a)); }
static double join(const u8* p, const u8* q, u8* r) {
    double c = 0; const double* w = wt.data();
#pragma omp simd reduction(+ : c)
    for (int i = 0; i < N; i++) { u8 x = p[i] & q[i]; r[i] = x ? x : 3; c += x ? 0.0 : w[i]; }
    return c;
}
static double meet(const u8* p, const u8* q) {
    double c = 0; const double* w = wt.data();
#pragma omp simd reduction(+ : c)
    for (int i = 0; i < N; i++) c += (p[i] & q[i]) ? 0.0 : w[i];
    return c;
}
static double post(const Tree& t, int v, int p) {
    if (v < m) { down[v] = leafSet[v]; return 0; }
    int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w;
    double s = post(t, c[0], v) + post(t, c[1], v);
    return s + join(down[c[0]].data(), down[c[1]].data(), down[v].data());
}
static double length(const Tree& t) { int r = t[0][0]; double s = post(t, r, 0); scored++; return s + meet(down[r].data(), leafSet[0].data()); }
static Splits splits(const Tree& t) {
    Splits out;
    auto go = [&](auto&& self, int v, int p) -> unsigned {
        if (v < m) return 1u << v;
        unsigned s = 0; for (int w : t[v]) if (w != p) s |= self(self, w, v);
        if (__builtin_popcount(s) < m - 1) out.push_back(s);
        return s;
    };
    go(go, t[0][0], 0); sort(out.begin(), out.end());
    return out;
}
static string text(const Tree& t, int v, int p) {
    if (v < m) return to_string(v);
    string s; for (int w : t[v]) if (w != p) s += (s.empty() ? "(" : ",") + text(t, w, v);
    return s + ")";
}
struct Move { double len; int v, p, a, b; };
static vector<u8> mid;
static void pre(const Tree& t, int v, int p, const u8* moved, double base, int pv, int pp, vector<Move>& out) {
    join(down[v].data(), up[v].data(), mid.data());
    out.push_back({base + meet(mid.data(), moved), pv, pp, p, v}); scored++;
    if (v < m) return;
    int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w;
    join(up[v].data(), down[c[1]].data(), up[c[0]].data()); join(up[v].data(), down[c[0]].data(), up[c[1]].data());
    pre(t, c[0], v, moved, base, pv, pp, out); pre(t, c[1], v, moved, base, pv, pp, out);
}
static Tree regraft(const Tree& t, const Move& q) {
    Tree r = t; int o[2], i = 0; for (int w : t[q.p]) if (w != q.v) o[i++] = w;
    cut(r, q.p, o[0]); cut(r, q.p, o[1]); link(r, o[0], o[1]);
    cut(r, q.a, q.b); link(r, q.a, q.p); link(r, q.p, q.b);
    return r;
}
static vector<Move> moves(const Tree& t) {
    vector<Move> out; vector<u8> moved(N);
    for (int p = m; p < 2 * m - 2; p++) for (int v : t[p]) {
        int o[2], i = 0; for (int w : t[p]) if (w != v) o[i++] = w;
        Tree r = t; cut(r, p, v); cut(r, p, o[0]); cut(r, p, o[1]); link(r, o[0], o[1]);
        int leaf = o[0], q = o[1];
        while (leaf >= m) { int y = r[leaf][0] == q ? r[leaf][1] : r[leaf][0]; q = leaf; leaf = y; }
        int top = r[leaf][0]; if (top < m) continue;
        double s = post(t, v, p); moved = down[v];
        s += post(r, top, leaf); s += meet(down[top].data(), leafSet[leaf].data());
        up[top] = leafSet[leaf];
        vector<Move> mv; pre(r, top, leaf, moved.data(), s, v, p, mv);
        for (auto& x : mv) if (!((x.a == o[0] && x.b == o[1]) || (x.a == o[1] && x.b == o[0]))) out.push_back(x);
    }
    return out;
}
static int parse(const string& s, size_t& p, Tree& t, int& next) {
    if (s[p] == '(') { p++; int a = parse(s, p, t, next); p++; int b = parse(s, p, t, next); p++; int v = next++; link(t, v, a); link(t, v, b); return v; }
    int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
    return v;
}
typedef vector<double> Poly;
static Poly mul(const Poly& a, const Poly& b, int K) {
    Poly r(K + 1, 0); for (int i = 0; i <= K; i++) if (a[i] != 0) for (int j = 0; i + j <= K; j++) r[i + j] += a[i] * b[j];
    return r;
}

int main(int argc, char** argv) {
    double seconds = atof(argv[1]); mt19937_64 rng(atoll(argv[2])); auto rnd = [&](int z) { return (int)(rng() % z); };
    int k; string sz, s;
    while (cin >> k >> sz >> s) {
        vector<int> size; { stringstream q(sz); string x; while (getline(q, x, ',')) size.push_back(atoi(x.c_str())); }
        m = size.size(); int n = 0; for (int x : size) n += x;
        Tree T(2 * m); size_t p = 1; int next = m, a = parse(s, p, T, next); p++; int b = parse(s, p, T, next); link(T, a, b); T.resize(2 * m - 2);
        // states up to swapping 0 and 1
        leafSet.assign(m, {}); vector<int> c(m, 1);
        while (true) {
            int f = 0; while (f < m && c[f] == 3) f++;
            if (f < m && c[f] == 1) for (int i = 0; i < m; i++) leafSet[i].push_back(c[i]);
            int i = 0; while (i < m && c[i] == 3) c[i++] = 1;
            if (i == m) break;
            c[i]++;
        }
        N = leafSet[0].size(); down.assign(2 * m, vector<u8>(N)); up = down; mid.assign(N, 0);
        // block counts, scaled by 2^-size
        vector<Poly> U(1, Poly(k + 1, 0)), B = U; Poly one(k + 1, 0); one[0] = 0.5; U.push_back(one); B.push_back(Poly(k + 1, 0));
        for (int z = 2; z <= n; z++) {
            Poly u(k + 1), v(k + 1, 0);
            for (int j = 0; j <= k; j++) { u[j] = 0.5 * (U[z - 1][j] + B[z - 1][j]); if (j) v[j] = 0.5 * 2 * U[z - 1][j - 1]; }
            U.push_back(u); B.push_back(v);
        }
        vector<Poly> pr(1u << m); pr[0] = Poly(k + 1, 0); pr[0][0] = 1;
        for (int i = 0; i < m; i++) for (unsigned M = 1u << i; M-- > 0;) { pr[M | 1u << i] = mul(pr[M], B[size[i]], k); pr[M] = mul(pr[M], U[size[i]], k); }
        // l_t per state, with unit weights read off one state at a time
        vector<int> l(N, 0);
        { wt.assign(N, 1.0); auto go = [&](auto&& self, int v, int q) -> vector<u8> {
              if (v < m) return leafSet[v];
              vector<vector<u8>> d; for (int w : T[v]) if (w != q) d.push_back(self(self, w, v));
              vector<u8> r(N); for (int i = 0; i < N; i++) { u8 x = d[0][i] & d[1][i]; r[i] = x ? x : 3; l[i] += !x; }
              return r; };
          auto r = go(go, T[0][0], 0); for (int i = 0; i < N; i++) l[i] += !(r[i] & leafSet[0][i]); }
        double total = 0;
        for (int i = 0; i < N; i++) {
            unsigned M = 0; for (int j = 0; j < m; j++) if (leafSet[j][i] == 3) M |= 1u << j;
            wt[i] = l[i] <= k ? pr[M][k - l[i]] : 0;
        }
        { double lA = log2((2.0 * n - 3 * k) / k) + k + (lgamma(n - k) - lgamma(k) - lgamma(n - 2 * k + 1)) / log(2.0); total = exp2(lA - n) / 2; }
        for (auto& x : wt) x /= total;
        double base = length(T); Splits own = splits(T);
        set<Splits> bad{own}; double nni = 1e300;
        for (auto& q : moves(T)) { Tree u = regraft(T, q); Splits z = splits(u); vector<unsigned> d; set_difference(z.begin(), z.end(), own.begin(), own.end(), back_inserter(d)); if (d.size() == 1) { bad.insert(z); nni = min(nni, q.len - base); } }
        double best = 1e300; Tree bestT; long long descents = 0; scored = 0;
        auto end = chrono::steady_clock::now() + chrono::milliseconds((long long)(seconds * 1000));
        for (long long st = 0; chrono::steady_clock::now() < end; st++) {
            Tree t;
            if (st % 2) { t = T; for (int r = 2 + rnd(5); r > 0; r--) { auto mv = moves(t); t = regraft(t, mv[rnd(mv.size())]); } }
            else {
                t.assign(2 * m - 2, {}); vector<int> pm(m); for (int i = 0; i < m; i++) pm[i] = i;
                shuffle(pm.begin(), pm.end(), rng); link(t, pm[0], pm[1]); vector<pair<int, int>> E{{pm[0], pm[1]}};
                for (int i = 2; i < m; i++) { int e = rnd(E.size()), v = m + i - 2; auto [x, y] = E[e]; cut(t, x, y); link(t, x, v); link(t, v, y); link(t, v, pm[i]); E[e] = {x, v}; E.push_back({v, y}); E.push_back({v, pm[i]}); }
            }
            if (bad.count(splits(t))) continue;
            double len = length(t); bool done = false;
            while (chrono::steady_clock::now() < end) {
                auto mv = moves(t); sort(mv.begin(), mv.end(), [](const Move& x, const Move& y) { return x.len < y.len; }); bool go = false;
                for (auto& q : mv) { if (q.len >= len - 1e-9) break; Tree u = regraft(t, q); if (bad.count(splits(u))) continue; t = u; len = q.len; go = true; break; }
                if (!go) { done = true; break; }
            }
            descents += done; len = length(t);
            if (len - base < best) { best = len - base; bestT = t; }
        }
        printf("n=%d k=%d m=%d nni=%.9f far=%.9f descents=%lld scored=%lld sizes=%s t=%s t'=(0,%s)\n", n, k, m, nni, best, descents, scored, sz.c_str(), s.c_str(), text(bestT, bestT[0][0], 0).c_str());
        fflush(stdout);
    }
}
