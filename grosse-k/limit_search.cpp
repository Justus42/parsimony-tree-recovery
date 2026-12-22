// Search in the limit k -> infinity (see limit.py) for tree pairs with small slack.
// T is a tree t on m blocks, sizes given, 0 = infinite block. Steepest descent by subtree
// regrafting over trees t' on the blocks; t itself is forbidden, with mode "far" also its NNI
// neighbours. Minimises G at k raised by `lam`; lam is the smallest slack found so far, so any
// value G < 0 improves it (Dinkelbach iteration). Evidence for a lower bound, exact upper bound
// after recomputation with limit.exact.  The tree code is that of ../gegensuche/far_search.cpp.
//
// stdin: "<size,size,...> <nested tree>".  usage: limit_search seconds seed [far]
#include <algorithm>
#include <array>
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

typedef array<double, 3> Ser;
static Ser mul(const Ser& a, const Ser& b) { return {a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[1] * b[1] + a[2] * b[0]}; }

int main(int argc, char** argv) {
    double seconds = atof(argv[1]); mt19937_64 rng(atoll(argv[2])); bool far = argc > 3; auto rnd = [&](int z) { return (int)(rng() % z); };
    string sz, s;
    while (cin >> sz >> s) {
        vector<int> size; { stringstream q(sz); string x; while (getline(q, x, ',')) size.push_back(atoi(x.c_str())); }
        m = size.size(); int small = 0; for (int x : size) small += x;
        Tree T(2 * m); size_t p = 1; int next = m, a = parse(s, p, T, next); p++; int b = parse(s, p, T, next); link(T, a, b); T.resize(2 * m - 2);
        leafSet.assign(m, {}); vector<int> c(m, 1);
        while (true) {
            int f = 0; while (f < m && c[f] == 3) f++;
            if (f < m && c[f] == 1) for (int i = 0; i < m; i++) leafSet[i].push_back(c[i]);
            int i = 0; while (i < m && c[i] == 3) c[i++] = 1;
            if (i == m) break;
            c[i]++;
        }
        N = leafSet[0].size(); down.assign(2 * m, vector<u8>(N)); up = down; mid.assign(N, 0);
        // series in x (z = e^x) of U and B per block, divided by 2^size
        vector<array<Ser, 2>> ser(m);
        for (int i = 0; i < m; i++) {
            if (size[i] == 0) { Ser is{1. / 3, -4. / 27, 16. / 243 - 10. / 243}, lm{1, 2. / 3, 5. / 27}; ser[i] = {is, mul(lm, is)}; continue; }
            vector<double> U(40, 0), B(40, 0); U[0] = 1;
            for (int z = 1; z < size[i]; z++) { auto u = U; for (int j = 0; j < 40; j++) U[j] += B[j]; for (int j = 39; j > 0; j--) B[j] = 2 * u[j - 1]; B[0] = 0; }
            for (int q = 0; q < 2; q++) { Ser r{0, 0, 0}; auto& V = q ? B : U; for (int j = 0; j < 40; j++) { r[0] += V[j]; r[1] += j * V[j]; r[2] += j * j * V[j] / 2; } for (auto& x : r) x /= exp2(size[i]); ser[i][q] = r; }
        }
        vector<int> l(N, 0);
        { auto go = [&](auto&& self, int v, int q) -> vector<u8> {
              if (v < m) return leafSet[v];
              vector<vector<u8>> d; for (int w : T[v]) if (w != q) d.push_back(self(self, w, v));
              vector<u8> r(N); for (int i = 0; i < N; i++) { u8 x = d[0][i] & d[1][i]; r[i] = x ? x : 3; l[i] += !x; }
              return r; };
          auto r = go(go, T[0][0], 0); for (int i = 0; i < N; i++) l[i] += !(r[i] & leafSet[0][i]); }
        vector<double> f1(N), f2(N);
        for (int i = 0; i < N; i++) {
            Ser q{1, (double)l[i], l[i] * l[i] / 2.0}; for (int j = 0; j < m; j++) q = mul(q, ser[j][leafSet[j][i] == 3]);
            f1[i] = 27 * q[1]; f2[i] = 27 * q[2];
        }
        double off = small / 3.0 - 7.0 / 6, lam = 1;
        auto setw = [&](double x) { for (int i = 0; i < N; i++) wt[i] = f1[i] * (off + x) - f2[i]; };
        auto slackOf = [&](const Tree& t) { wt = f1; double g1 = length(t) - length(T); setw(0); double G = length(t) - length(T); return make_pair(-G / g1, G); };
        wt.assign(N, 0);
        Splits own = splits(T); set<Splits> bad{own};
        if (far) for (auto& q : moves(T)) { Splits z = splits(regraft(T, q)); vector<unsigned> d; set_difference(z.begin(), z.end(), own.begin(), own.end(), back_inserter(d)); if (d.size() == 1) bad.insert(z); }
        Tree bestT; double bestG = 0, minG = 1e300; long long descents = 0; scored = 0; setw(lam);
        auto end = chrono::steady_clock::now() + chrono::milliseconds((long long)(seconds * 1000));
        for (long long st = 0; chrono::steady_clock::now() < end; st++) {
            Tree t;
            if (st % 2) { t = T; for (int r = 1 + rnd(6); r > 0; r--) { auto mv = moves(t); t = regraft(t, mv[rnd(mv.size())]); } }
            else {
                t.assign(2 * m - 2, {}); vector<int> pm(m); for (int i = 0; i < m; i++) pm[i] = i;
                shuffle(pm.begin(), pm.end(), rng); link(t, pm[0], pm[1]); vector<pair<int, int>> E{{pm[0], pm[1]}};
                for (int i = 2; i < m; i++) { int e = rnd(E.size()), v = m + i - 2; auto [x, y] = E[e]; cut(t, x, y); link(t, x, v); link(t, v, y); link(t, v, pm[i]); E[e] = {x, v}; E.push_back({v, y}); E.push_back({v, pm[i]}); }
            }
            if (bad.count(splits(t))) continue;
            double len = length(t); bool done = false;
            while (chrono::steady_clock::now() < end) {
                auto mv = moves(t); sort(mv.begin(), mv.end(), [](const Move& x, const Move& y) { return x.len < y.len; }); bool go = false;
                for (auto& q : mv) { if (q.len >= len - 1e-11) break; Tree u = regraft(t, q); if (bad.count(splits(u))) continue; t = u; len = q.len; go = true; break; }
                if (!go) { done = true; break; }
            }
            descents += done;
            auto [sl, G] = slackOf(t); minG = min(minG, G);
            if (sl < lam - 1e-12) { lam = sl; bestT = t; bestG = G; }
            setw(lam);
        }
        printf("slack=%.9f G=%.9f minG=%.9f descents=%lld sizes=%s t=%s t'=(0,%s)\n", lam, bestG, minG, descents, sz.c_str(), s.c_str(), bestT.empty() ? "-" : text(bestT, bestT[0][0], 0).c_str());
        fflush(stdout);
    }
}
