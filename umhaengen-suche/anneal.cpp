// Claim D of versuche/nachbarweg.md, search for larger patterns: simulated annealing over trees S on m
// blocks that minimises  gain(S) = E(S) - min over regraftings R of S of E(R).  gain <= 0 with S != T is a
// local minimum, i.e. refutes D (for this block pattern). If the best regrafting is T itself, S is
// uninteresting (gain = E(S)) and is penalised.
//
// stdin and scaling as in exhaust.cpp. All lengths are 32-bit integers with wrap-around; only differences
// are used, exact as long as |difference| < 2^31. In the limit the weights are rounded to 2^-26.
// usage: anneal seconds_per_pattern seed [leaf]      leaf: only regraftings that move a single block, and
//        only S without a common cherry of blocks with T (so the blocks are the maximal common subtrees)
//        anneal eval           stdin lines carry a fourth column, the tree S; prints gain and E of each pair
// Tree code from ../gegensuche/far_search.cpp.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef unsigned char u8;
typedef vector<vector<int>> Tree;                    // leaves 0..m-1, inner nodes m..2m-3
typedef vector<unsigned> Splits;
static int m, N;                                     // N = number of block states with non-zero weight
static vector<vector<u8>> leafSet;
static vector<unsigned> wt;
static vector<vector<u8>> down, up;
static long long scored;
static bool leafOnly = false;

static void link(Tree& t, int a, int b) { t[a].push_back(b); t[b].push_back(a); }
static void cut(Tree& t, int a, int b) { t[a].erase(find(t[a].begin(), t[a].end(), b)); t[b].erase(find(t[b].begin(), t[b].end(), a)); }
static unsigned join(const u8* p, const u8* q, u8* r) {
    unsigned c = 0; const unsigned* w = wt.data();
#pragma omp simd reduction(+ : c)
    for (int i = 0; i < N; i++) { u8 x = p[i] & q[i]; r[i] = x ? x : 3; c += x ? 0u : w[i]; }
    return c;
}
static unsigned meet(const u8* p, const u8* q) {
    unsigned c = 0; const unsigned* w = wt.data();
#pragma omp simd reduction(+ : c)
    for (int i = 0; i < N; i++) c += (p[i] & q[i]) ? 0u : w[i];
    return c;
}
static unsigned post(const Tree& t, int v, int p) {
    if (v < m) { down[v] = leafSet[v]; return 0; }
    int c[2], i = 0; for (int w : t[v]) if (w != p) c[i++] = w;
    unsigned s = post(t, c[0], v) + post(t, c[1], v);
    return s + join(down[c[0]].data(), down[c[1]].data(), down[v].data());
}
static unsigned length(const Tree& t) { int r = t[0][0]; unsigned s = post(t, r, 0); scored++; return s + meet(down[r].data(), leafSet[0].data()); }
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
struct Move { unsigned len; int v, p, a, b; };
static vector<u8> mid;
static void pre(const Tree& t, int v, int p, const u8* moved, unsigned base, int pv, int pp, vector<Move>& out) {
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
        unsigned s = post(t, v, p); moved = down[v];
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

struct Val { double obj, gain, E; bool toT; };

int main(int argc, char** argv) {
    leafOnly = argc > 3;
    bool evalOnly = string(argv[1]) == "eval"; double seconds = evalOnly ? 0 : atof(argv[1]); mt19937_64 rng(evalOnly ? 1 : atoll(argv[2])); auto rnd = [&](int z) { return (int)(rng() % z); };
    string ks, sz, s, other, last; double unit = 1; unsigned lt = 0; Splits own;
    auto eval = [&](const Tree& t) -> Val {
        unsigned l = length(t); auto mv = moves(t); int best = INT32_MAX; const Move* arg = 0;
        for (auto& q : mv) { if (leafOnly && q.v >= m) continue; int d = (int)(q.len - l); if (d < best) best = d, arg = &q; }
        Val v; v.gain = -best * unit; v.E = (int)(l - lt) * unit; v.toT = arg->len == lt && splits(regraft(t, *arg)) == own;
        v.obj = v.toT ? 0.3 + 3 * v.gain : v.gain; return v;
    };
    auto evalOther = [&] {
        Tree S(2 * m); size_t p = 1; int next = m, a = parse(other, p, S, next); p++; int b = parse(other, p, S, next); link(S, a, b); S.resize(2 * m - 2);
        if (splits(S) == own) return;
        Val v = eval(S); printf("%.8f %.6f %d | %s %s %s %s\n", v.gain, v.E, (int)v.toT, ks.c_str(), sz.c_str(), s.c_str(), other.c_str());
    };
    while (cin >> ks >> sz >> s) {
        if (evalOnly) { cin >> other; string now = ks + " " + sz + " " + s; if (now == last) { evalOther(); continue; } last = now; }
        vector<int> size; { stringstream q(sz); string x; while (getline(q, x, ',')) size.push_back(atoi(x.c_str())); }
        m = size.size(); int small = 0; for (int x : size) small += x;
        bool lim = ks[0] == 'i'; double lam = lim ? atof(ks.c_str() + 4) : 0; int k = lim ? 0 : atoi(ks.c_str());
        Tree T(2 * m); size_t p = 1; int next = m, a = parse(s, p, T, next); p++; int b = parse(s, p, T, next); link(T, a, b); T.resize(2 * m - 2);
        vector<array<Ser, 2>> ser(m); vector<array<vector<long long>, 2>> P(m);
        for (int i = 0; i < m; i++) {
            if (lim && size[i] == 0) { Ser is{1. / 3, -4. / 27, 6. / 243}, lm{1, 2. / 3, 5. / 27}; ser[i] = {is, mul(lm, is)}; continue; }
            vector<long long> U(64, 0), B(64, 0); U[0] = 1;
            for (int z = 1; z < size[i]; z++) { auto u = U; for (int j = 0; j < 64; j++) U[j] += B[j]; for (int j = 63; j > 0; j--) B[j] = 2 * u[j - 1]; B[0] = 0; }
            P[i] = {U, B};
            if (lim) for (int h = 0; h < 2; h++) { Ser r{0, 0, 0}; auto& V = P[i][h]; for (int j = 0; j < 64; j++) { r[0] += V[j]; r[1] += j * V[j]; r[2] += j * j * V[j] / 2.0; } for (auto& v : r) v /= exp2(size[i]); ser[i][h] = r; }
        }
        // block states with their weight; T's costs by one Fitch pass
        leafSet.assign(m, {}); wt.clear(); vector<int> c(m, 1); vector<u8> up3; double totalA = 0;
        while (true) {
            int f = 0; while (f < m && c[f] == 3) f++;
            bool ok = f < m && c[f] == 1; for (int i = 0; i < m && ok; i++) if (size[i] == 1 && c[i] == 3) ok = false;
            if (ok) {
                int l = 0;
                auto go = [&](auto&& self, int v, int q) -> int { if (v < m) return c[v]; int d[2], i = 0; for (int w : T[v]) if (w != q) d[i++] = self(self, w, v); int x = d[0] & d[1]; l += !x; return x ? x : 3; };
                l += !(go(go, T[0][0], 0) & c[0]); unsigned w = 0;
                if (lim) { Ser y{1, (double)l, l * l / 2.0}; for (int j = 0; j < m; j++) y = mul(y, ser[j][c[j] == 3]); w = (unsigned)llround(27 * (y[1] * (small / 3.0 - 7.0 / 6 + lam) - y[2]) * (1 << 26)); }
                else if (l <= k) { vector<long long> y(k + 1, 0); y[l] = 1; for (int j = 0; j < m; j++) { auto& q = P[j][c[j] == 3]; vector<long long> v(k + 1, 0); for (int g = 0; g <= k; g++) if (y[g]) for (int h = 0; g + h <= k; h++) v[g + h] += y[g] * q[h]; y = v; } w = (unsigned)y[k]; totalA += 2.0 * y[k]; }
                if (w) { wt.push_back(w); for (int i = 0; i < m; i++) leafSet[i].push_back(c[i]); }
            }
            int i = 0; while (i < m && c[i] == 3) c[i++] = 1;
            if (i == m) break;
            c[i]++;
        }
        N = wt.size(); down.assign(2 * m, vector<u8>(N)); up = down; mid.assign(N, 0);
        unit = lim ? 1.0 / (1 << 26) : 2.0 * small / totalA;         // values are n * E / |A_k|
        lt = length(T); own = splits(T);
        if (evalOnly) { evalOther(); continue; }
        Val top{1e300, 0, 0, false}; Tree bestS; long long evals = 0, minima = 0;
        auto start = chrono::steady_clock::now(); auto now = [&] { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); };
        int runs = 4; string found;
        for (int r = 0; r < runs; r++) {
            Tree t(2 * m - 2); vector<int> pm(m); for (int i = 0; i < m; i++) pm[i] = i;
            shuffle(pm.begin(), pm.end(), rng); link(t, pm[0], pm[1]); vector<pair<int, int>> E{{pm[0], pm[1]}};
            for (int i = 2; i < m; i++) { int e = rnd(E.size()), v = m + i - 2; auto [x, y] = E[e]; cut(t, x, y); link(t, x, v); link(t, v, y); link(t, v, pm[i]); E[e] = {x, v}; E.push_back({v, y}); E.push_back({v, pm[i]}); }
            Val cur{1e300, 0, 0, false}; double t0 = now(), slot = seconds / runs;
            while (true) {
                double x = (now() - t0) / slot; if (x >= 1) break;
                double temp = 0.5 * pow(0.004, x);
                Tree u = t; if (cur.obj < 1e299) { auto mv = moves(t); u = regraft(t, mv[rnd(mv.size())]); }
                Splits us = splits(u); if (us == own) continue;
                if (leafOnly) { bool common = false; for (unsigned x : us) { int c = __builtin_popcount(x); if ((c == 2 || c == m - 2) && binary_search(own.begin(), own.end(), x)) common = true; } if (common && cur.obj < 1e299) continue; if (common) { cur.obj = 1e298; t = u; continue; } }
                Val v = eval(u); evals++;
                if (v.gain <= 1e-5 && !v.toT) { minima++; if (found.size() < 2000) found += "   LOCAL MIN gain=" + to_string(v.gain) + " E=" + to_string(v.E) + " S=(0," + text(u, u[0][0], 0) + ")\n"; }
                if (v.obj < top.obj) top = v, bestS = u;
                if (v.obj <= cur.obj || exp((cur.obj - v.obj) / temp) * 18446744073709551615.0 > rng()) t = u, cur = v;
            }
        }
        printf("gain=%.6f E=%.6f minima=%lld evals=%lld S=(0,%s) | %s %s %s\n%s", top.gain, top.E, minima, evals, bestS.empty() ? "-" : text(bestS, bestS[0][0], 0).c_str(), ks.c_str(), sz.c_str(), s.c_str(), found.c_str());
        fflush(stdout);
    }
}
