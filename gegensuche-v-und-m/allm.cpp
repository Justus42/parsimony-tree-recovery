// allm n part parts : every shape of T, every S; the smallest values of M' = sum (3j+8-n) r_j / sum r_j, exact integers
#include "dbl.h"
#include <set>
#include <map>
#include <functional>
static string canon(const Tree &t, int v, int p) { if (v < t.m) return "o"; vector<string> a; for (int k = 0; k < 3; k++) if (t.nb[v][k] != p) a.push_back(canon(t, t.nb[v][k], v)); sort(a.begin(), a.end()); string s = "("; for (auto &x : a) s += x; return s + ")"; }
static string shape(const Tree &t) { string b = "~"; for (int l = 0; l < t.m; l++) b = min(b, canon(t, t.nb[l][0], l)); return b; }
static vector<uint64_t> splits(const Tree &a) { int o[MAXM][3], c = a.post(0, o); vector<uint64_t> cl(2 * a.m, 0), r; for (int l = 0; l < a.m; l++) cl[l] = 1ull << l; for (int i = 0; i < c; i++) { cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; if (i < c - 1) r.push_back(cl[o[i][0]]); } sort(r.begin(), r.end()); return r; }
template <class Fn> void every(int n, Fn f) {
    function<void(Tree &, int)> go = [&](Tree &t, int l) { if (l == n) { f(t); return; } int e[4 * MAXM][2], c = 0; for (int v = 0; v < 2 * n - 2; v++) if (v < l || (v >= n && v < n + l - 2)) for (int k = 0; k < (v < n ? 1 : 3); k++) if (t.nb[v][k] > v) { e[c][0] = v; e[c++][1] = t.nb[v][k]; } for (int q = 0; q < c; q++) { Tree u = t; insert_leaf(u, l, n + l - 2, e[q][0], e[q][1]); go(u, l + 1); } };
    Tree t = star3(n); go(t, 3);
}
typedef array<vector<uint64_t>, 3> Pl;
int main(int c_, char **v) {
    int n = atoi(v[1]), part = atoi(v[2]), parts = atoi(v[3]), w1[MAXM]; for (int &x : w1) x = 1; int W = 1 << (n - 7); vector<vector<uint64_t>> A(2 * n), B(2 * n);
    static const uint64_t pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
    for (auto &x : A) x.resize(W); for (auto &x : B) x.resize(W); for (int l = 0; l < n; l++) for (int x = 0; x < W; x++) { A[l][x] = l == n - 1 ? 0 : l < 6 ? pat[l] : (x >> (l - 6) & 1) ? ~0ull : 0; B[l][x] = ~A[l][x]; }
    auto planes = [&](const Tree &t, vector<array<uint64_t, 3>> &p) { int o[MAXM][3], c = t.post(0, o); for (int w = 0; w < W; w++) { uint64_t q0 = 0, q1 = 0, q2 = 0; for (int i = 0; i <= c; i++) { int x = i < c ? o[i][1] : 0, y = i < c ? o[i][2] : t.nb[0][0]; uint64_t i0 = A[x][w] & A[y][w], i1 = B[x][w] & B[y][w], u = ~(i0 | i1); if (i < c) { A[o[i][0]][w] = i0 | u; B[o[i][0]][w] = i1 | u; } uint64_t k = q0 & u; q0 ^= u; uint64_t k2 = q1 & k; q1 ^= k; q2 ^= k2; } p[w] = {q0, q1, q2}; } };
    vector<Tree> Ts; set<string> seen; Rng r(1); int fail = 0; while (fail < 3000) { Tree t = random_tree(n, r); if (seen.insert(shape(t)).second) { Ts.push_back(t); fail = 0; } else fail++; }
    int KT = n / 2; vector<vector<array<uint64_t, 6>>> mk; vector<array<long, 6>> N; vector<vector<uint64_t>> sT; for (auto &T : Ts) sT.push_back(splits(T)); vector<array<uint64_t, 3>> p(W);
    for (auto &T : Ts) { planes(T, p); vector<array<uint64_t, 6>> m(W); array<long, 6> c{}; for (int w = 0; w < W; w++) for (int k = 0; k <= KT; k++) { m[w][k] = (k & 1 ? p[w][0] : ~p[w][0]) & (k & 2 ? p[w][1] : ~p[w][1]) & (k & 4 ? p[w][2] : ~p[w][2]); c[k] += __builtin_popcountll(m[w][k]); } mk.push_back(m); N.push_back(c); }
    map<pair<long, long>, pair<long, string>> best; long pairs = 0, i = 0; map<double, pair<long, string>> lows[MAXM];
    every(n, [&](const Tree &S) { if (i++ % parts != part) return; planes(S, p); auto sS = splits(S);
        for (size_t q = 0; q < Ts.size(); q++) { long s = 0, M = 0, R = 0; for (int k = 1; k <= KT; k++) { long a = -k * N[q][k]; for (int w = 0; w < W; w++) { uint64_t m = mk[q][w][k]; a += __builtin_popcountll(m & p[w][0]) + 2 * __builtin_popcountll(m & p[w][1]) + 4 * __builtin_popcountll(m & p[w][2]); } s += a; if (k == 1 && !a) goto next; M += (3 * (k - 1) + 8 - n) * s; R += s; }
            { pairs++; vector<uint64_t> d; set_difference(sS.begin(), sS.end(), sT[q].begin(), sT[q].end(), back_inserter(d)); auto &low = lows[d.size()]; double x = (double)M / R; if (low.size() < 3 || x < low.rbegin()->first + 1e-12) { auto &e = low[x]; if (!e.first++) e.second = to_string(M) + "/" + to_string(R) + " T=" + show(Ts[q], w1) + " S=" + show(S, w1); if (low.size() > 3) low.erase(prev(low.end())); } } next:; } });
    printf("n=%d part %d/%d shapes %zu pairs %ld\n", n, part, parts, Ts.size(), pairs); for (int d = 1; d < n - 2; d++) for (auto &x : lows[d]) printf("  edges of T missing in S: %d  M' = %.5f  (%ld times) %s\n", d, x.first, x.second.first, x.second.second.c_str());
}
