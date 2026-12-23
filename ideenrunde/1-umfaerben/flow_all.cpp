// Idea 6, exhaustive: every leaf labelled S against one T per unrooted shape. Flow with steps of <= r leaves, weights |2s-2k-1|.
// First a cheap greedy pass, then exact Dinic. Usage: flow_all n k r [stride]   (stride > 1: only every stride-th S)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; int n, N; typedef unsigned char u8; typedef vector<array<int,2>> Ch;
static void build(long id, Ch& ch, int& root) { int nn = n - 1; ch.assign(2 * nn, {-1, -1}); vector<int> par(2 * nn, -1), nodes = {0}; root = 0; int nx = nn;
  for (int i = 1; i < nn; i++) { int v = nodes[id % (2 * i - 1)], w = nx++, p = par[v]; id /= 2 * i - 1; ch[w] = {v, i}; par[v] = par[i] = w; par[w] = p; if (p < 0) root = w; else (ch[p][0] == v ? ch[p][0] : ch[p][1]) = w; nodes.push_back(i); nodes.push_back(w); } }
static void eval(const Ch& ch, int root, u8* len) { static thread_local vector<vector<u8>> buf(48, vector<u8>(1 << 14)); memset(len, 0, N);
  function<void(int)> go = [&](int v) { u8* o = buf[v].data(); if (ch[v][0] < 0) { for (int x = 0; x < N; x++) o[x] = 1 + ((x >> v) & 1); return; } go(ch[v][0]); go(ch[v][1]); const u8 *a = buf[ch[v][0]].data(), *b = buf[ch[v][1]].data();
    for (int x = 0; x < N; x++) { u8 i = a[x] & b[x], z = i == 0; o[x] = i | (u8)(3 * z); len[x] += z; } }; go(root); u8* a = buf[root].data(); for (int x = 0; x < N; x++) len[x] += !(a[x] & 1); }
static string shape(const Ch& ch, int root) { vector<vector<int>> g(2 * n); function<void(int)> go = [&](int v) { if (ch[v][0] >= 0) for (int c : ch[v]) { g[v].push_back(c); g[c].push_back(v); go(c); } }; go(root); g[root].push_back(2 * n - 1); g[2 * n - 1].push_back(root);
  function<string(int,int)> f = [&](int v, int p) { vector<string> s; for (int c : g[v]) if (c != p) s.push_back(f(c, v)); sort(s.begin(), s.end()); string o = "("; for (auto& q : s) o += q; return o + ")"; }; string b; for (int v = 0; v < 2 * n; v++) if (g[v].size() == 1) { string q = f(g[v][0], v); if (b.empty() || q < b) b = q; } return b; }
struct D { struct E { int to, cap; }; vector<E> e; vector<vector<int>> g; vector<int> d, it; void init(int m) { e.clear(); if ((int)g.size() < m) { g.resize(m); } for (auto& v : g) v.clear(); d.assign(g.size(), 0); it.assign(g.size(), 0); }
  void add(int a, int b, int c) { g[a].push_back(e.size()); e.push_back({b, c}); g[b].push_back(e.size()); e.push_back({a, 0}); }
  bool bfs(int s, int t) { fill(d.begin(), d.end(), -1); d[s] = 0; vector<int> q = {s}; for (size_t i = 0; i < q.size(); i++) for (int j : g[q[i]]) if (e[j].cap && d[e[j].to] < 0) { d[e[j].to] = d[q[i]] + 1; q.push_back(e[j].to); } return d[t] >= 0; }
  int dfs(int v, int t, int f) { if (v == t) return f; int u = 0; for (int& i = it[v]; i < (int)g[v].size(); i++) { int j = g[v][i]; if (e[j].cap && d[e[j].to] == d[v] + 1) { int r = dfs(e[j].to, t, min(f - u, e[j].cap)); e[j].cap -= r; e[j ^ 1].cap += r; u += r; if (u == f) return u; } } return u; }
  int run(int s, int t) { int f = 0; while (bfs(s, t)) { fill(it.begin(), it.end(), 0); f += dfs(s, t, 1 << 30); } return f; } };
int main(int c, char** a) { n = atoi(a[1]); int k = atoi(a[2]), r = atoi(a[3]); long stride = c > 4 ? atol(a[4]) : 1; N = 1 << (n - 1); long tot = 1; for (int i = 1; i < n - 1; i++) tot *= 2 * i - 1; int full = 2 * N - 1;
  vector<int> masks = {0}; for (int q = 1; q <= r; q++) for (int m = 1; m < 2 * N; m++) if (__builtin_popcount(m) == q) masks.push_back(m >= N ? m ^ full : m);
  map<string, long> reps; Ch ch; int root; for (long id = 0; id < tot; id += max(1L, tot / 300000 | 1)) { build(id, ch, root); reps.emplace(shape(ch, root), id); }
  vector<vector<u8>> T; for (auto& p : reps) { build(p.second, ch, root); T.emplace_back(N); eval(ch, root, T.back().data()); }
  long pairs = 0, fail = 0, neg = 0;
  #pragma omp parallel for schedule(dynamic, 256) reduction(+: pairs, fail, neg)
  for (long id = 0; id < tot; id += stride) { static thread_local vector<u8> s; static thread_local D F; s.resize(N); Ch h; int ro; build(id, h, ro); eval(h, ro, s.data());
    for (auto& t : T) { if (!memcmp(t.data(), s.data(), N)) continue; auto wt = [&](int x, int h) { return (t[x] <= h) != (s[x] <= h) ? abs(2 * s[x] - 2 * h - 1) : 0; }; static thread_local vector<int> cap, src, left; cap.assign(N, 0); src.clear(); long A = 0, B = 0; for (int x = 0; x < N; x++) { B += cap[x] = wt(x, k); int u = wt(x, k - 1); if (u) src.push_back(x), A += u; }
      pairs++; if (B < A) { neg++; fail++; continue; } F.init(2 * N + 2); vector<int> sup; for (int x : src) { F.add(2 * N, x, wt(x, k - 1)); for (int m : masks) if (cap[x ^ m]) F.add(x, N + (x ^ m), 1 << 28); } for (int x = 0; x < N; x++) if (cap[x]) F.add(N + x, 2 * N + 1, cap[x]); fail += F.run(2 * N, 2 * N + 1) != A; } }
  printf("n=%d k=%d r=%d shapes %zu pairs %ld: flow missing for %ld, of these %ld because R_k < R_{k-1}\n", n, k, r, T.size(), pairs, fail, neg); }
