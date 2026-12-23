// Idea 6: "lift both". R_k = sum over x with k between l(x,T) and l(x,S) of |s-(k+1/2)| equals sum_{t<=k}(s-t), so the conjecture says R_{k-1} < R_k.
// Flow test: sources x with weight w_{k-1}(x), sinks y with capacity w_k(y), an edge if x,y differ (mod global flip) in <= r leaves
// (mode m=1: additionally t(y)>=t(x), s(y)>=s(x)). Saturated = every source weight is placed.
// Usage: lift n k r mono seed pairs kind   kind: 0 random S, 1 NNI, 2 two NNIs, 3 swap two leaves, 4 trees of 4-leaf blocks + NNI
#include <bits/stdc++.h>
using namespace std;
int n, N; typedef vector<array<int,2>> Ch; struct TT { Ch c; int root; };
static TT randtree(mt19937& g, bool four) { int nn = n - 1; vector<array<int,2>> ch(2 * nn, {-1, -1}); vector<int> par(2 * nn, -1), nodes = {0}; int nx = nn, root = 0;
  auto ins = [&](int v, int i) { int w = nx++, p = par[v]; ch[w] = {v, i}; par[v] = par[i] = w; par[w] = p; if (p < 0) root = w; else (ch[p][0] == v ? ch[p][0] : ch[p][1]) = w; nodes.push_back(i); nodes.push_back(w); };
  if (!four) { for (int i = 1; i < nn; i++) ins(nodes[g() % nodes.size()], i); }
  else { vector<int> reps = {0}; int i = 1; for (; i < nn && i < (nn + 3) / 4; i++) ins(nodes[g() % nodes.size()], i); int b = i;      // b blocks, then ((x,.),(.,.))
    for (int j = 0; j < b && i < nn; j++) { ins(j, i); int s = i++; if (i < nn) ins(j, i++); if (i < nn) ins(s, i++); } while (i < nn) ins(nodes[g() % nodes.size()], i++); }
  return {ch, root}; }
static void nni(TT& t, mt19937& g) { for (int q = 0; q < 200; q++) { int p = n - 1 + g() % (n - 2); if (t.c[p][0] < 0) continue; int e = g() & 1, c = t.c[p][e]; if (t.c[c][0] < 0) continue; swap(t.c[p][1 - e], t.c[c][g() & 1]); return; } }
static vector<int8_t> eval(const TT& t) { vector<int8_t> L(N); function<vector<uint8_t>(int)> go = [&](int v) { vector<uint8_t> o(N); if (t.c[v][0] < 0) { for (int x = 0; x < N; x++) o[x] = 1 + ((x >> v) & 1); return o; }
    auto a = go(t.c[v][0]), b = go(t.c[v][1]); for (int x = 0; x < N; x++) { uint8_t i = a[x] & b[x], z = i == 0; o[x] = i | (uint8_t)(3 * z); L[x] += z; } return o; };
  auto a = go(t.root); for (int x = 0; x < N; x++) L[x] += !(a[x] & 1); return L; }
static string str(const TT& t, int v) { return t.c[v][0] < 0 ? to_string(v) : "(" + str(t, t.c[v][0]) + "," + str(t, t.c[v][1]) + ")"; }
static int wt(int t, int s, int k) { return (t <= k) != (s <= k) ? abs(2 * s - 2 * k - 1) : 0; }  // 2*|s-(k+1/2)|; the two halves of the level set have equal size, so the shift by 1/2 is free
struct Dinic { struct E { int to; int cap; }; vector<E> e; vector<vector<int>> g; vector<int> d, it; Dinic(int m) : g(m), d(m), it(m) {}
  void add(int a, int b, int c) { g[a].push_back(e.size()); e.push_back({b, c}); g[b].push_back(e.size()); e.push_back({a, 0}); }
  bool bfs(int s, int t) { fill(d.begin(), d.end(), -1); d[s] = 0; vector<int> q = {s}; for (size_t i = 0; i < q.size(); i++) for (int j : g[q[i]]) if (e[j].cap && d[e[j].to] < 0) { d[e[j].to] = d[q[i]] + 1; q.push_back(e[j].to); } return d[t] >= 0; }
  int dfs(int v, int t, int f) { if (v == t) return f; for (int& i = it[v]; i < (int)g[v].size(); i++) { int j = g[v][i]; if (e[j].cap && d[e[j].to] == d[v] + 1) { int r = dfs(e[j].to, t, min(f, e[j].cap)); if (r) { e[j].cap -= r; e[j ^ 1].cap += r; return r; } } } return 0; }
  long run(int s, int t) { long f = 0; while (bfs(s, t)) { fill(it.begin(), it.end(), 0); while (int r = dfs(s, t, 1 << 30)) f += r; } return f; } };
int main(int c, char** a) { n = atoi(a[1]); int k = atoi(a[2]), r = atoi(a[3]), mono = atoi(a[4]); mt19937 g(atoi(a[5])); int cnt = atoi(a[6]), kind = atoi(a[7]); N = 1 << (n - 1); int full = (1 << n) - 1;
  vector<int> masks; for (int m = 1; m < 1 << n; m++) if (__builtin_popcount(m) <= r) masks.push_back(m & (1 << (n - 1)) ? m ^ full : m);
  int ok = 0, tot = 0; double worst = 1; long lone = 0; string w;
  for (int q = 0; q < cnt; q++) { TT T = randtree(g, kind == 4), S = T; if (kind == 0) S = randtree(g, false); else if (kind == 3) { int x = g() % (n - 1), y = g() % (n - 1); for (auto& p : S.c) for (int& v : p) v = v == x ? y : v == y ? x : v; } else { nni(S, g); if (kind == 2) nni(S, g); }
    auto t = eval(T), s = eval(S); if (t == s) continue; vector<int> id(N, -1), src, snk; for (int x = 0; x < N; x++) if (wt(t[x], s[x], k)) { id[x] = snk.size(); snk.push_back(x); } for (int x = 0; x < N; x++) if (wt(t[x], s[x], k - 1)) src.push_back(x);
    Dinic F(src.size() + snk.size() + 2); int A = src.size() + snk.size(), B = A + 1; long sup = 0, cap = 0; for (size_t i = 0; i < snk.size(); i++) { int u = wt(t[snk[i]], s[snk[i]], k); cap += u; F.add(src.size() + i, B, u); }
    for (size_t i = 0; i < src.size(); i++) { int x = src[i], u = wt(t[x], s[x], k - 1); sup += u; F.add(A, i, u); bool any = false; auto go = [&](int y) { if (id[y] >= 0 && (!mono || (t[y] >= t[x] && s[y] >= s[x]))) { F.add(i, src.size() + id[y], 1 << 20); any = true; } }; go(x); for (int m : masks) go(x ^ m); lone += !any; }
    long f = F.run(A, B); tot++; ok += f == sup; double v = double(f) / sup; if (v < worst) { worst = v; w = "T=" + str(T, T.root) + " S=" + str(S, S.root) + " R_{k-1}=" + to_string(sup) + " R_k=" + to_string(cap) + " flow=" + to_string(f); } }
  printf("n=%d k=%d r=%d mono=%d kind=%d: saturated %d of %d, sources without partner %ld, worst share %.4f %s\n", n, k, r, mono, kind, ok, tot, lone, worst, w.c_str()); }
