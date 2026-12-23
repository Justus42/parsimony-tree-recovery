// For all (or a random share of) pairs with n leaves: how much larger is F_j(T,S) than F_j after removing the best passing cherry?
// Also for F_j / r, where r is the number of edges of T missing in S.   usage: step n share
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u;
const int J = 40;
int n;
struct Tree { int L[40], R[40], root; } cur;
double coef(double e, int k) { if (!k) return 1; double v = e; for (int i = 2; i <= k; i++) v /= i; for (int i = 1; i < k; i++) v *= 3 * k + e - 2 * i; return v; }
double UT[20][12][J];
int fitch(const Tree &t, int v, u x, u gone, int &c) {
  if (v < n) return gone >> v & 1 ? 3 : (x >> v & 1 ? 2 : 1);
  int a = fitch(t, t.L[v], x, gone, c), b = fitch(t, t.R[v], x, gone, c);
  if (a & b) return a & b;
  c++; return a | b;
}
int len(const Tree &t, u x, u gone) { int c = 0, a = fitch(t, t.root, x, gone, c), l = gone & 1 ? 3 : (x & 1 ? 2 : 1); return c + !(a & l); }
template <class F> void gen(int k, F f) {
  if (k == n) { f(); return; }
  int nn = n + k - 2; vector<int> nodes;
  function<void(int)> rec = [&](int v) { nodes.push_back(v); if (v >= n) { rec(cur.L[v]); rec(cur.R[v]); } };
  rec(cur.root);
  for (int v : nodes) {
    int *where = &cur.root;
    for (int q : nodes) if (q >= n) { if (cur.L[q] == v) where = &cur.L[q]; if (cur.R[q] == v) where = &cur.R[q]; }
    cur.L[nn] = v; cur.R[nn] = k; *where = nn;
    gen(k + 1, f);
    *where = v;
  }
}
string shape() {
  vector<vector<int>> adj(2 * n);
  auto add = [&](int a, int b) { adj[a].push_back(b); adj[b].push_back(a); };
  add(0, cur.root);
  function<void(int)> r = [&](int x) { if (x >= n) { add(x, cur.L[x]); add(x, cur.R[x]); r(cur.L[x]); r(cur.R[x]); } };
  r(cur.root);
  function<string(int, int)> h = [&](int x, int p) { vector<string> c; for (int y : adj[x]) if (y != p) c.push_back(h(y, x)); sort(c.begin(), c.end()); string s = "("; for (auto &q : c) s += q; return s + ")"; };
  string b; for (int i = 0; i < n; i++) { string s = h(i, -1); if (b.empty() || s < b) b = s; } return b;
}
struct Side { u gone; int m; vector<u> xs, edges; vector<int> t; };
Side side(const Tree &T, u gone) {
  Side s; s.gone = gone; s.m = n - __builtin_popcount(gone);
  u full = ((1u << n) - 1) & ~gone, low = full & -full;
  for (u x = full; x; x = (x - 1) & full) if (!(x & low)) { int l = len(T, x, gone); s.xs.push_back(x); s.t.push_back(l); if (l == 1) s.edges.push_back(x); }
  return s;
}
int lead(const Side &s, const Tree &S, double *F) {
  double D[13] = {0}, Q[12], h = 0; int r = 0;
  for (size_t i = 0; i < s.xs.size(); i++) { int l = len(S, s.xs[i], s.gone); D[s.t[i]] += l - s.t[i]; r += s.t[i] == 1 && l > 1; }
  for (int k = 1; k <= 12; k++) { h += D[k]; Q[k - 1] = h; }
  for (int j = 0; j < J; j++) { F[j] = 0; for (int i = 0; i <= min(j, 11); i++) F[j] += Q[i] * UT[s.m][i][j - i]; }
  return r;
}
int main(int c, char **v) {
  n = atoi(v[1]); double share = atof(v[2]); mt19937 g(1); uniform_real_distribution<double> U(0, 1);
  for (int m = 4; m <= n; m++) for (int i = 0; i < 12; i++) for (int k = 0; k < J; k++) UT[m][i][k] = coef(3 * i + 8 - m, k);
  cur.root = 1; set<string> seen; vector<Tree> shapes;
  gen(2, [&] { if (seen.insert(shape()).second) shapes.push_back(cur); });
  vector<pair<Side, vector<Side>>> X; u full = (1u << n) - 1;
  for (auto &T : shapes) { Side a = side(T, 0); vector<Side> ch; for (u x : a.edges) { u y = __builtin_popcount(x) == 2 ? x : __builtin_popcount(full & ~x) == 2 ? full & ~x : 0; if (y) ch.push_back(side(T, y)); } X.push_back({a, ch}); }
  vector<double> plain(J, 1e300), per(J, 1e300), low(J, 1e300); long count = 0;
  gen(2, [&] {
    if (share < 1 && U(g) > share) return;
    Tree S = cur;
    for (auto &q : X) {
      double F[J], G[J]; int r = lead(q.first, S, F); if (!r) continue;
      vector<double> a(J, -1), b(J, -1); bool any = false;
      for (auto &h : q.second) { int rr = lead(h, S, G); if (!rr || *min_element(G, G + J) <= 1e-9) continue; any = true;
        for (int j = 0; j < J; j++) { a[j] = max(a[j], F[j] / G[j]); b[j] = max(b[j], F[j] / G[j] * rr / r); } }
      count++;
      for (int j = 0; j < J; j++) { low[j] = min(low[j], F[j] / r); if (any) { plain[j] = min(plain[j], a[j]); per[j] = min(per[j], b[j]); } }
    }
  });
  printf("n = %d, %zu shapes of T, %ld pairs\n", n, X.size(), count);
  for (int j : {0, 1, 2, 3, 4, 5, 6, 8, 12, 20, 39}) printf("order %2d: min F/r = %-9.4g min over pairs, best cherry: F/F' = %.3f, (F/r)/(F'/r') = %.3f\n", j, low[j], plain[j], per[j]);
}
