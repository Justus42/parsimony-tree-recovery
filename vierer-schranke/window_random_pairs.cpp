// random / near pairs: print R (half cube) ; usage n mode count seed ; T random, S = T with m random SPR moves of
// leaves/subtrees or random
#include <bits/stdc++.h>
using namespace std;
int n;
mt19937_64 rg;
typedef vector<array<int, 2>> V;
struct T {
  vector<array<int, 2>> c;
  int root;
};  // node ids 0..2n-3 ; leaves<n
string nw(const T& t, int v) { return v < n ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
T rnd() {
  T t;
  t.c.assign(2 * n - 1, {-1, -1});
  vector<int> p(n);
  iota(p.begin(), p.end(), 0);
  shuffle(p.begin() + 1, p.end(), rg);
  t.root = p[1];
  vector<int> nd = {p[1]};
  for (int k = 2; k < n; k++) {
    int id = n + k - 2;
    int x = nd[rg() % nd.size()];
    t.c[id] = {x, p[k]};
    if (x == t.root)
      t.root = id;
    else
      for (int y = n; y < id; y++)
        for (int& z : t.c[y])
          if (z == x) {
            z = id;
            goto d;
          }
  d:
    nd.push_back(id);
    nd.push_back(p[k]);
  }
  return t;
}
void sub(const T& t, int v, vector<int>& o) {
  o.push_back(v);
  if (v >= n) {
    sub(t, t.c[v][0], o);
    sub(t, t.c[v][1], o);
  }
}
T spr(T t) {  // prune subtree v (not root), regraft
  while (1) {
    vector<int> all;
    sub(t, t.root, all);
    int v = all[rg() % all.size()];
    if (v == t.root) continue;
    int p = -1;
    for (int y : all)
      if (y >= n && (t.c[y][0] == v || t.c[y][1] == v)) p = y;
    int sb = t.c[p][0] == v ? t.c[p][1] : t.c[p][0];
    T u = t;
    if (p == t.root)
      u.root = sb;
    else
      for (int y : all)
        if (y >= n && y != p)
          for (int& z : u.c[y])
            if (z == p) z = sb;
    vector<int> r;
    sub(u, u.root, r);
    int x = r[rg() % r.size()];
    u.c[p] = {x, v};
    if (x == u.root)
      u.root = p;
    else
      for (int y : r)
        if (y >= n && y != p)
          for (int& z : u.c[y])
            if (z == x) z = p;
    return u;
  }
}
int N;
vector<vector<uint8_t>> st;
void f(const T& t, int v, vector<uint8_t>& o) {
  auto& s = st[v];
  s.resize(N);
  if (v < n) {
    for (int x = 0; x < N; x++) s[x] = (x >> (v - 1) & 1) ? 2 : 1;
    return;
  }
  f(t, t.c[v][0], o);
  f(t, t.c[v][1], o);
  auto* a = st[t.c[v][0]].data();
  auto* b = st[t.c[v][1]].data();
  auto* r = o.data();
  auto* q = s.data();
  for (int x = 0; x < N; x++) {
    uint8_t i = a[x] & b[x], z = i == 0;
    r[x] += z;
    q[x] = i | ((a[x] | b[x]) & (uint8_t)-z);
  }
}
void len(const T& t, vector<uint8_t>& o) {
  o.assign(N, 0);
  f(t, t.root, o);
  auto* q = st[t.root].data();
  for (int x = 0; x < N; x++) o[x] += !(q[x] & 1);
}
int main(int c, char** v) {
  n = atoi(v[1]);
  int m = atoi(v[2]);
  double sec = atof(v[3]);
  rg.seed(atoi(v[4]));
  N = 1 << (n - 1);
  st.resize(2 * n);
  vector<uint8_t> a, b;
  auto t0 = chrono::steady_clock::now();
  while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < sec) {
    T t = rnd();
    len(t, a);
    for (int rep = 0; rep < 6; rep++) {
      T s;
      if (m == 0)
        s = rnd();
      else {
        s = t;
        int q = 1 + rg() % m;
        while (q--) s = spr(s);
      }
      len(s, b);
      long D[32] = {0};
      for (int x = 0; x < N; x++) D[a[x]] += (int)b[x] - a[x];
      long acc = 0;
      bool nz = 0;
      string o;
      for (int k = 1; k <= n / 2; k++) {
        acc += D[k];
        nz |= acc != 0;
        if (k < n / 2) o += to_string(acc) + " ";
      }
      if (nz) printf("%s| %s %s\n", o.c_str(), nw(t, t.root).c_str(), nw(s, s.root).c_str());
    }
  }
}
