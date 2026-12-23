// minimise beta = A(T,S;k,a)/sum_e A(NNI_e;k,a) P_e[S wrong], harmonic leaf measure. usage n k a sec seed [mode 1:
// minimise A/sum with n unrestricted]
#include <bits/stdc++.h>
using namespace std;
int n, N;
mt19937_64 rg;
struct T {
  vector<array<int, 2>> c;
  int root;
};
string nw(const T& t, int v) { return v < n ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
typedef vector<uint8_t> By;
vector<By> st;
void f(const T& t, int v, uint8_t* r) {
  auto& s = st[v];
  if (v < n) return;
  f(t, t.c[v][0], r);
  f(t, t.c[v][1], r);
  auto* a = st[t.c[v][0]].data();
  auto* b = st[t.c[v][1]].data();
  auto* q = s.data();
  for (int x = 0; x < N; x++) {
    uint8_t i = a[x] & b[x], z = i == 0;
    r[x] += z;
    q[x] = i | ((a[x] | b[x]) & (uint8_t)-z);
  }
}
void len(const T& t, By& o) {
  o.assign(N, 0);
  f(t, t.root, o.data());
  auto* q = st[t.root].data();
  for (int x = 0; x < N; x++) o[x] += !(q[x] & 1);
}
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
T spr(const T& t) {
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
typedef array<double, 24> M;
int K, Aa;
vector<vector<double>> P;
double wt[64];
double coef(vector<double> g) {  // [z^K](1+2z)^a 2z(1-z) g
  double r = 0;
  for (int e = 0; e <= Aa && e < K; e++) {
    double b = 1;
    for (int i = 0; i < e; i++) b = b * (Aa - i) / (i + 1) * 2;
    int m = K - 1 - e;
    double v = (m < (int)g.size() ? g[m] : 0) - (m >= 1 && m - 1 < (int)g.size() ? g[m - 1] : 0);
    r += 2 * b * v;
  }
  return r;
}
map<array<int, 4>, double> cc;
double nni(array<int, 4> s) {
  sort(s.begin(), s.end());
  auto it = cc.find(s);
  if (it != cc.end()) return it->second;
  vector<double> g = {1};
  for (int x : s) {
    vector<double> h(g.size() + P[x].size() - 1);
    for (size_t i = 0; i < g.size(); i++)
      for (size_t j = 0; j < P[x].size(); j++) h[i + j] += g[i] * P[x][j];
    g = h;
  }
  return cc[s] = coef(g);
}
struct E {
  double A;
  M m[4];
};
void build(const T& t, vector<E>& out) {
  out.clear();
  vector<M> dn(2 * n), up(2 * n);
  vector<int> sz(2 * n);
  function<void(int)> g = [&](int x) {
    dn[x].fill(0);
    if (x < n) {
      dn[x][x] = 1;
      sz[x] = 1;
      return;
    }
    g(t.c[x][0]);
    g(t.c[x][1]);
    sz[x] = sz[t.c[x][0]] + sz[t.c[x][1]];
    for (int i = 0; i < n; i++) dn[x][i] = (dn[t.c[x][0]][i] + dn[t.c[x][1]][i]) / 2;
  };
  g(t.root);
  up[t.root].fill(0);
  up[t.root][0] = 1;
  function<void(int)> h = [&](int x) {
    if (x < n) return;
    for (int k = 0; k < 2; k++) {
      int y = t.c[x][k], s = t.c[x][1 - k];
      for (int i = 0; i < n; i++) up[y][i] = (up[x][i] + dn[s][i]) / 2;
      if (y >= n) {
        E e;
        e.m[0] = dn[t.c[y][0]];
        e.m[1] = dn[t.c[y][1]];
        e.m[2] = dn[s];
        e.m[3] = up[x];
        e.A = nni({sz[t.c[y][0]], sz[t.c[y][1]], sz[s], n - sz[x]});
        out.push_back(e);
      }
      h(y);
    }
  };
  h(t.root);
}
double right(const T& s, const E& e) {  // P[S has ab|cd]
  static double m[64][4];
  double p = 0;
  auto sep = [&](double* x) { p += x[0] * x[1] * (1 - x[2]) * (1 - x[3]) + (1 - x[0]) * (1 - x[1]) * x[2] * x[3]; };
  function<void(int)> g = [&](int v) {
    if (v < n) {
      for (int j = 0; j < 4; j++) m[v][j] = e.m[j][v];
      sep(m[v]);
      return;
    }
    int a = s.c[v][0], b = s.c[v][1];
    g(a);
    g(b);
    double c[4];
    for (int j = 0; j < 4; j++) {
      m[v][j] = m[a][j] + m[b][j];
      c[j] = 1 - m[v][j];
    }
    sep(m[v]);
    auto pr = [&](double* x, double* y) { p -= x[0] * x[1] * y[2] * y[3] + y[0] * y[1] * x[2] * x[3]; };
    pr(m[a], m[b]);
    pr(m[a], c);
    pr(m[b], c);
  };
  g(s.root);
  return p;
}
int main(int c, char** v) {
  n = atoi(v[1]);
  K = atoi(v[2]);
  Aa = atoi(v[3]);
  double sec = atof(v[4]);
  rg.seed(atoi(v[5]));
  N = 1 << (n - 1);
  st.resize(2 * n, By(N));
  for (int l = 0; l < n; l++)
    for (int x = 0; x < N; x++) st[l][x] = l == 0 ? 1 : (x >> (l - 1) & 1) ? 2 : 1;
  P.resize(n + 1);
  P[1] = P[2] = {1};
  for (int m = 3; m <= n; m++) {
    P[m] = P[m - 1];
    P[m].resize(max(P[m - 1].size(), P[m - 2].size() + 1));
    for (size_t i = 0; i < P[m - 2].size(); i++) P[m][i + 1] += 2 * P[m - 2][i];
  }
  for (int t = 0; t < 64; t++) {
    int e = K - t;
    double r = (e < 0 || e > Aa) ? 0 : 1;
    for (int i = 0; i < e && r; i++) r = r * (Aa - i) / (i + 1) * 2;
    wt[t] = 2 * r;
  }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double gb = 1e9;
  long ev = 0;
  By a, b;
  vector<E> es;
  auto eval = [&](const T& t, const T& s) {
    ev++;
    len(t, a);
    len(s, b);
    long d[64] = {};
    for (int x = 0; x < N; x++) d[a[x]] += (int)b[x] - a[x];
    double A = 0;
    for (int i = 0; i <= n / 2; i++) A += wt[i] * d[i];
    build(t, es);
    double q = 0;
    for (auto& e : es) {
      double w = 1 - right(s, e);
      if (w > 1e-12) q += e.A * w;
    }
    if (q < 1e-9) return 1e9;
    return A / q;
  };
  while (el() < sec) {
    T t = rnd(), s = t;
    int q = 1 + rg() % 6;
    if (rg() % 3 == 0)
      s = rnd();
    else
      while (q--) s = spr(s);
    double cur = eval(t, s);
    double te = 0.05;
    int stall = 0;
    while (el() < sec && stall < 600) {
      T t2 = t, s2 = s;
      int r = rg() % 4;
      if (r < 2)
        s2 = spr(s);
      else if (r == 2)
        t2 = spr(t);
      else {  // same swap of two leaves in both? prune in both: move leaf
        t2 = spr(t);
        s2 = spr(s);
      }
      double x = eval(t2, s2);
      if (x > 1e8) {
        stall++;
        continue;
      }
      if (x < cur - 1e-12 || (rg() % 1000) / 1000. < exp((cur - x) / te) * 0.5) {
        if (x < cur - 1e-12) stall = 0;
        t = t2;
        s = s2;
        cur = x;
      } else
        stall++;
      te = max(0.001, te * 0.997);
      if (cur < gb - 1e-9) {
        gb = cur;
        fprintf(stderr, "");
        printf("%.5f %s %s\n", gb, nw(t, t.root).c_str(), nw(s, s.root).c_str());
        fflush(stdout);
      }
    }
  }
  printf("n %d k %d a %d best %.5f evals %ld\n", n, K, Aa, gb, ev);
}
