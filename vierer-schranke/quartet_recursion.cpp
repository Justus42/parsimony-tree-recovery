// attack on the quartet bound  A(T,S;k,a) >= sum over quartets q with T|q != S|q of c_q(T) ; c_q from the recursion
// "average over cherries" down to quartets
#include <bits/stdc++.h>
using namespace std;
typedef uint8_t u8;
int n, K, Aa;
mt19937_64 rg;
struct T {
  vector<array<int, 2>> c;
  int root;
};
string nw(const T& t, int v) { return v < n ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
void attach(T& t, int x, int l, int id) {
  t.c[id] = {x, l};
  if (x == t.root)
    t.root = id;
  else
    for (int y = n; y < 2 * n - 1; y++)
      if (y != id)
        for (int& z : t.c[y])
          if (z == x) {
            z = id;
            return;
          }
}
void desc(const T& t, int v, vector<int>& o) {
  o.push_back(v);
  if (v >= n) {
    desc(t, t.c[v][0], o);
    desc(t, t.c[v][1], o);
  }
}
T rnd(int cat) {
  T t;
  t.c.assign(2 * n - 1, {-1, -1});
  vector<int> p(n);
  iota(p.begin(), p.end(), 0);
  shuffle(p.begin(), p.end(), rg);
  t.root = p[0];
  vector<int> nd = {p[0]};
  for (int k = 1; k < n; k++) {
    int id = n + k - 1;
    int x = cat == 1 ? t.root : cat == 2 ? p[rg() % k] : nd[rg() % nd.size()];
    attach(t, x, p[k], id);
    nd.push_back(id);
    nd.push_back(p[k]);
  }
  return t;
}
void spr(T& t) {
  vector<int> all;
  desc(t, t.root, all);
  for (;;) {
    int v = all[rg() % all.size()];
    if (v == t.root) continue;
    int p = -1, g = -1;
    for (int y = n; y < 2 * n - 1; y++)
      for (int z : t.c[y])
        if (z == v) p = y;
    for (int y = n; y < 2 * n - 1; y++)
      for (int z : t.c[y])
        if (z == p) g = y;
    int s = t.c[p][0] == v ? t.c[p][1] : t.c[p][0];
    if (g < 0)
      t.root = s;
    else
      for (int& z : t.c[g])
        if (z == p) z = s;
    t.c[p] = {-1, -1};
    vector<int> o;
    desc(t, t.root, o);
    attach(t, o[rg() % o.size()], v, p);
    return;
  }
}
void swp(T& t) {
  int a = rg() % n, b = rg() % n;
  for (int y = n; y < 2 * n - 1; y++)
    for (int& z : t.c[y]) z = z == a ? b : z == b ? a : z;
}
vector<int> masks(const T& t) {
  vector<int> m(2 * n - 1);
  function<void(int)> f = [&](int v) {
    if (v < n) {
      m[v] = 1 << v;
      return;
    }
    f(t.c[v][0]);
    f(t.c[v][1]);
    m[v] = m[t.c[v][0]] | m[t.c[v][1]];
  };
  f(t.root);
  return m;
}
void fitch(const T& t, const vector<int>& xs, vector<int>& len) {
  size_t N = xs.size();
  len.assign(N, 0);
  vector<vector<u8>> s(2 * n - 1, vector<u8>(N));
  function<void(int)> f = [&](int v) {
    if (v < n) {
      for (size_t i = 0; i < N; i++) s[v][i] = 1 + (xs[i] >> v & 1);
      return;
    }
    f(t.c[v][0]);
    f(t.c[v][1]);
    auto *a = s[t.c[v][0]].data(), *b = s[t.c[v][1]].data();
    for (size_t i = 0; i < N; i++) {
      u8 q = a[i] & b[i], z = q == 0;
      len[i] += z;
      s[v][i] = q | ((a[i] | b[i]) & (u8)-z);
    }
  };
  f(t.root);
}
vector<array<int, 4>> Q;
void split(const T& t, vector<u8>& r) {  // topology of each quartet: partner of its first leaf (1,2,3)
  auto m = masks(t);
  static vector<array<int, 2>> lca;
  vector<vector<int>> d(n, vector<int>(n));
  vector<int> up(2 * n - 1, -1), dep(2 * n - 1, 0);
  function<void(int)> f = [&](int v) {
    if (v < n) return;
    for (int c : t.c[v]) {
      up[c] = v;
      dep[c] = dep[v] + 1;
      f(c);
    }
  };
  f(t.root);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
      int a = i, b = j, k = 0;
      while (a != b) {
        if (dep[a] < dep[b]) swap(a, b);
        a = up[a];
        k++;
      }
      d[i][j] = k;
    }
  r.resize(Q.size());
  for (size_t i = 0; i < Q.size(); i++) {
    auto& q = Q[i];
    int x = d[q[0]][q[1]] + d[q[2]][q[3]], y = d[q[0]][q[2]] + d[q[1]][q[3]], z = d[q[0]][q[3]] + d[q[1]][q[2]];
    r[i] = x < y && x < z ? 1 : y < z ? 2 : 3;
  }
}
struct TD {
  T t;
  vector<double> c;
  vector<u8> sp;
  vector<int> xs, tl;
  vector<double> w;
};
vector<double> co;
map<int, int> qid;
void prep(TD& d) {
  auto m = masks(d.t);
  int F = 1 << n, W = K + 1;
  vector<vector<double>> p(F);
  p[F - 1].assign(W, 0);
  p[F - 1][0] = 1;
  d.c.assign(Q.size(), 0);
  vector<vector<int>> by(n + 1);
  for (int X = 0; X < F; X++) by[__builtin_popcount(X)].push_back(X);
  for (int s = n; s > 4; s--)
    for (int X : by[s])
      if (!p[X].empty()) {
        int cs[40], nc = 0;
        for (int v = 0; v < 2 * n - 1; v++) {
          if (v == d.t.root) continue;
          int c = m[v] & X, k = __builtin_popcount(c);
          for (int o : {k == 2 ? c : 0, s - k == 2 ? X & ~c : 0})
            if (o) {
              bool z = 0;
              for (int i = 0; i < nc; i++) z |= cs[i] == o;
              if (!z) cs[nc++] = o;
            }
        }
        for (int i = 0; i < nc; i++) {
          int a = cs[i] & -cs[i], b = cs[i] ^ a;
          for (int Y : {X & ~a, X & ~b}) {
            auto& q = p[Y];
            if (q.empty()) q.assign(W, 0);
            for (int e = 0; e < W; e++) q[e] += .5 / nc * p[X][e];
          }
          int Y = X & ~cs[i];
          auto& q = p[Y];
          if (q.empty()) q.assign(W, 0);
          for (int e = 1; e < W; e++) q[e] += 2. / nc * p[X][e - 1];
        }
        vector<double>().swap(p[X]);
      }
  for (auto& u : qid)
    if (!p[u.first].empty()) {
      auto& q = p[u.first];
      double r = 0;
      for (int e = 0; e <= Aa && e <= K; e++) {
        auto g = [&](int i) { return i >= 0 ? q[i] : 0.; };
        r += co[e] * 2 * (g(K - e - 1) - g(K - e - 2));
      }
      d.c[u.second] = r;
    }
  split(d.t, d.sp);
  vector<int> all(1 << (n - 1));
  iota(all.begin(), all.end(), 0);
  vector<int> tl;
  fitch(d.t, all, tl);
  d.xs.clear();
  d.tl.clear();
  d.w.clear();
  for (size_t i = 0; i < all.size(); i++)
    if (tl[i] <= K && tl[i] >= K - Aa) {
      d.xs.push_back(all[i]);
      d.tl.push_back(tl[i]);
      d.w.push_back(co[K - tl[i]]);
    }
}
double ev(const TD& d, const T& S, double* AA = 0, double* BB = 0) {
  vector<int> s;
  fitch(S, d.xs, s);
  double A = 0, B = 0;
  for (size_t i = 0; i < s.size(); i++) A += d.w[i] * (s[i] - d.tl[i]);
  vector<u8> r;
  split(S, r);
  for (size_t i = 0; i < r.size(); i++)
    if (r[i] != d.sp[i]) B += d.c[i];
  if (AA) *AA = A, *BB = B;
  return B > 1e-9 ? A / B : 9;
}
int main(int c, char** v) {
  n = atoi(v[1]);
  K = atoi(v[2]);
  Aa = atoi(v[3]);
  double sec = atof(v[4]);
  rg.seed(atoi(v[5]));
  double x = 1;
  for (int e = 0; e <= Aa; e++) {
    co.push_back(x);
    x = x * (Aa - e) / (e + 1) * 2;
  }
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++)
      for (int e = b + 1; e < n; e++)
        for (int f = e + 1; f < n; f++) {
          qid[1 << a | 1 << b | 1 << e | 1 << f] = Q.size();
          Q.push_back({a, b, e, f});
        }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double best = 99;
  long ne = 0, neg = 0;
  double cmin = 0;
  int nt = 0;
  while (el() < sec) {
    TD d;
    d.t = rnd(rg() % 4);
    prep(d);
    nt++;
    for (double q : d.c) cmin = min(cmin, q);
    double tb = el();
    while (el() - tb < max(1., sec / 25) && el() < sec) {
      T S;
      if (rg() % 3 == 0)
        S = rnd(0);
      else {
        S = d.t;
        int r = 1 + rg() % 3;
        while (r--) spr(S);
      }
      double cur = ev(d, S);
      int bad = 0;
      while (bad < 150 && el() < sec) {
        T S2 = S;
        int r = rg() % 3;
        if (!r)
          swp(S2);
        else
          spr(S2);
        double e = ev(d, S2);
        ne++;
        neg += e < 1 - 1e-9;
        if (e < cur - 1e-12) {
          cur = e;
          bad = 0;
        } else
          bad++;
        if (e <= cur + 1e-12) S = S2;
      }
      if (cur < best - 1e-9) {
        best = cur;
        double A, B;
        ev(d, S, &A, &B);
        printf("%.5f A=%.6g W=%.6g %s %s\n", best, A, B, nw(d.t, d.t.root).c_str(), nw(S, S.root).c_str());
        fflush(stdout);
      }
    }
  }
  printf("n%d k%d a%d rho%d: T %d evals %ld below1 %ld best %.5f, min quartet weight %.3g\n", n, K, Aa,
         n + 2 * Aa - 3 * K, nt, ne, neg, best, cmin);
}
