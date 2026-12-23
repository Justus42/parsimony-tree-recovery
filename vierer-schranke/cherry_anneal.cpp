// fast attack on inequality (I), all blocks single leaves. T'' rooted at the place of the cherry {i,j}; S has leaves
// 0..m-1, i=m, j=m+1. (I): [z^k](1+2z)^a (Delta(T,S) - 1/2 Delta(T-i,S-i) - 1/2 Delta(T-j,S-j) - 2z Delta(T-ij,S-ij))
// >= 0 for n+2a >= 3k+3
#include <bits/stdc++.h>
using namespace std;
typedef uint8_t u8;
int m, N, K, Aa;
mt19937_64 rg;
struct T {
  vector<array<int, 2>> c;
  int root, M;
};
string nw(const T& t, int v) { return v < t.M ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
void attach(T& t, int x, int l, int id) {
  t.c[id] = {x, l};
  if (x == t.root)
    t.root = id;
  else
    for (int y = t.M; y < 2 * t.M - 1; y++)
      if (y != id)
        for (int& z : t.c[y])
          if (z == x) {
            z = id;
            return;
          }
}
void desc(const T& t, int v, vector<int>& o) {
  o.push_back(v);
  if (v >= t.M) {
    desc(t, t.c[v][0], o);
    desc(t, t.c[v][1], o);
  }
}
T rnd(int M) {
  T t;
  t.M = M;
  t.c.assign(2 * M - 1, {-1, -1});
  vector<int> p(M);
  iota(p.begin(), p.end(), 0);
  shuffle(p.begin(), p.end(), rg);
  t.root = p[0];
  vector<int> nd = {p[0]};
  for (int k = 1; k < M; k++) {
    int id = M + k - 1;
    attach(t, nd[rg() % nd.size()], p[k], id);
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
    for (int y = t.M; y < 2 * t.M - 1; y++)
      for (int z : t.c[y])
        if (z == v) p = y;
    for (int y = t.M; y < 2 * t.M - 1; y++)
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
void swp(T& t, int M) {
  int a = rg() % M, b = rg() % M;
  for (int y = t.M; y < 2 * t.M - 1; y++)
    for (int& z : t.c[y]) z = z == a ? b : z == b ? a : z;
}
vector<vector<u8>> lf, buf;
void fitch(const T& t, vector<u8>& len, vector<u8>& top) {
  len.assign(N, 0);
  function<const u8*(int)> f = [&](int v) -> const u8* {
    if (v < t.M) return lf[v].data();
    const u8 *a = f(t.c[v][0]), *b = f(t.c[v][1]);
    u8 *s = buf[v].data(), *l = len.data();
    for (int y = 0; y < N; y++) {
      u8 i = a[y] & b[y], z = i == 0;
      l[y] += z;
      s[y] = i | ((a[y] | b[y]) & (u8)-z);
    }
    return s;
  };
  const u8* r = f(t.root);
  top.assign(r, r + N);
}
double W[64];
int dist(const T& t, int a, int b) {
  vector<int> up(2 * t.M - 1, -1);
  function<void(int)> f = [&](int v) {
    if (v >= t.M)
      for (int c : t.c[v]) {
        up[c] = v;
        f(c);
      }
  };
  f(t.root);
  map<int, int> h;
  int d = 0;
  for (int v = a; v >= 0; v = up[v]) h[v] = d++;
  d = 0;
  for (int v = b;; v = up[v], d++)
    if (h.count(v)) return d + h[v] - (v == t.root);
}
int MIND = 0;
double ev(const T& t, const T& S, double* lv = 0) {
  if (dist(S, m, m + 1) < MIND) return 9;
  static vector<u8> tau, r, s[4], x;
  fitch(t, tau, r);
  for (int c = 0; c < 4; c++) {
    fill(lf[m].begin(), lf[m].end(), 1 + (c & 1));
    fill(lf[m + 1].begin(), lf[m + 1].end(), 1 + (c >> 1));
    fitch(S, s[c], x);
  }
  double L = 0, P = 0;
  for (int y = 0; y < N; y++) {
    int e = tau[y];
    if (e > K || e < K - Aa - 1) continue;
    int aa = s[0][y], ba = s[1][y], ab = s[2][y], bb = s[3][y], v = min(min(aa, bb), min(ab, ba));
    double g = (aa - .5 * min(aa, ab) - .5 * min(aa, ba)) * W[1 + K - e - (r[y] == 2)] +
               (bb - .5 * min(bb, ab) - .5 * min(bb, ba)) * W[1 + K - e - (r[y] == 1)];
    double u = (2 - (ab - v) - (ba - v)) * W[1 + K - 1 - e];
    L += g - u;
    P += g + max(0., -u);
  }
  if (lv) *lv = 2 * L;
  return P > 0 && fabs(L) > 1e-9 ? L / P : 9;
}
int main(int c, char** v) {
  int n = atoi(v[1]);
  m = n - 2;
  K = atoi(v[2]);
  Aa = atoi(v[3]);
  double sec = atof(v[4]);
  rg.seed(atoi(v[5]));
  if (c > 6) MIND = atoi(v[6]);
  N = 1 << (m - 1);
  memset(W, 0, sizeof W);
  double x = 1;
  for (int e = 0; e <= Aa; e++) {
    W[1 + e] = x;
    x = x * (Aa - e) / (e + 1) * 2;
  }
  lf.assign(m + 2, vector<u8>(N));
  buf.assign(2 * m + 3, vector<u8>(N));
  for (int l = 0; l < m; l++)
    for (int y = 0; y < N; y++) lf[l][y] = l == 0 ? 1 : 1 + (y >> (l - 1) & 1);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  double best = 9;
  long ne = 0, neg = 0;
  while (el() < sec) {
    T t = rnd(m), S = rnd(m + 2);
    if (rg() % 2) {
      function<int(int)> h = [&](int x) -> int { return x < m ? x : x + 2; };
      S.c.assign(2 * m + 3, {-1, -1});
      for (int y = m; y < 2 * m - 1; y++) S.c[y + 2] = {h(t.c[y][0]), h(t.c[y][1])};
      S.root = h(t.root);
      for (int l : {m, m + 1}) {
        vector<int> o;
        desc(S, S.root, o);
        attach(S, o[rg() % o.size()], l, m + 1 + l);
      }
    }
    // simulated annealing on the ratio
    double cur = ev(t, S), lo = cur;
    T bt = t, bS = S;
    double Tm = .03;
    int steps = 3000;
    for (int i = 0; i < steps && el() < sec; i++) {
      double te = Tm * (1 - i / (double)steps) + 1e-5;
      T t2 = t, S2 = S;
      int r = rg() % 6;
      if (r == 0)
        swp(S2, m + 2);
      else if (r == 1)
        swp(t2, m);
      else if (r < 4)
        spr(S2);
      else
        spr(t2);
      double e = ev(t2, S2);
      ne++;
      neg += e < 0;
      if (e < cur || exp((cur - e) / te) > (rg() >> 11) * 0x1p-53) {
        cur = e;
        t = t2;
        S = S2;
        if (cur < lo) {
          lo = cur;
          bt = t;
          bS = S;
        }
      }
    }
    if (lo < best) {
      best = lo;
      double l;
      ev(bt, bS, &l);
      printf("%.6f L=%.1f %s %s\n", best, l, nw(bt, bt.root).c_str(), nw(bS, bS.root).c_str());
      fflush(stdout);
    }
  }
  printf("n%d k%d a%d rho%d evals %ld negatives %ld best %.6f\n", n, K, Aa, n + 2 * Aa - 3 * K, ne, neg, best);
}
