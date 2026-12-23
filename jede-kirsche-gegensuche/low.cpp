// Low orders, large n (n <= 62, a = 0, n >= 3k+3): annealing on gain/value of J* for k = 2, 3 or 4.
// Merkmale with t = l(x,T) <= k are listed (sums of k edges of T), S is run over the list bit-sliced.
// usage: low n k seconds seed abs(0|1)    abs=1: minimise gain/n^(k-1) instead of gain/value
#include "eng.h"
struct List {
  vector<U> x;                  // colourings as leaf masks (leaf n-1 = 0)
  vector<vector<U>> col;        // transposed, per leaf
  size_t W;
  int n;
};
int fitch(const Tr& t, U x) {
  int c = 0;
  function<int(int)> f = [&](int v) -> int {
    if (v < t.n) return 1 << ((x >> v) & 1);
    int a = f(t.c[v][0]), b = f(t.c[v][1]);
    if (a & b) return a & b;
    c++;
    return 3;
  };
  if (!(f(t.root) & (1 << ((x >> (t.n - 1)) & 1)))) c++;
  return c;
}
// bit-sliced fitch over a list; returns sum of lengths and optionally keeps masks
struct Run {
  vector<vector<U>> p, m;
  vector<int> len;
  long long total(const Tr& t, const List& L) {
    size_t W = L.W;
    if (p.size() < 128) p.resize(128), m.resize(128);
    long long s = 0;
    function<void(int)> f = [&](int v) {
      if (v < t.n) {
        p[v] = L.col[v];
        m[v].resize(W);
        for (size_t i = 0; i < W; i++) m[v][i] = ~p[v][i];
        return;
      }
      int a = t.c[v][0], b = t.c[v][1];
      f(a), f(b);
      p[v].resize(W), m[v].resize(W);
      const U *p1 = p[a].data(), *m1 = m[a].data(), *p2 = p[b].data(), *m2 = m[b].data();
      U *P = p[v].data(), *M = m[v].data();
      long long q0 = 0;
      for (size_t i = 0; i < W; i++) {
        U q = (p1[i] & m2[i]) | (m1[i] & p2[i]);
        P[i] = (p1[i] | p2[i]) & ~q;
        M[i] = (m1[i] | m2[i]) & ~q;
        q0 += __builtin_popcountll(q);
      }
      s += q0;
    };
    f(t.root);
    for (size_t i = 0; i < W; i++) s += __builtin_popcountll(p[t.root][i]);  // leaf n-1 has colour 0
    // padding words repeat the all-0 colouring: length 0
    return s;
  }
};
vector<U> edges(const Tr& t) {
  vector<U> e;
  U top = 1ull << (t.n - 1);
  (void)top;
  function<U(int)> f = [&](int v) -> U {
    U r = v < t.n ? 1ull << v : f(t.c[v][0]) | f(t.c[v][1]);
    e.push_back(r);
    return r;
  };
  f(t.root);  // root edge = leaf n-1
  return e;   // masks avoid leaf n-1
}
void build(const Tr& t, int k, List& L) {  // all colourings with length exactly k
  auto e = edges(t);
  int m = e.size();
  vector<U> x;
  function<void(int, int, U)> go = [&](int i, int q, U y) {
    if (!q) {
      x.push_back(y);
      return;
    }
    for (int j = i; j < m; j++) go(j + 1, q - 1, y ^ e[j]);
  };
  go(0, k, 0);
  sort(x.begin(), x.end());
  x.erase(unique(x.begin(), x.end()), x.end());
  // filter
  vector<U> y;
  L.n = t.n;
  auto trans = [&](const vector<U>& x) {
    L.W = (x.size() + 63) / 64;
    L.col.assign(t.n, vector<U>(L.W, 0));
    for (size_t i = 0; i < x.size(); i++) {
      U z = x[i];
      while (z) {
        int b = __builtin_ctzll(z);
        z &= z - 1;
        L.col[b][i >> 6] |= 1ull << (i & 63);
      }
    }
  };
  if (k > 1) {
    for (U z : x)
      if (fitch(t, z) == k) y.push_back(z);
    x = y;
  }
  L.x = x;
  trans(x);
}
int main(int ac, char** av) {
  int n = atoi(av[1]), k = atoi(av[2]);
  double secs = atof(av[3]);
  Rng g(atoi(av[4]));
  int ab = ac > 5 ? atoi(av[5]) : 0;
  Run R;
  struct St {
    Tr T, S;
    shared_ptr<array<List, 3>> L;  // T,k ; T',k ; T',k-1
  };
  auto lists = [&](St& s) {
    s.L = make_shared<array<List, 3>>();
    Tr A = drop(s.T, {0, 1});
    build(s.T, k, (*s.L)[0]);
    build(A, k, (*s.L)[1]);
    build(A, k - 1, (*s.L)[2]);
  };
  long cnt = 0;
  double bestr = 1e9, besta = 1e9;
  string wr, wa;
  auto eval = [&](St& s) -> double {
    if (inblock(s.T, s.S, 3)) return 1e9;
    Tr A = drop(s.T, {0, 1}), B = drop(s.S, {0, 1});
    if (same(A, B)) return 1e9;
    cnt++;
    auto& L = *s.L;
    double D = R.total(s.S, L[0]) - (double)k * L[0].x.size();
    double D1 = R.total(B, L[1]) - (double)k * L[1].x.size();
    double D2 = R.total(B, L[2]) - (double)(k - 1) * L[2].x.size();
    double G = D - D1 - 2 * D2, r = G / D, a = G / pow(n, k - 1);
    string w;
    if (r < bestr - 1e-12) bestr = r, wr = str(s.T) + " | " + str(s.S) + "  G=" + to_string((long long)G) + " D=" + to_string((long long)D);
    if (a < besta - 1e-12) besta = a, wa = str(s.T) + " | " + str(s.S) + "  G=" + to_string((long long)G) + " D=" + to_string((long long)D);
    return ab ? a : r;
  };
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  uniform_real_distribution<double> ud(0, 1);
  auto fix = [&](Tr& T) {
    for (int v = n; v < 2 * n - 2; v++)
      if (T.c[v][0] + T.c[v][1] == 1) return;
    spr(T, 0, 1);
  };
  double T0 = ab ? 1.0 : 0.05;
  while (el() < secs) {
    St s;
    s.T = randtree(n, g);
    if (g() % 2) {  // caterpillar start
      int v = 0;
      for (int l = 1; l < n - 1; l++) {
        s.T.c[n + l - 1][0] = v;
        s.T.c[n + l - 1][1] = l;
        v = n + l - 1;
      }
      s.T.root = v;
    }
    fix(s.T);
    s.S = s.T;
    for (int i = 0, m = 1 + g() % 5; i < m; i++) rspr(s.S, g);
    lists(s);
    double cur = eval(s), temp = T0, dec = pow(0.01, 1.0 / 3000);
    for (int it = 0; it < 3000 && el() < secs; it++, temp *= dec) {
      St b = s;
      int w = g() % 20;
      bool nt = false;
      if (w < 8)
        rspr(b.S, g);
      else if (w < 12)
        nni(b.S, g);
      else if (w < 14)
        spr(b.S, g() % 2, g() % (n - 1));
      else if (w < 17)
        swl(b.S, g() % (n - 1), g() % (n - 1));
      else {
        nt = true;
        if (w == 17)
          rspr(b.T, g);
        else if (w == 18)
          nni(b.T, g);
        else {
          int x = g() % (n - 1), y = g() % (n - 1);
          spr(b.T, x, y), spr(b.S, x, y);
        }
        fix(b.T);
        lists(b);
      }
      double v = eval(b);
      if (v > 1e8) continue;
      if (v <= cur || ud(g) < exp((cur - v) / temp)) s = b, cur = v;
    }
  }
  printf("n=%d k=%d evals=%ld min gain/value=%.5f  %s\n   min gain/n^(k-1)=%.5f  %s\n", n, k, cnt, bestr, wr.c_str(), besta, wa.c_str());
}
