#pragma once
// Own engine for the counter-search on J* and M*. Leaves 0..n-1 are single leaves.
// T, S are rooted at the edge above leaf n-1. All 2^(n-1) colourings with leaf n-1 fixed are run bit-sliced (Fitch).
// Prof::a[k] = sum over ALL colourings with l(x,T)=k of (l(x,S)-k)   (exact integers)
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned long long U;
typedef vector<int> Par;  // parent array form is not used; trees are child arrays
struct Tr {
  int n;           // leaves 0..n-1; internal n..2n-3; root = child node hanging below leaf n-1
  int c[128][2];    // children of internal nodes
  int root;
};
inline int fresh(const Tr& t) { return 2 * t.n - 2; }
inline string str(const Tr& t, int v) {
  return v < t.n ? to_string(v) : "(" + str(t, t.c[v][0]) + "," + str(t, t.c[v][1]) + ")";
}
inline string str(const Tr& t) { return "(" + to_string(t.n - 1) + "," + str(t, t.root) + ")"; }
struct Prof {
  int n;
  double a[34];
};
const int MAXW = 1 << 17;
struct Engine {
  int n = 0;
  size_t W = 0;
  vector<vector<U>> lp, p, m, pl, ql;
  static vector<U> al(size_t w) { return vector<U>(w + 8); }
  void init(int n_) {
    if (n_ == n) return;
    n = n_;
    int f = n - 1;
    W = f <= 6 ? 1 : (size_t)1 << (f - 6);
    static const U pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                             0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
    lp.assign(n, vector<U>(W));
    for (int v = 0; v < f; v++)
      for (size_t i = 0; i < W; i++) lp[v][i] = v < 6 ? pat[v] : ((i >> (v - 6)) & 1 ? ~0ull : 0);
    p.assign(2 * n, vector<U>(W));
    m = p;
    for (int v = 0; v < f; v++)
      for (size_t i = 0; i < W; i++) p[v][i] = lp[v][i], m[v][i] = ~lp[v][i];
    pl.assign(5, vector<U>(W));
    ql.assign(5, vector<U>(W));
  }
  // planes: bit-sliced number of changes
  void run(const Tr& t, vector<vector<U>>& pl, int B) {
    for (int b = 0; b < B; b++) memset(pl[b].data(), 0, W * 8);
    rec(t, t.root, pl, B);
    // leaf n-1 has colour "p"
    const U* mm = m[t.root].data();
    add(mm, pl, B);
  }
  vector<U> tmp;
  void add(const U* x, vector<vector<U>>& pl, int B) {
    U *a = pl[0].data(), *b = pl[1].data(), *c = pl[2].data(), *d = pl[3].data();
    if (B == 4)
      for (size_t i = 0; i < W; i++) {
        U y = x[i], z = a[i] & y;
        a[i] ^= y;
        y = b[i] & z;
        b[i] ^= z;
        z = c[i] & y;
        c[i] ^= y;
        d[i] ^= z;
      }
    else
      for (size_t i = 0; i < W; i++) {
        U y = x[i], z = a[i] & y;
        a[i] ^= y;
        y = b[i] & z;
        b[i] ^= z;
        c[i] ^= y;
      }
  }
  void rec(const Tr& t, int v, vector<vector<U>>& pl, int B) {
    if (v < n) return;
    int x = t.c[v][0], y = t.c[v][1];
    rec(t, x, pl, B);
    rec(t, y, pl, B);
    const U *p1 = p[x].data(), *m1 = m[x].data(), *p2 = p[y].data(), *m2 = m[y].data();
    U *P = p[v].data(), *M = m[v].data();
    U *a = pl[0].data(), *b = pl[1].data(), *c = pl[2].data(), *d = pl[B == 4 ? 3 : 2].data();
    if (B == 4)
      for (size_t i = 0; i < W; i++) {
        U q = (p1[i] & m2[i]) | (m1[i] & p2[i]);
        P[i] = (p1[i] | p2[i]) & ~q;
        M[i] = (m1[i] | m2[i]) & ~q;
        U z = a[i] & q;
        a[i] ^= q;
        U w = b[i] & z;
        b[i] ^= z;
        z = c[i] & w;
        c[i] ^= w;
        d[i] ^= z;
      }
    else
      for (size_t i = 0; i < W; i++) {
        U q = (p1[i] & m2[i]) | (m1[i] & p2[i]);
        P[i] = (p1[i] | p2[i]) & ~q;
        M[i] = (m1[i] | m2[i]) & ~q;
        U z = a[i] & q;
        a[i] ^= q;
        U w = b[i] & z;
        b[i] ^= z;
        c[i] ^= w;
      }
  }
  void prof(const Tr& T, const Tr& S, Prof& r) {
    init(T.n);
    int K = n / 2, B = K < 8 ? 3 : 4;  // K <= 15 for n <= 31
    run(T, pl, B);
    run(S, ql, B);
    U tail = n - 1 < 6 ? ((1ull << (1 << (n - 1))) - 1) : ~0ull;
    r.n = n;
    for (int k = 0; k <= K; k++) {
      long long s = 0, cnt = 0, q[4] = {0, 0, 0, 0};
      const U *a = pl[0].data(), *b = pl[1].data(), *c = pl[2].data(), *d = pl[B == 4 ? 3 : 2].data();
      const U *e = ql[0].data(), *f = ql[1].data(), *g = ql[2].data(), *h = ql[B == 4 ? 3 : 2].data();
      U xa = k & 1 ? 0 : ~0ull, xb = k & 2 ? 0 : ~0ull, xc = k & 4 ? 0 : ~0ull, xd = k & 8 ? 0 : ~0ull;
      long long q0 = 0, q1 = 0, q2 = 0, q3 = 0;
      if (B == 4)
        for (size_t i = 0; i < W; i++) {
          U z = (a[i] ^ xa) & (b[i] ^ xb) & (c[i] ^ xc) & (d[i] ^ xd);
          cnt += __builtin_popcountll(z);
          q0 += __builtin_popcountll(z & e[i]);
          q1 += __builtin_popcountll(z & f[i]);
          q2 += __builtin_popcountll(z & g[i]);
          q3 += __builtin_popcountll(z & h[i]);
        }
      else
        for (size_t i = 0; i < W; i++) {
          U z = (a[i] ^ xa) & (b[i] ^ xb) & (c[i] ^ xc) & tail;
          cnt += __builtin_popcountll(z);
          q0 += __builtin_popcountll(z & e[i]);
          q1 += __builtin_popcountll(z & f[i]);
          q2 += __builtin_popcountll(z & g[i]);
        }
      s = q0 + 2 * q1 + 4 * q2 + 8 * q3;
      (void)q;
      r.a[k] = 2.0 * (double)(s - k * cnt);
    }
    for (int k = K + 1; k < 34; k++) r.a[k] = 0;
  }
};
// ---- [z^k] (1+2z)^a Delta for the smallest allowed a, orders k = 1..KM. N = leaves of the big pair, n = of this pair.
// shift = extra factor (1+2z)^b (b=1 for J*, 0 for M*)
const int KM = 61;
struct Coef {
  // weights on R_i = (sum_{l<=i+1} D_l): coefficient = sum_i R_i * [z^{k-1-i}] (1-z)(1+2z)^a  -- integer, long double
  map<pair<int, int>, vector<long double>> memo;  // (k,a)
  const vector<long double>& w(int k, int a) {
    auto& v = memo[{k, a}];
    if (v.empty()) {
      vector<long double> p(k + 1, 0);
      p[0] = 1;
      for (int i = 0; i < a; i++)
        for (int j = k; j > 0; j--) p[j] += 2 * p[j - 1];
      v.assign(k, 0);
      for (int j = 0; j < k; j++) v[j] = p[j] - (j ? p[j - 1] : 0);
    }
    return v;
  }
  void eval(const Prof& r, int N, int c, int b, vector<double>& out) {  // range N+2a >= 3k+c
    out.assign(KM + 1, 0);
    int K = r.n / 2;
    long double R[34], s = 0;
    for (int i = 0; i < K; i++) R[i] = s += r.a[i + 1];
    for (int k = 1; k <= KM; k++) {
      int d = 3 * k + c - N, a = d <= 0 ? 0 : (d + 1) / 2;
      auto& v = w(k, a + b);
      long double x = 0;
      for (int i = 0; i < K && i < k; i++) x += R[i] * v[k - 1 - i];
      out[k] = x;
    }
  }
};
// ---- tree helpers
inline Tr drop(const Tr& t, vector<int> X) {  // remove leaves, relabel in order
  Tr r;
  r.n = t.n - X.size();
  int nx = r.n;
  auto gone = [&](int v) { return find(X.begin(), X.end(), v) != X.end(); };
  auto id = [&](int v) {
    int q = v;
    for (int x : X) q -= x < v;
    return q;
  };
  function<int(int)> f = [&](int v) -> int {
    if (v < t.n) return gone(v) ? -1 : id(v);
    int a = f(t.c[v][0]), b = f(t.c[v][1]);
    if (a < 0) return b;
    if (b < 0) return a;
    r.c[nx][0] = a;
    r.c[nx][1] = b;
    return nx++;
  };
  int q = f(t.root);
  if (!gone(t.n - 1)) {
    r.root = q;
    return r;
  }
  // root leaf removed: reroot at leaf r.n-1
  vector<array<int, 3>> ad(2 * r.n + 2, {-1, -1, -1});
  auto lk = [&](int a, int b) {
    for (int& x : ad[a])
      if (x < 0) {
        x = b;
        break;
      }
    for (int& x : ad[b])
      if (x < 0) {
        x = a;
        break;
      }
  };
  for (int v = r.n; v < nx; v++)
    if (v != q) lk(v, r.c[v][0]), lk(v, r.c[v][1]);
  lk(r.c[q][0], r.c[q][1]);
  Tr o;
  o.n = r.n;
  int m = o.n;
  function<int(int, int)> g = [&](int v, int par) -> int {
    if (v < r.n) return v;
    int ch[2], k = 0;
    for (int x : ad[v])
      if (x >= 0 && x != par) ch[k++] = g(x, v);
    o.c[m][0] = ch[0];
    o.c[m][1] = ch[1];
    return m++;
  };
  o.root = g(ad[r.n - 1][0], r.n - 1);
  return o;
}
inline Tr parse(const string& s, int n) {  // any binary Newick with leaves 0..n-1
  Tr t;  // build with an auxiliary leaf n as root, then drop it
  t.n = n + 1;
  int nx = n + 1;
  size_t p = 0;
  function<int()> rd = [&]() -> int {
    if (s[p] == '(') {
      p++;
      int a = rd();
      p++;
      int b = rd();
      p++;
      t.c[nx][0] = a;
      t.c[nx][1] = b;
      return nx++;
    }
    int x = 0;
    while (p < s.size() && isdigit(s[p])) x = 10 * x + s[p++] - '0';
    return x;
  };
  t.root = rd();
  return drop(t, {n});
}
inline set<U> splits(const Tr& t) {
  set<U> r;
  function<U(int)> f = [&](int v) -> U {
    if (v < t.n) return 1ull << v;
    U x = f(t.c[v][0]) | f(t.c[v][1]);
    r.insert(x);
    return x;
  };
  f(t.root);
  return r;
}
inline bool same(const Tr& a, const Tr& b) { return splits(a) == splits(b); }
inline vector<pair<int, int>> cherries(const Tr& t) {
  vector<pair<int, int>> r;
  for (int v = t.n; v < 2 * t.n - 2; v++)
    if (t.c[v][0] < t.n && t.c[v][1] < t.n) r.push_back(minmax(t.c[v][0], t.c[v][1]));
  int x = t.root;
  if (x >= t.n)
    for (int i = 0; i < 2; i++)
      if (t.c[x][i] < t.n) r.push_back({t.c[x][i], t.n - 1});
  return r;
}
typedef mt19937_64 Rng;
inline Tr randtree(int n, Rng& g) {
  Tr t;
  t.n = n;
  t.root = 0;
  int nx = n;
  vector<int> nd = {0};
  for (int l = 1; l < n - 1; l++) {
    int v = nd[g() % nd.size()], k = nx++;
    if (t.root == v)
      t.root = k;
    else
      for (int w = n; w < k; w++)
        for (int i = 0; i < 2; i++)
          if (t.c[w][i] == v) t.c[w][i] = k;
    t.c[k][0] = v;
    t.c[k][1] = l;
    nd.push_back(k);
    nd.push_back(l);
  }
  return t;
}
// prune the subtree x (a child somewhere) and regraft it above y; returns false if impossible
inline bool spr(Tr& t, int x, int y) {
  int n = t.n, pv = -1, ps = 0;
  if (x == t.root || x == y) return false;
  for (int w = n; w < 2 * n - 2; w++)
    for (int i = 0; i < 2; i++)
      if (t.c[w][i] == x) pv = w, ps = i;
  if (pv == y) return false;
  // y inside x ?
  function<bool(int)> in = [&](int v) { return v == y || (v >= n && (in(t.c[v][0]) || in(t.c[v][1]))); };
  if (in(x)) return false;
  int sib = t.c[pv][1 - ps];
  if (sib == y) return false;
  auto repl = [&](int a, int b, int skip) {
    if (t.root == a) {
      t.root = b;
      return;
    }
    for (int w = n; w < 2 * n - 2; w++)
      if (w != skip)
        for (int i = 0; i < 2; i++)
          if (t.c[w][i] == a) {
            t.c[w][i] = b;
            return;
          }
  };
  repl(pv, sib, pv);
  repl(y, pv, pv);
  t.c[pv][0] = x;
  t.c[pv][1] = y;
  return true;
}
inline void rspr(Tr& t, Rng& g) {
  int N = 2 * t.n - 2;
  auto node = [&]() {
    for (;;) {
      int v = g() % N;
      if (v != t.n - 1) return v;
    }
  };
  for (int q = 0; q < 50; q++)
    if (spr(t, node(), node())) return;
}
inline void nni(Tr& t, Rng& g) {
  int n = t.n;
  for (int q = 0; q < 100; q++) {
    int v = n + g() % (n - 2), i = g() & 1, x = t.c[v][i];
    if (x < n) continue;
    swap(t.c[v][1 - i], t.c[x][g() & 1]);
    return;
  }
}
inline void swl(Tr& t, int a, int b) {
  for (int w = t.n; w < 2 * t.n - 2; w++)
    for (int i = 0; i < 2; i++) {
      int& x = t.c[w][i];
      x = x == a ? b : x == b ? a : x;
    }
}

// Is the leaf set I (a cherry of T, or one leaf) inside a common rooted block of T and S with more leaves than I?
// Then the gain is known: for a cherry in a block of d >= 3 leaves it is 2w F(d-3); for a leaf in a common cherry it is
// 2z Delta of the pair without that cherry, i.e. P* for a smaller pair. Such cases are skipped in all searches.
inline bool inblock(const Tr& T, const Tr& S, U I) {
  U all = (1ull << T.n) - 1;
  auto a = splits(T), b = splits(S);
  auto has = [&](const set<U>& s, U x) { return s.count(x) || s.count(all ^ x) || !(x & (x - 1)); };
  vector<U> cand;
  for (U x : a)
    for (U y : {x, all ^ x})
      if ((y & I) == I && __builtin_popcountll(y) > __builtin_popcountll(I) && __builtin_popcountll(y) <= T.n - 2) cand.push_back(y);
  for (U y : cand) {
    if (!has(b, y)) continue;
    bool ok = true;
    for (U x : a)
      for (U q : {x, all ^ x})
        if ((q & ~y) == 0 && q != y && !has(b, q)) ok = false;
    if (ok) return true;
  }
  return false;
}
