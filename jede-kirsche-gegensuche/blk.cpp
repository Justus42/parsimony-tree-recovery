// Annealing for J* with big common blocks: m units, the last M before the root unit are common blocks with d_1..d_M
// leaves (any d), all other units are single leaves. Messages of a block: colour / other colour / undecided, weights
// x_d(z), x_d(z), y_d(z). N = total number of leaves.
// usage: blk mode m seconds seed abs d_1 ... d_M      mode J (cherry {0,1}) or M (leaf 0)
#include "eng.h"
typedef vector<double> Q;
Q mul(const Q& a, const Q& b, size_t lim) {
  Q r(min(lim, a.size() + b.size() - 1), 0);
  for (size_t i = 0; i < a.size(); i++)
    for (size_t j = 0; j < b.size() && i + j < r.size(); j++) r[i + j] += a[i] * b[j];
  return r;
}
struct Blk {
  int n, M, s;  // units, blocks, free single leaves (without the root unit)
  size_t W, w0;
  vector<vector<U>> p, m, a, b;
  vector<int> mask;
  void init(int n_, int M_) {
    n = n_, M = M_, s = n - 1 - M;
    assert(s >= 6);
    w0 = (size_t)1 << (s - 6);
    W = w0;
    int c3 = 1;
    for (int i = 0; i < M; i++) W *= 3, c3 *= 3;
    static const U pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                             0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
    p.assign(2 * n, vector<U>(W));
    m = p;
    a.assign(5, vector<U>(W)), b = a;
    mask.assign(c3, 0);
    for (int q = 0; q < c3; q++) {
      int r = q;
      for (int i = 0; i < M; i++, r /= 3)
        if (r % 3 == 2) mask[q] |= 1 << i;
    }
    for (size_t i = 0; i < W; i++) {
      size_t lo = i % w0, hi = i / w0;
      for (int v = 0; v < s; v++) p[v][i] = v < 6 ? pat[v] : ((lo >> (v - 6)) & 1 ? ~0ull : 0), m[v][i] = ~p[v][i];
      for (int j = 0; j < M; j++, hi /= 3) p[s + j][i] = hi % 3 == 0 ? ~0ull : 0, m[s + j][i] = hi % 3 == 1 ? ~0ull : 0;
    }
  }
  void rec(const Tr& t, int v, vector<vector<U>>& pl) {
    if (v < n) return;
    int x = t.c[v][0], y = t.c[v][1];
    rec(t, x, pl), rec(t, y, pl);
    const U *p1 = p[x].data(), *m1 = m[x].data(), *p2 = p[y].data(), *m2 = m[y].data();
    U *P = p[v].data(), *R = m[v].data(), *a = pl[0].data(), *b = pl[1].data(), *c = pl[2].data(), *d = pl[3].data();
    for (size_t i = 0; i < W; i++) {
      U q = (p1[i] & m2[i]) | (m1[i] & p2[i]);
      P[i] = (p1[i] | p2[i]) & ~q;
      R[i] = (m1[i] | m2[i]) & ~q;
      U z = a[i] & q;
      a[i] ^= q;
      U w = b[i] & z;
      b[i] ^= z;
      z = c[i] & w;
      c[i] ^= w;
      d[i] ^= z;
    }
  }
  void run(const Tr& t, vector<vector<U>>& pl) {
    for (int b = 0; b < 4; b++) fill(pl[b].begin(), pl[b].end(), 0);
    rec(t, t.root, pl);
    const U* x = m[t.root].data();
    U *a = pl[0].data(), *b = pl[1].data(), *c = pl[2].data(), *d = pl[3].data();
    for (size_t i = 0; i < W; i++) {
      U q = x[i], z = a[i] & q;
      a[i] ^= q;
      U w = b[i] & z;
      b[i] ^= z;
      z = c[i] & w;
      c[i] ^= w;
      d[i] ^= z;
    }
  }
  // H[mask][t] = sum of s-t (root unit fixed to one colour)
  void hist(const Tr& T, const Tr& S, vector<double>& H) {
    run(T, a), run(S, b);
    int K = n / 2 + 1;
    H.assign((size_t)16 << M, 0);
    for (size_t q = 0; q < mask.size(); q++)
      for (int k = 0; k <= K; k++) {
        const U *A = &a[0][q * w0], *B = &a[1][q * w0], *C = &a[2][q * w0], *D = &a[3][q * w0];
        const U *E = &b[0][q * w0], *F = &b[1][q * w0], *G = &b[2][q * w0], *I = &b[3][q * w0];
        U xa = k & 1 ? 0 : ~0ull, xb = k & 2 ? 0 : ~0ull, xc = k & 4 ? 0 : ~0ull, xd = k & 8 ? 0 : ~0ull;
        long long c = 0, q0 = 0, q1 = 0, q2 = 0, q3 = 0;
        for (size_t i = 0; i < w0; i++) {
          U z = (A[i] ^ xa) & (B[i] ^ xb) & (C[i] ^ xc) & (D[i] ^ xd);
          c += __builtin_popcountll(z);
          q0 += __builtin_popcountll(z & E[i]);
          q1 += __builtin_popcountll(z & F[i]);
          q2 += __builtin_popcountll(z & G[i]);
          q3 += __builtin_popcountll(z & I[i]);
        }
        H[(size_t)mask[q] * 16 + k] += (double)(q0 + 2 * q1 + 4 * q2 + 8 * q3 - k * c);
      }
  }
};
int main(int ac, char** av) {
  bool J = av[1][0] == 'J';
  int m = atoi(av[2]);
  double secs = atof(av[3]);
  Rng g(atoi(av[4]));
  int ab = atoi(av[5]);
  vector<int> d;
  for (int i = 6; i < ac; i++) d.push_back(atoi(av[i]));
  int M = d.size(), N = m - M, rm = J ? 2 : 1, c = J ? 3 : 2;
  for (int x : d) N += x;
  int k0 = max(1, (N - 12) / 3), k1 = N / 3 + 7;
  // tables: coefficient of H in [z^k](1+2z)^a
  auto table = [&](int extra) {
    vector<vector<double>> tab(k1 + 1);
    vector<Q> X, Y;
    size_t L = k1 + 2;
    for (int x : d) {
      Q a = {1}, b = {0};
      for (int i = 1; i < x; i++) {  // add one leaf: x' = x + y, y' = 2z x   (weights per colour)
        Q a2(max(a.size(), b.size()), 0), b2(a.size() + 1, 0);
        for (size_t j = 0; j < a.size(); j++) a2[j] += a[j], b2[j + 1] += 2 * a[j];
        for (size_t j = 0; j < b.size(); j++) a2[j] += b[j];
        // y' : colour + other colour: z*(x + x) for both orders is 2z*x per block pair
        a = a2, b = b2;
      }
      X.push_back(a), Y.push_back(b);
    }
    vector<Q> w(1 << M);
    for (int q = 0; q < 1 << M; q++) {
      w[q] = {1};
      for (int i = 0; i < M; i++) w[q] = mul(w[q], q >> i & 1 ? Y[i] : X[i], L);
    }
    for (int k = k0; k <= k1; k++) {
      int f = 3 * k + c - N, a = (f <= 0 ? 0 : (f + 1) / 2) + extra;
      Q e = {1};
      for (int i = 0; i < a; i++) e = mul(e, {1, 2}, L);
      tab[k].assign((size_t)16 << M, 0);
      for (int q = 0; q < 1 << M; q++) {
        Q v = mul(w[q], e, L);
        for (int t = 0; t < 16; t++)
          if (k - t >= 0 && k - t < (int)v.size()) tab[k][q * 16 + t] = v[k - t];
      }
    }
    return tab;
  };
  auto t1 = table(0), t2 = table(J ? 1 : 0);
  Blk B1, B2;
  B1.init(m, M), B2.init(m - rm, M);
  vector<double> h1, h2, best(k1 + 1, 1e9), v1(k1 + 1), v2(k1 + 1), ref(k1 + 1, 1);
  vector<string> who(k1 + 1);
  auto val = [&](const vector<double>& h, const vector<double>& t) {
    double s = 0;
    for (size_t i = 0; i < h.size(); i++) s += h[i] * t[i];
    return 2 * s;
  };
  long cnt = 0;
  int target = k1 + 1;
  auto eval = [&](const Tr& T, const Tr& S) -> double {
    if (inblock(T, S, J ? 3 : 1)) return 1e9;
    vector<int> X = J ? vector<int>{0, 1} : vector<int>{0};
    Tr A = drop(T, X), B = drop(S, X);
    if (same(A, B)) return 1e9;
    B1.hist(T, S, h1), B2.hist(A, B, h2);
    cnt++;
    double r = 1e9;
    for (int k = max(2, k0); k <= k1; k++) {
      v1[k] = val(h1, t1[k]), v2[k] = val(h2, t2[k]);
      double x = ab ? (v1[k] - v2[k]) / ref[k] : v1[k] > 0 ? (v1[k] - v2[k]) / v1[k] : -1e3;
      if (x < best[k]) best[k] = x, who[k] = str(T) + " | " + str(S);
      if (target > k1 || k == target) r = min(r, x);
    }
    return r;
  };
  auto fix = [&](Tr& T) {
    if (!J) return;
    for (int v = m; v < 2 * m - 2; v++)
      if (T.c[v][0] + T.c[v][1] == 1) return;
    spr(T, 0, 1);
  };
  {
    Tr A = randtree(m, g);
    int v = 0;
    for (int l = 1; l < m - 1; l++) A.c[m + l - 1][0] = v, A.c[m + l - 1][1] = l, v = m + l - 1;
    A.root = v;
    Tr B = A;
    swl(B, 1, 2);
    B1.hist(A, B, h1);
    if (ab)
      for (int k = max(2, k0); k <= k1; k++) ref[k] = val(h1, t1[k]);
  }
  auto T0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); };
  uniform_real_distribution<double> ud(0, 1);
  int per = 3000;
  while (el() < secs) {
    target = g() % 3 ? k1 + 1 : max(2, k0) + g() % (k1 - max(2, k0) + 1);
    Tr T = randtree(m, g), S;
    fix(T);
    S = T;
    for (int i = 0, q = 1 + g() % 6; i < q; i++) rspr(S, g);
    double cur = eval(T, S), temp = 0.06, dec = pow(0.02, 1.0 / per);
    for (int it = 0; it < per && el() < secs; it++, temp *= dec) {
      Tr A = T, B = S;
      int w = g() % 10;
      if (w < 3)
        rspr(B, g);
      else if (w < 5)
        nni(B, g);
      else if (w < 6)
        rspr(A, g);
      else if (w < 7)
        nni(A, g);
      else if (w < 8)
        swl(g() & 1 ? A : B, g() % (m - 1), g() % (m - 1));
      else if (w < 9)
        spr(B, g() % rm, g() % (m - 1));
      else {
        int x = g() % (m - 1), y = g() % (m - 1);
        spr(A, x, y), spr(B, x, y);
      }
      fix(A);
      double v = eval(A, B);
      if (v > 1e8) continue;
      if (v <= cur || ud(g) < exp((cur - v) / temp)) T = A, S = B, cur = v;
    }
  }
  printf("%s m=%d N=%d blocks", av[1], m, N);
  for (int x : d) printf(" %d", x);
  printf(" evals=%ld\n ", cnt);
  int bk = max(2, k0);
  for (int k = max(2, k0); k <= k1; k++) {
    printf(" k=%d:%.5f", k, best[k]);
    if (best[k] < best[bk]) bk = k;
  }
  printf("\n  k=%d %s\n", bk, who[bk].c_str());
}
