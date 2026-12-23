// X = H'(1)/H(1) - (n-5)/3 for two caterpillars, floating point. T has the leaves in the order 0, 1, ..., n-1.
// S has a local permutation of 1..n-1, then leaf 0 at the far end (mv = 1, so no common nontrivial split) or in front (mv = 0).
// usage: caterpillar n mv seconds seed   (periodic patterns, then annealing)
#include <bits/stdc++.h>
using namespace std;
typedef array<double, 6> J;  // jets: [w][order in u=z-1]
int n;
bool mv;
static inline void mulz(J& a) {
  for (int w = 0; w < 2; w++) {
    double* p = &a[3 * w];
    p[2] += p[1];
    p[1] += p[0];
  }
}  // times (1+u)
static inline int jn(int m, int c, int& k) {
  k = 0;
  if (m == 2) return c;
  if (m == c) return m;
  k = 1;
  return 2;
}
double X(const vector<int>& p) {  // p: S order of leaves 1..n-1
  // interleave: step i: T takes leaf i, S takes p[i-1]. window colors kept in map
  map<vector<int>, J> st, nx;
  vector<int> open;
  st[{0, mv ? -1 : 0}] = J{1, 0, 0, 0, 0, 0};
  vector<char> T(n, 0), S(n, 0);
  for (int i = 1; i < n; i++)
    for (int side = 0; side < 2; side++) {
      int leaf = side ? p[i - 1] : i;
      auto it = find(open.begin(), open.end(), leaf);
      int pos = it - open.begin();
      bool known = it != open.end();
      nx.clear();
      for (auto& e : st)
        for (int c = 0; c < 2; c++) {
          if (known && e.first[2 + pos] != c) continue;
          vector<int> q = e.first;
          J v = e.second;
          if (!known)
            for (double& x : v) x *= .5;
          int k = 0;
          if (side == 0) {
            q[0] = jn(q[0], c, k);
            if (k) {
              J o = v;
              mulz(v);
              for (int j = 0; j < 3; j++) {
                v[3 + j] -= v[j];
              }
            }
          } else {
            if (q[1] == -1)
              q[1] = c;
            else {
              q[1] = jn(q[1], c, k);
              if (k)
                for (int j = 0; j < 3; j++) v[3 + j] += v[j];
            }
          }
          if (known)
            q.erase(q.begin() + 2 + pos);
          else
            q.push_back(c);
          auto& r = nx[q];
          for (int j = 0; j < 6; j++) r[j] += v[j];
        }
      if (known)
        open.erase(it);
      else
        open.push_back(leaf);
      swap(st, nx);
    }
  double d1 = 0, d2 = 0;
  for (auto& e : st) {
    J v = e.second;
    if (mv) {
      int k;
      jn(e.first[1], 0, k);
      if (k)
        for (int j = 0; j < 3; j++) v[3 + j] += v[j];
    }
    d1 += v[4];
    d2 += 2 * v[5];
  }
  // Delta=(1-z)H: Delta'(1)=-H(1), Delta''(1)=-2H'(1)
  double H = -d1, H1 = -d2 / 2;
  return H < 1e-9 ? 99 : H1 / H - (n - 5) / 3.;
}
int main(int c, char** v) {
  n = atoi(v[1]);
  mv = atoi(v[2]);
  double sec = atof(v[3]);
  mt19937 g(atoi(v[4]));
  uniform_real_distribution<double> U;
  vector<int> p(n - 1);
  iota(p.begin(), p.end(), 1);
  if (mv) printf("only leaf 0 moved: X=%.5f\n", X(p));
  vector<int> q = p;
  for (int i = 0; i + 1 < n - 1; i += 3) swap(q[i], q[i + 1]);
  printf("every third pair swapped: X=%.5f\n", X(q));
  for (int per = 2; per <= 6; per++) {
    vector<int> a(per), ba;
    iota(a.begin(), a.end(), 0);
    double b = 99;
    do {
      vector<int> r = p;
      bool ok = true;
      for (int i = 0; i + per <= n - 1; i += per)
        for (int j = 0; j < per; j++) r[i + j] = p[i + a[j]];
      double x = X(r);
      if (x < b) {
        b = x;
        ba = a;
      }
    } while (next_permutation(a.begin(), a.end()));
    printf("period %d: best X=%.5f pattern", per, b);
    for (int x : ba) printf(" %d", x);
    puts("");
    fflush(stdout);
  }
  clock_t t0 = clock();
  double best = 99;
  vector<int> bp;
  while ((clock() - t0) / 1e6 < sec) {
    vector<int> r = p;
    for (int i = 0; i < n / 2; i++) {
      int j = g() % (n - 2);
      swap(r[j], r[j + 1]);
    }
    auto ok = [&](const vector<int>& r) {
      for (int i = 0; i < n - 1; i++)
        if (abs(r[i] - 1 - i) > 3) return false;
      return true;
    };
    if (!ok(r)) continue;
    double cur = X(r);
    int N = 400;
    for (int s = 0; s < N && (clock() - t0) / 1e6 < sec; s++) {
      auto y = r;
      int j = g() % (n - 2), k = min(n - 2, j + 1 + (int)(g() % 2));
      swap(y[j], y[k]);
      if (!ok(y)) continue;
      double x = X(y);
      if (x < cur || U(g) < exp((cur - x) / (.01 * (1 - s / (double)N) + 1e-9))) {
        r = y;
        cur = x;
        if (x < best) {
          best = x;
          bp = r;
        }
      }
    }
  }
  printf("annealed: X=%.5f order", best);
  for (int x : bp) printf(" %d", x);
  puts("");
}
