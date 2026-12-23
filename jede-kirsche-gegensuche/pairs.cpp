// J* for every cherry and M* for every leaf (outside common blocks) of the pairs "n T | S" on stdin, all k <= 61.
#include "eng.h"
int main() {
  Engine E;
  Coef C;
  string a, b, c;
  int n, cnt = 0;
  double wJ = 1e9, wM = 1e9;
  long tJ = 0, tM = 0, bad = 0;
  map<int, pair<double, double>> by;
  while (cin >> n >> a >> b >> c) {
    Tr T = parse(a, n), S = parse(c, n);
    if (same(T, S)) continue;
    cnt++;
    auto worst = [&](vector<int> X, int cc, int s) {
      Prof p, q;
      vector<double> u, v;
      E.prof(T, S, p);
      Tr A = drop(T, X), B = drop(S, X);
      if (same(A, B)) return 1e9;
      E.prof(A, B, q);
      C.eval(p, n, cc, 0, u), C.eval(q, n, cc, s, v);
      double r = 1e9;
      for (int k = 1; k <= KM; k++) {
        double tol = 1e-9 * (fabs(u[k]) + fabs(v[k]) + 1);
        if (u[k] - v[k] < -tol) {
          bad++;
          printf("VIOLATION n=%d k=%d remove %d.. gain %.0f value %.0f %s | %s\n", n, k, X[0], u[k] - v[k], u[k], str(T).c_str(), str(S).c_str());
        }
        if (k > 1 && u[k] > tol) r = min(r, (u[k] - v[k]) / u[k]);
      }
      return r;
    };
    auto& z = by.emplace(n, make_pair(1e9, 1e9)).first->second;
    for (auto& x : cherries(T))
      if (!inblock(T, S, 1ull << x.first | 1ull << x.second)) tJ++, z.first = min(z.first, worst({x.first, x.second}, 3, 1));
    for (int i = 0; i < n; i++)
      if (n <= 22 && !inblock(T, S, 1ull << i)) tM++, z.second = min(z.second, worst({i}, 2, 0));
  }
  (void)wJ, (void)wM;
  printf("%d pairs, %ld cherries, %ld leaves, violations %ld\n", cnt, tJ, tM, bad);
  for (auto& x : by) printf("  n=%d smallest gain/value J* %.4f M* %.4f\n", x.first, x.second.first, x.second.second);
}
