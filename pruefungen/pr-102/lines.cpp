// All vertices and edges of {x in R^K : D x <= s}: every choice of K-1 facets gives a line, the line is clipped by all
// facets. Input: K, N, then N rows (D, s) as doubles. Output: one line per edge: facets, then "v v" or "v ray".
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <set>
#include <omp.h>
using namespace std;
int K, N; vector<vector<double>> D; 
struct Out { vector<int> f; int e1, e2; };
int main() {
  if (scanf("%d %d", &K, &N) != 2) return 1;
  D.assign(N, vector<double>(K + 1));
  for (auto& r : D) { double m = 0; for (auto& v : r) if (scanf("%lf", &v) != 1) return 1;
    for (int i = 0; i < K; i++) m = max(m, fabs(r[i])); for (auto& v : r) v /= m; }
  vector<Out> res; long skipped = 0; double nearest = 1e9;
#pragma omp parallel for schedule(dynamic) reduction(+ : skipped) reduction(min : nearest)
  for (int first = 0; first < N; first++) {
    vector<Out> loc; int pick[8]; pick[0] = first;
    // rows[k]: k-th chosen facet reduced by the former ones, pivot column piv[k]
    double R[8][8]; int piv[8];
    auto rec = [&](auto&& self, int k) -> void {
      double* r = R[k - 1]; const vector<double>& d = D[pick[k - 1]];
      for (int j = 0; j <= K; j++) r[j] = d[j];
      for (int a = 0; a < k - 1; a++) { double c = r[piv[a]]; if (c != 0) for (int j = 0; j <= K; j++) r[j] -= c * R[a][j]; }
      int p = -1; double b = 1e-9;
      for (int j = 0; j < K; j++) if (fabs(r[j]) > b) { b = fabs(r[j]); p = j; }
      if (p < 0) { skipped++; return; }
      piv[k - 1] = p; for (int j = 0; j <= K; j++) if (j != p) r[j] /= r[p]; r[p] = 1;
      if (k < K - 1) { for (int q = pick[k - 1] + 1; q < N; q++) { pick[k] = q; self(self, k + 1); } return; }
      // line: free column c
      bool used[8] = {}; for (int a = 0; a < k; a++) used[piv[a]] = true;
      int c = 0; while (used[c]) c++;
      double x0[8] = {}, u[8] = {}; u[c] = 1;
      for (int a = k - 1; a >= 0; a--) { double s = R[a][K], t = 0;
        for (int j = 0; j < K; j++) if (j != piv[a]) { s -= R[a][j] * x0[j]; t -= R[a][j] * u[j]; }
        x0[piv[a]] = s; u[piv[a]] = t; }
      double lo = -1e300, hi = 1e300; int il = -1, ih = -1;
      for (int i = 0; i < N; i++) { bool in = false; for (int a = 0; a < k; a++) in |= pick[a] == i; if (in) continue;
        double g = D[i][K], w = 0; for (int j = 0; j < K; j++) { g -= D[i][j] * x0[j]; w += D[i][j] * u[j]; }
        if (fabs(w) < 1e-10) { if (g < -1e-13) return; continue; }
        double t = g / w; if (w > 0) { if (t < hi) hi = t, ih = i; } else if (t > lo) lo = t, il = i;
        if (lo > hi + 1e-10) return; }
      if (il >= 0 && ih >= 0) nearest = min(nearest, fabs(hi - lo));
      if (hi > lo) loc.push_back({vector<int>(pick, pick + k), il, ih});
    };
    rec(rec, 1);
#pragma omp critical
    res.insert(res.end(), loc.begin(), loc.end());
  }
  for (auto& o : res) { for (int f : o.f) printf("%d ", f); printf("%d %d\n", o.e1, o.e2); }
  fprintf(stderr, "%zu edges and rays, %ld dependent choices, shortest edge parameter %.2e\n", res.size(), skipped, nearest);
}
