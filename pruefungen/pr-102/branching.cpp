// Step (d) with integers only. Points y in Z^8 / 2^28 (rounded, |rounding| <= 2^-29 per coordinate), account a rounded down,
// tensor R in Z / den. For every triple: a_i + a_j + a_k + sum R_abc y_ia y_jb y_kc.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <omp.h>
using namespace std;
typedef __int128 I;
const int B = 28;
static I rd() { char s[80]; if (scanf("%79s", s) != 1) exit(1); I v = 0; bool n = s[0] == '-'; for (char* c = s + n; *c; c++) v = v * 10 + (*c - '0'); return n ? -v : v; }
static int64_t fl(I a, I b) { I q = a / b; if (a % b != 0 && a < 0) q--; return (int64_t)q; }
int main() {
  int kinds = (int)rd(), n = (int)rd(), n2 = (int)rd();
  vector<int64_t> y(8 * n), a(n), z(8 * n2);
  for (int i = 0; i < n; i++) { for (int c = 0; c < 8; c++) y[c * n + i] = (int64_t)rd(); a[i] = (int64_t)rd(); }   // y by column, a in 2^-56
  for (auto& v : z) v = (int64_t)rd();
  for (int kd = 0; kd < kinds; kd++) {
    I den = rd(); static I R[8][8][8]; I sum = 0;
    for (auto& p : R) for (auto& q : p) for (auto& r : q) { r = rd(); sum += r < 0 ? -r : r; }
    int64_t low = INT64_MAX, big = 0; long triples = 0; double t0 = omp_get_wtime();
#pragma omp parallel for schedule(dynamic, 4) reduction(min : low) reduction(max : big) reduction(+ : triples)
    for (int i = 0; i < n; i++) {
      I M[8][8] = {};                                         // den * 2^28
      for (int p = 0; p < 8; p++) for (int b = 0; b < 8; b++) for (int c = 0; c < 8; c++) M[b][c] += R[p][b][c] * y[p * n + i];
      vector<int64_t> v(n);
      for (int k = 0; k < n; k++) {
        int64_t w[8], s = 0;
        for (int b = 0; b < 8; b++) { I x = 0; for (int c = 0; c < 8; c++) x += M[b][c] * y[c * n + k];
          w[b] = fl(x, den << B); s += llabs(w[b]); }           // w in 2^-28, rounded down
        big = max(big, s);                                    // |y| <= 2^28, so every partial sum is <= s 2^28 < 2^62 (checked below)
        int64_t ai = a[i] + a[k]; const int64_t *A = a.data(), *Y = y.data(); int64_t m = INT64_MAX;
#pragma omp simd reduction(min : m)
        for (int j = 0; j < n; j++) {
          int64_t t = A[j] + ai + w[0] * Y[j] + w[1] * Y[n + j] + w[2] * Y[2 * n + j] + w[3] * Y[3 * n + j] + w[4] * Y[4 * n + j]
                    + w[5] * Y[5 * n + j] + w[6] * Y[6 * n + j] + w[7] * Y[7 * n + j];
          m = min(m, t); }
        low = min(low, m); triples += n;
      }
    }
    if (big >= (int64_t)1 << 33) { puts("overflow possible"); return 1; }
    // errors: moving three points by 2^-29 per coordinate, |y| <= 1:  3 * 2^-29 * (1 + 2^-29)^2 * sum|R| / den;  w: 8 * 2^-28
    double err = 3.0001 / (1 << 29) * ((double)sum / (double)den) + 8.0 / (1 << 28);
    // parity box: derivative in eps and n eps of one arm, over all pairs of the other two (parity corners included)
    double box = 0;
    for (int pos = 0; pos < 3; pos++) for (int col = 5; col < 7; col++) {
      int64_t G = 0;
#pragma omp parallel for reduction(max : G)
      for (int j = 0; j < n2; j++) {
        I g[8] = {}; int64_t h[8];
        for (int b = 0; b < 8; b++) for (int c = 0; c < 8; c++) g[c] += (pos == 0 ? R[col][b][c] : pos == 1 ? R[b][col][c] : R[b][c][col]) * z[8 * j + b];
        for (int c = 0; c < 8; c++) h[c] = fl(g[c], den);         // 2^-28
        for (int k = 0; k < n2; k++) { I s = 0; for (int c = 0; c < 8; c++) s += (I)h[c] * z[8 * k + c]; if (s < 0) s = -s; G = max(G, (int64_t)(s >> B) + 9); }
      }
      box += (double)G / (1 << B) * (col == 5 ? 1 : 9) / 512;
    }
    printf("kind %d: %ld triples, smallest value %.6f, rounding <= %.1e, parity box <= %.6f, F >= %.6f   (%.0f s)\n", kd, triples,
           (double)low / (double)((int64_t)1 << 56), err, box, (double)low / (double)((int64_t)1 << 56) - err - box, omp_get_wtime() - t0);
    fflush(stdout);
  }
}
