// The induction of ../verschmelzen/merge_fast.cpp applied to 2 Delta(S1 S2) - Delta(T1 S2) - Delta(S1 T2); only start() and main() differ.
// usage: merge_w weights.bin instances_m.txt [first step]
// Polynomials are exact (128-bit integers, overflow is checked).  Only the final test of a one-variable family uses doubles: a row counts as
// positive only if it exceeds 1e-13 times the sum of the absolute values of its terms, which is more than the rounding error can be.
// A family that is not clearly positive counts as "not proved", which can never make a wrong proof.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
using namespace std;
typedef __int128 Z;
static const Z LIMIT = (Z)1 << 118;

struct Table { int rows = 0; vector<double> w; };
static map<pair<int, int>, Table> tables;
static vector<const Table*> look;               // [n0 * 16 + I / 4]
static int n0max = 0;
static long families = 0, mergers = 0;

struct Fun {                                    // 2^f polynomials of length L
  int f, L; vector<Z> c;
  Fun(int f_, int L_) : f(f_), L(L_), c((size_t)L_ << f_, 0) {}
  Z* operator[](int q) { return &c[(size_t)q * L]; }
  const Z* operator[](int q) const { return &c[(size_t)q * L]; }
};
static void check(Z x) { if (x > LIMIT || x < -LIMIT) { puts("overflow"); exit(2); } }

static Fun trim(const Fun& F) {
  int L = 1;
  for (int q = 0; q < 1 << F.f; q++) for (int i = F.L - 1; i >= L; i--) if (F[q][i] != 0) { L = i + 1; break; }
  if (L == F.L) return F;
  Fun G(F.f, L);
  for (int q = 0; q < 1 << F.f; q++) copy(F[q], F[q] + L, G[q]);
  return G;
}
static Fun shift(const Fun& F, int i) {         // t_i -> t_i + 1
  Fun G(F.f, F.L + 1); int b = 1 << i;
  for (int q = 0; q < 1 << F.f; q++) {
    if (!(q & b)) copy(F[q | b], F[q | b] + F.L, G[q]);
    else { const Z *x = F[q], *y = F[q ^ b]; Z* g = G[q]; for (int j = 0; j < F.L; j++) { g[j] += x[j]; g[j + 1] += 2 * y[j]; check(g[j]); } check(g[F.L]); }
  }
  return trim(G);
}
static Fun shifted(Fun F, int i, int s) { while (s--) F = shift(F, i); return F; }
static Fun fix(const Fun& F, int i) {           // t_i = 0
  Fun G(F.f - 1, F.L); int low = (1 << i) - 1;
  for (int q = 0; q < 1 << G.f; q++) { const Z* s = F[(q >> i << (i + 1)) | (q & low)]; copy(s, s + F.L, G[q]); }
  return trim(G);
}
static Fun merge2(const Fun& F, int r) {        // F(2r, 2r+s) - (4z^2)^r F(0, s), s moves to the end
  Fun big = shifted(fix(shifted(F, 0, 2 * r), 0), 0, 2 * r), small = fix(F, 0);
  int f = F.f - 1, half = 1 << (f - 1); Fun G(f, max(big.L, small.L + 2 * r)); Z p = (Z)1 << (2 * r);
  for (int s = 0; s < 2; s++) for (int q = 0; q < half; q++) {
    Z* g = G[s * half + q]; const Z *x = big[q << 1 | s], *y = small[q << 1 | s];
    for (int j = 0; j < big.L; j++) g[j] = x[j];
    for (int j = 0; j < small.L; j++) { g[j + 2 * r] -= p * y[j]; check(g[j + 2 * r]); }
  }
  return trim(G);
}

static bool one(const Fun& F, int n0) {
  families++;
  if (F[0][0] < 0 || F[1][0] < 0) return false;
  Z sum = 0; for (Z x : F.c) sum += x;          // the last forward difference is a positive multiple of this
  if (sum < 0) return false;
  int I = (F.L + 3) / 4 * 4;
  if (n0 > n0max || I / 4 >= 16 || !look[n0 * 16 + I / 4]) { printf("table missing: n0 = %d, I = %d\n", n0, I); exit(2); }
  const Table& T = *look[n0 * 16 + I / 4];
  double f[128] = {0};
  for (int j = 0; j < F.L; j++) { f[j] = (double)F[0][j]; f[I + j] = (double)F[1][j]; }
  const double* w = T.w.data();
  for (int r = 0; r < T.rows; r++, w += 2 * I) {
    double s = 0, a = 0;
    for (int j = 0; j < 2 * I; j++) { double x = w[j] * f[j]; s += x; a += fabs(x); }
    if (!(s > 1e-13 * a)) return false;
  }
  return true;
}

static bool claim(const Fun& F, int n0, double loss, vector<int> lo) {   // values t_i < lo[i] are already proved
  if (F.f == 0) { if (F[0][0] < 0) return false; for (int k = 1; 3 * k + 3 <= n0; k++) if (k >= F.L || F[0][k] <= 0) return false; return true; }
  if (F.f == 1) return one(F, n0);
  static const double LOSS[4] = {0, 1.0, 0.4, 0.15};
  int r = loss + F.f - 1 <= 3.3 + 1e-9 ? 1 : 2;
  for (;; r++) {
    if (r == 4) return false;
    mergers++;
    if (claim(merge2(F, r), n0 + 4 * r, loss + LOSS[r], vector<int>(F.f - 1, 0))) break;
  }
  for (int i = 0; i < 2; i++) {
    vector<int> l2 = lo; l2.erase(l2.begin() + i);
    Fun H = shifted(F, i, lo[i]);
    for (int e = lo[i]; e < 2 * r; e++) { if (!claim(fix(H, i), n0 + e, loss, l2)) return false; H = shift(H, i); }
    lo[i] = max(lo[i], 2 * r);
  }
  return true;
}

// ---- the four sides ----
struct Msg { int root, cost; };
static Msg eval(const vector<int>& t, const int* msg) {
  int st[32], n = 0, c = 0;
  for (int x : t) if (x >= 0) st[n++] = msg[x]; else { int b = st[--n], a = st[--n]; if (a && b && a != b) { c++; st[n++] = 0; } else st[n++] = a ? a : b; }
  return {st[0], c};
}
static int glue(Msg a, Msg b) { return a.cost + b.cost + (a.root && b.root && a.root != b.root); }
static Fun start(const vector<int>* t, int m) {      // 2 Delta(S1 S2) - Delta(T1 S2) - Delta(S1 T2), weights by the cost in T1 T2
  vector<vector<long>> col(1 << m, vector<long>(m + 1, 0)); int tot = 1; for (int i = 0; i < m; i++) tot *= 3;
  for (int x = 0; x < tot; x++) {
    int msg[16], M = 0, y = x; for (int i = 0; i < m; i++) { msg[i] = y % 3; y /= 3; if (msg[i]) M |= 1 << i; }
    Msg t1 = eval(t[0], msg), s1 = eval(t[1], msg), t2 = eval(t[2], msg), s2 = eval(t[3], msg);
    col[M][glue(t1, t2)] += 2 * glue(s1, s2) - glue(t1, s2) - glue(s1, t2);
  }
  Fun F(m, 2 * m + 2); int all = (1 << m) - 1;
  for (int e = 0; e <= all; e++) for (int M = 0; M <= all; M++) { int rest = all & ~M; if (rest & ~e) continue; int c = __builtin_popcount(rest); for (int j = 0; j <= m; j++) F[e][j + c] += (Z)col[M][j] << c; }
  return trim(F);
}

int main(int ac, char** av) {
  FILE* f = fopen(av[1], "rb"); int h[3];
  while (fread(h, 4, 3, f) == 3) { Table t; t.rows = h[2]; t.w.resize((size_t)h[2] * 2 * h[1]); if (fread(t.w.data(), 8, t.w.size(), f) != t.w.size()) return 3; n0max = max(n0max, h[0]); tables[{h[0], h[1]}] = move(t); }
  fclose(f);
  look.assign((n0max + 1) * 16, nullptr); for (auto& t : tables) look[t.first.first * 16 + t.first.second / 4] = &t.second;
  int first = ac > 4 ? atoi(av[3]) : 0, step = ac > 4 ? atoi(av[4]) : 1, no = 0, good = 0, total = 0;
  f = fopen(av[2], "r"); char buf[4096];
  while (fgets(buf, sizeof buf, f)) {
    if (no++ % step != first) continue;
    vector<int> t[4]; int side = 0, m = 0;
    for (char* p = strtok(buf, " \n"); p; p = strtok(nullptr, " \n")) if (*p == '|') side++; else { t[side].push_back(atoi(p)); m = max(m, atoi(p) + 1); }
    bool ok = claim(start(t, m), m, 0.0, vector<int>(m, 0));
    total++; good += ok; if (!ok) { printf("NOT PROVED: line %d\n", no); fflush(stdout); }
  }
  printf("%s [%d::%d]: %d of %d instances proved, %ld one-variable families, %ld mergers\n", av[2], first, step, good, total, families, mergers);
}
