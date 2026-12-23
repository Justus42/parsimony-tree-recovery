// P*(BEWEIS.md) for all pairs on m blocks with all block sizes in {1,2,3}.
// usage: small_blocks rows.bin pairs_m.txt [first step]     rows.bin by rows.py for n = m..3m, option "exact"
// Also counts the cases with n >= 9 and H'(1)/H(1) - (n-5)/3 < 2/15 (exact integers).
// Integers only: |h_j| < 2^31 is checked, the entries of the linear forms are below 2^85, at most 16 terms.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <vector>
using namespace std;
typedef long long ll; typedef __int128 Z;
static const int L = 16;                                             // more than the degree of Delta for n <= 30
struct Table { int rows = 0; vector<Z> w; };
static Table table_[64][L + 1];

static int cost(const vector<int>& t, const int* msg) {              // postfix, messages 1, 2 and 0 (neutral)
  int st[32], n = 0, c = 0;
  for (int x : t) if (x >= 0) st[n++] = msg[x]; else { int b = st[--n], a = st[--n]; if (a && b && a != b) { c++; st[n++] = 0; } else st[n++] = a ? a : b; }
  return c;
}

int main(int ac, char** av) {
  FILE* f = fopen(av[1], "rb"); int h[3];
  while (fread(h, 4, 3, f) == 3) { Table& t = table_[h[0]][h[1]]; t.rows = h[2]; t.w.resize((size_t)h[2] * h[1]); if (fread(t.w.data(), 16, t.w.size(), f) != t.w.size()) return 3; }
  fclose(f);
  int first = ac > 4 ? atoi(av[3]) : 0, step = ac > 4 ? atoi(av[4]) : 1, no = 0; long pairs = 0, done = 0, bad = 0, low = 0, equal = 0;
  f = fopen(av[2], "r"); char buf[4096];
  while (fgets(buf, sizeof buf, f)) {
    if (no++ % step != first) continue;
    vector<int> t[2]; int side = 0, m = 0;
    for (char* p = strtok(buf, " \n"); p; p = strtok(nullptr, " \n")) if (*p == '|') side = 1; else { t[side].push_back(atoi(p)); m = max(m, atoi(p) + 1); }
    int tot = 1; for (int i = 0; i < m; i++) tot *= 3;
    // digit 0, 1, 2 of the index = message of the block; replaced block by block by the value at size 1, 2, 3
    vector<ll> A((size_t)tot * L, 0);
    for (int x = 0; x < tot; x++) { int msg[16], y = x; for (int i = 0; i < m; i++) { msg[i] = y % 3; y /= 3; } int a = cost(t[0], msg); A[(size_t)x * L + a] = cost(t[1], msg) - a; }
    for (int i = 0, s = 1; i < m; i++, s *= 3) for (int x = 0; x < tot; x++) if (x / s % 3 == 0) {
      ll *n = &A[(size_t)x * L], *a = n + (size_t)s * L, *b = a + (size_t)s * L;
      for (int j = L - 1; j >= 0; j--) {                             // size 1: a + b;  size 2: a + b + 2z n;  size 3: size 2 + 2z size 1
        ll one = a[j] + b[j], two = one + (j ? 2 * n[j - 1] : 0), three = two + (j ? 2 * (a[j - 1] + b[j - 1]) : 0);
        a[j] = two; b[j] = three; n[j] = one;
      }
    }
    pairs++;
    for (int x = 0; x < tot; x++) {
      const ll* d = &A[(size_t)x * L]; int n = 0, y = x; for (int i = 0; i < m; i++) { n += y % 3 + 1; y /= 3; }
      ll g[L], s = 0, h1 = 0, h2 = 0; int len = 0;
      for (int j = 0; j < L; j++) { s += d[j]; g[j] = s; if (s >> 31) { puts("coefficient out of range"); return 6; } h1 += s; h2 += j * s; if (s) len = j + 1; }
      if (s) { puts("Delta(1) != 0"); return 4; }
      if (n >= 9) { ll e = 15 * h2 - (5 * n - 23) * h1; low += e < 0; equal += e == 0; }      // excess of H against 2/15, exact
      const Table& T = table_[n][len]; if (!T.rows) { printf("no table %d %d\n", n, len); return 5; }
      const Z* w = T.w.data(); bool ok = true;
      for (int r = 0; r < T.rows && ok; r++, w += len) { Z v = 0; for (int j = 0; j < len; j++) v += w[j] * g[j]; ok = v > 0; }
      done++;
      if (!ok) { bad++; printf("NOT PROVED: line %d sizes", no); for (int i = 0, z = x; i < m; i++, z /= 3) printf(" %d", z % 3 + 1); puts(""); }
    }
  }
  printf("%s [%d::%d]: %ld pairs of trees, %ld choices of sizes, %ld not proved; n >= 9: excess below 2/15: %ld, equal: %ld\n", av[2], first, step, pairs, done, bad, low, equal);
}
