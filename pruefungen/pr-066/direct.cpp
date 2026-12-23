// The sums of the statement straight from the definition: every character on n leaves, once, changes by Fitch sets on the full trees.
// usage: direct own_m.txt m k n      all size vectors d_1 + ... + d_m = n, every block gets a random rooted shape
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
typedef vector<int> Tok;                        // prefix form, -1 joins
static void count_changes(const Tok& t, int n, vector<uint8_t>& out, vector<vector<uint8_t>>& buf, const vector<vector<uint8_t>>& leaf) {
  size_t N = (size_t)1 << (n - 1); memset(out.data(), 0, N); vector<const uint8_t*> st; size_t used = 0; uint8_t* c = out.data();
  for (int i = (int)t.size() - 1; i >= -1; i--) {                     // i = -1: join with the token leaf 0, which stands first
    int x = i >= 0 ? t[i] : -1;
    if (x >= 0) { st.push_back(leaf[x].data()); continue; }
    const uint8_t* a = st.back(); st.pop_back(); const uint8_t* b = st.back(); st.pop_back();
    if (used == buf.size()) buf.emplace_back(N);
    if (buf[used].size() < N) buf[used].resize(N);
    uint8_t* r = buf[used++].data();
#pragma omp simd
    for (size_t p = 0; p < N; p++) { uint8_t s = a[p] & b[p], e = s == 0; c[p] += e; r[p] = e ? 3 : s; }
    st.push_back(r);
  }
}
static Tok block(int first, int d, mt19937& g) {
  vector<Tok> v; for (int i = 0; i < d; i++) v.push_back({first + i});
  while (v.size() > 1) { swap(v[g() % v.size()], v.back()); Tok a = v.back(); v.pop_back(); size_t j = g() % v.size(); Tok r{-1}; r.insert(r.end(), a.begin(), a.end()); r.insert(r.end(), v[j].begin(), v[j].end()); v[j] = r; }
  return v[0];
}
int main(int ac, char** av) {
  int m = atoi(av[2]), k = atoi(av[3]), n = atoi(av[4]); vector<pair<Tok, Tok>> P; char line[1024]; FILE* f = fopen(av[1], "r");
  while (fgets(line, sizeof line, f)) { Tok t[2]; int side = 0; for (char* s = strtok(line, " \n"); s; s = strtok(nullptr, " \n")) if (*s == '|') side = 1; else t[side].push_back(*s == '*' ? -1 : atoi(s)); P.push_back({t[0], t[1]}); }
  vector<vector<int>> sizes; vector<int> d(m, 1);
  auto rec = [&](auto& self, int i, int left) -> void { if (i == m - 1) { d[i] = left; sizes.push_back(d); return; } for (int x = 1; x <= left - (m - 1 - i); x++) { d[i] = x; self(self, i + 1, left - x); } };
  rec(rec, 0, n);
  size_t N = (size_t)1 << (n - 1); vector<vector<uint8_t>> leaf(n, vector<uint8_t>(N));      // leaf 0 always has colour a: the other half is the mirror image
  for (int i = 0; i < n; i++) for (size_t p = 0; p < N; p++) leaf[i][p] = i && (p >> (i - 1) & 1) ? 2 : 1;
  long least = LONG_MAX, bad = 0; vector<char> neg(P.size(), 0);
#pragma omp parallel for schedule(dynamic, 4) reduction(min : least) reduction(+ : bad)
  for (size_t q = 0; q < P.size(); q++) {
    mt19937 g(q * 7 + n); vector<uint8_t> a(N), b(N); vector<vector<uint8_t>> buf;
    for (auto& s : sizes) {
      vector<Tok> bl; int first = 0; for (int x : s) { bl.push_back(block(first, x, g)); first += x; }
      Tok full[2]; for (int w = 0; w < 2; w++) { Tok& o = full[w]; o = bl[0]; for (int x : w ? P[q].second : P[q].first) if (x < 0) o.push_back(-1); else o.insert(o.end(), bl[x].begin(), bl[x].end()); }
      count_changes(full[0], n, a, buf, leaf); count_changes(full[1], n, b, buf, leaf);
      long v = 0; for (size_t p = 0; p < N; p++) v += a[p] == k ? (int)b[p] - k : 0;
      v *= 2; least = min(least, v); if (v <= 0) { bad++; neg[q] = 1; }
    }
  }
  printf("m=%d k=%d n=%d (3k%+d): %zu pairs x %zu size vectors, least difference %ld, %ld cases <= 0", m, k, n, n - 3 * k, P.size(), sizes.size(), least, bad);
  int c = 0; for (char x : neg) c += x; printf(" in %d pairs", c); if (c && c <= 12) { printf(", lines"); for (size_t q = 0; q < P.size(); q++) if (neg[q]) printf(" %zu", q + 1); } puts("");
}
