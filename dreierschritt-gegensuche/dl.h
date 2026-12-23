// Exact advantage counts D_k(T,S) = sum over all colourings with l(x,T)=k of l(x,S)-k, also after removing leaves.
// Bit-sliced Fitch pass, 512 colourings at a time (AVX-512).  Written from scratch, shares no code with the other folders.
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef unsigned u32; typedef long long ll; typedef __m512i Z;
struct Tree { // unrooted; leaves 0..n-1 (one neighbour), inner n..2n-3 (three neighbours)
  int n; int a[64][3];
  int deg(int v) const { return v < n ? 1 : 3; }
  void rep(int v, int x, int y) { for (int i = 0; i < deg(v); i++) if (a[v][i] == x) { a[v][i] = y; return; } }
};
static string str(const Tree& t, int v, int p) { if (v < t.n) return to_string(v); string s = "("; int k = 0; for (int i = 0; i < 3; i++) if (t.a[v][i] != p) { if (k++) s += ","; s += str(t, t.a[v][i], v); } return s + ")"; }
static string str(const Tree& t) { return "(0," + str(t, t.a[0][0], 0) + ")"; }
static Tree parse(const string& s) { Tree t; t.n = count(s.begin(), s.end(), ',') + 1; int c = t.n; size_t p = 0; vector<array<int, 2>> ch(2 * t.n);
  function<int()> f = [&]() -> int { if (s[p] == '(') { p++; int l = f(); p++; int r = f(); p++; ch[c] = {l, r}; return c++; } int x = 0; while (p < s.size() && isdigit(s[p])) x = 10 * x + s[p++] - '0'; return x; };
  int r = f(); vector<int> dg(2 * t.n, 0); auto con = [&](int x, int y) { t.a[x][dg[x]++] = y; t.a[y][dg[y]++] = x; };
  for (int v = t.n; v < c; v++) if (v != r) for (int y : ch[v]) con(v, y); con(ch[r][0], ch[r][1]); return t; }
struct Ops { int m; vector<array<int, 2>> o; }; // slots 0..m-1 leaves (slot 0 = root leaf), then one slot per op
static Ops ops(const Tree& t, u32 del) { Ops r; vector<int> id(t.n, -1); int m = 0; for (int i = 0; i < t.n; i++) if (!(del >> i & 1)) id[i] = m++; r.m = m; int root = 0; while (del >> root & 1) root++;
  function<int(int, int)> f = [&](int v, int p) -> int { if (v < t.n) return id[v]; int q[2], k = 0; for (int i = 0; i < 3; i++) if (t.a[v][i] != p) { int x = f(t.a[v][i], v); if (x >= 0) q[k++] = x; } if (k == 0) return -1; if (k == 1) return q[0]; r.o.push_back({q[0], q[1]}); return m + (int)r.o.size() - 1; };
  int top = f(t.a[root][0], root); r.o.push_back({top, 0}); return r; }
static vector<vector<double>> AK; // AK[n][k] = number of colourings of n leaves with length k
static void initA(int n) { AK.assign(n + 1, {}); vector<double> p = {1}, e = {0}; auto add = [](vector<double>& r, const vector<double>& x, int sh, double c) { if (r.size() < x.size() + sh) r.resize(x.size() + sh, 0); for (size_t i = 0; i < x.size(); i++) r[i + sh] += c * x[i]; };
  for (int d = 1; d < n; d++) { vector<double> z; add(z, p, 0, 2); add(z, e, 0, 2); add(z, p, 1, 2); z.resize(24, 0); AK[d + 1] = z; vector<double> p2, e2; add(p2, p, 0, 1); add(p2, e, 0, 1); add(e2, p, 1, 2); p = p2; e = e2; } }
// note: joining a leaf (p=1,e=0): p' = p+e, e' = 2zp
typedef array<double, 16> Dv;
static inline void addp(Z* c, int B, Z x) { for (int b = 0; b < B; b++) { Z y = _mm512_and_si512(c[b], x); c[b] = _mm512_xor_si512(c[b], x); x = y; } }
static void evalD(const Tree& T, const Tree& S, u32 del, Dv& D) {
  D.fill(0); int m = T.n - __builtin_popcount(del); if (m < 4) return; Ops A = ops(T, del), B = ops(S, del); m = A.m; int free = m - 1; ll N = free <= 9 ? 1 : 1ll << (free - 9); int KM = m / 2, BP = KM < 4 ? 2 : KM < 8 ? 3 : 4;
  static const unsigned long long pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  Z a[64], b[64]; const Z one = _mm512_set1_epi64(-1), zero = _mm512_setzero_si512(); a[0] = one; b[0] = zero;
  for (int i = 1; i < m; i++) { if (i <= 6) a[i] = _mm512_set1_epi64(pat[i - 1]); else if (i <= 9) { alignas(64) unsigned long long q[8]; for (int j = 0; j < 8; j++) q[j] = (j >> (i - 7)) & 1 ? ~0ull : 0; a[i] = _mm512_load_si512(q); } else a[i] = zero; b[i] = _mm512_xor_si512(a[i], one); }
  Z valid = one; if (free < 9) { alignas(64) unsigned long long q[8] = {0}; for (int j = 0; j < (1 << free); j++) q[j / 64] |= 1ull << (j % 64); valid = _mm512_load_si512(q); }
  static thread_local Z acc[16][4]; for (int k = 0; k <= KM; k++) for (int p = 0; p < BP; p++) acc[k][p] = zero;
  auto pass = [&](const Ops& O, Z* c) { for (int i = 0; i < BP; i++) c[i] = zero; int s = m; for (auto& o : O.o) { Z ia = _mm512_and_si512(a[o[0]], a[o[1]]), ib = _mm512_and_si512(b[o[0]], b[o[1]]); Z cf = _mm512_ternarylogic_epi64(ia, ib, ib, 0x03); a[s] = _mm512_or_si512(ia, cf); b[s] = _mm512_or_si512(ib, cf); s++; addp(c, BP, cf); } };
  for (ll w = 0; w < N; w++) { if (w) { int f = __builtin_ctzll(w); int i = 10 + f; a[i] = _mm512_xor_si512(a[i], one); b[i] = _mm512_xor_si512(b[i], one); } // Gray code
    Z t[4], s[4]; pass(A, t); pass(B, s);
    for (int k = 1; k <= KM; k++) { Z M = valid; for (int p = 0; p < BP; p++) M = _mm512_and_si512(M, k >> p & 1 ? t[p] : _mm512_xor_si512(t[p], one)); for (int p = 0; p < BP; p++) acc[k][p] = _mm512_add_epi64(acc[k][p], _mm512_popcnt_epi64(_mm512_and_si512(M, s[p]))); } }
  for (int k = 1; k <= KM; k++) { ll x = 0; for (int p = 0; p < BP; p++) x += (ll)_mm512_reduce_add_epi64(acc[k][p]) << p; D[k] = 2. * x - k * AK[m][k]; } }
// rows: c_k(P) = [z^k](1+2z)^a P for the smallest a>=0 with n+2a>=3k+3, k=1..K; two more rows: limits k->infinity (e=0 and e=1)
struct Rows { int n, K; vector<Dv> w; 
  void init(int n_, int K_) { n = n_; K = K_; w.clear(); for (int k = 1; k <= K; k++) { int a = max(0, (3 * k + 3 - n + 1) / 2); Dv r; r.fill(0); long double tot = 0; vector<long double> q(16, 0); for (int j = 1; j < 16 && j <= k; j++) { int i = k - j; if (i > a) continue; long double c = expl(lgammal(a + 1) - lgammal(i + 1) - lgammal(a - i + 1) + i * logl(2)); if (a < 60) { c = 1; for (int y = 0; y < i; y++) c = c * (a - y) / (y + 1); c = roundl(c) * powl(2, i); } q[j] = c; tot = max(tot, c); } for (int j = 0; j < 16; j++) r[j] = q[j] / tot; w.push_back(r); }
    for (int e = 0; e < 2; e++) { Dv r; r.fill(0); // R_j = sum_{i<=j+1} D_i/2, j = 0..J-1 ; J large enough: all D sum to zero, so R_j=0 for j>=max degree
      for (int i = 1; i < 16; i++) { double s = 0; for (int j = i - 1; j < 14; j++) s += 3. * j - (n - 8 - e); r[i] = s / 2; } w.push_back(r); } }
  double val(int r, const Dv& P) const { double s = 0; for (int j = 1; j < 16; j++) s += w[r][j] * P[j]; return s; } };
static void leavesides(const Tree& t, int v, int p, vector<int>& o) { if (v < t.n) { o.push_back(v); return; } for (int i = 0; i < 3; i++) if (t.a[v][i] != p) leavesides(t, t.a[v][i], v, o); }
static vector<array<int, 2>> cherries(const Tree& t) { vector<array<int, 2>> r; for (int v = t.n; v < 2 * t.n - 2; v++) { int l[3], k = 0; for (int i = 0; i < 3; i++) if (t.a[v][i] < t.n) l[k++] = t.a[v][i]; if (k == 2) r.push_back({l[0], l[1]}); if (k == 3) { r.push_back({l[0], l[1]}); } } return r; }
static set<u32> clusters(const Tree& t) { set<u32> r; u32 full = (t.n == 32 ? ~0u : (1u << t.n) - 1); function<u32(int, int)> f = [&](int v, int p) -> u32 { u32 m = 0; if (v < t.n) m = 1u << v; else for (int i = 0; i < 3; i++) if (t.a[v][i] != p) m |= f(t.a[v][i], v); r.insert(m); r.insert(full ^ m); return m; }; f(t.a[0][0], 0); return r; }
// a common subtree with >= 3 leaves (same cluster, same shape inside): the step holds there with equality or by induction, so such pairs are skipped
static bool trivial(const set<u32>& cT, const set<u32>& cS, int n) { for (u32 c : cT) if (__builtin_popcount(c) >= 3 && __builtin_popcount(c) <= n - 3 && cS.count(c)) { bool same = true; for (u32 d : cT) if ((d & c) == d && !cS.count(d)) { same = false; break; } if (same) return true; } return false; }
static Tree rnd(int n, mt19937& g) { Tree t; t.n = n; int c = n; t.a[c][0] = 0; t.a[c][1] = 1; t.a[c][2] = 2; t.a[0][0] = t.a[1][0] = t.a[2][0] = c; c++; for (int l = 3; l < n; l++) { vector<pair<int, int>> e; auto dg = [&](int v) { return v < n ? 1 : 3; }; for (int v = 0; v < c; v++) if (v < l || v >= n) for (int i = 0; i < dg(v); i++) if (t.a[v][i] > v) e.push_back({v, t.a[v][i]}); auto [x, y] = e[g() % e.size()]; t.rep(x, y, c); t.rep(y, x, c); t.a[c][0] = x; t.a[c][1] = y; t.a[c][2] = l; t.a[l][0] = c; c++; } return t; }
static void shuffle_labels(Tree& t, mt19937& g) { vector<int> p(t.n); iota(p.begin(), p.end(), 0); shuffle(p.begin(), p.end(), g); Tree o = t; auto m = [&](int v) { return v < t.n ? p[v] : v; }; for (int v = 0; v < 2 * t.n - 2; v++) for (int i = 0; i < t.deg(v); i++) t.a[m(v)][i] = m(o.a[v][i]); }
static bool spr(Tree& t, mt19937& g, int maxd = 99) { int n = t.n; for (int tr = 0; tr < 50; tr++) { int v = n + g() % (n - 2), i = g() % 3, s = t.a[v][i], x = t.a[v][(i + 1) % 3], y = t.a[v][(i + 2) % 3]; if (x < n && y < n) continue; Tree o = t; t.rep(x, v, y); t.rep(y, v, x); vector<array<int, 3>> e; function<void(int, int, int)> f = [&](int p, int q, int d) { if (d > 0 && d <= maxd) e.push_back({p, q, d}); for (int j = 0; j < t.deg(q); j++) if (t.a[q][j] != p) f(q, t.a[q][j], d + 1); }; f(x, y, 0); for (int j = 0; j < t.deg(x); j++) if (t.a[x][j] != y) f(x, t.a[x][j], 1); if (e.empty()) { t = o; continue; } auto q = e[g() % e.size()]; t.rep(q[0], q[1], v); t.rep(q[1], q[0], v); t.a[v][0] = s; t.a[v][1] = q[0]; t.a[v][2] = q[1]; return true; } return false; }
static void swapl(Tree& t, int x, int y) { int p = t.a[x][0], q = t.a[y][0]; if (p == q) return; t.rep(p, x, y); t.rep(q, y, x); t.a[x][0] = q; t.a[y][0] = p; }
