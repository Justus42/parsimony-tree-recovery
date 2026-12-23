// Transfer over (T state, S state) pairs for trees glued from common backbone and small rebuilt blocks; floating point, normalised by lambda(z)^n.
#pragma once
#include "dl.h"
static const int NZ = 14; static double zs[NZ] = {.02, .05, .1, .18, .28, .4, .55, .7, .85, .95, .99, 1 - 2e-3, 1, 1 + 2e-3}; static double lam[NZ];
typedef array<double, 18> St; // [s] = sum z^t, [9+s] = sum z^t (s-t), s = 3*T+S with 0 = {a}, 1 = {b}, 2 = both
typedef array<St, NZ> Bl;
static int fz(int a, int b, int& c) { c = 0; if (a == 2) return b; if (b == 2) return a; if (a == b) return a; c = 1; return 2; }
static int J3[9][9], JT[9][9], JS[9][9];
static double pw[NZ][16];
static void initJ() { for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) { int c, d; int t = fz(x / 3, y / 3, c), s = fz(x % 3, y % 3, d); J3[x][y] = 3 * t + s; JT[x][y] = c; JS[x][y] = d; } for (int i = 0; i < NZ; i++) { lam[i] = .5 + sqrt(.25 + 2 * zs[i]); for (int k = 0; k < 16; k++) pw[i][k] = pow(zs[i], k); } }
static St glue(const St& a, const St& b, double z) { St r; r.fill(0); for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) { double w = JT[x][y] ? z : 1, p = a[x] * b[y] * w; int s = J3[x][y]; r[s] += p; r[9 + s] += (a[9 + x] * b[y] + a[x] * b[9 + y]) * w + p * (JS[x][y] - JT[x][y]); } return r; }
// covector f on states v of one side: f(glue(v,b))
static St pull(const St& f, const St& b, double z) { St r; r.fill(0); for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) { double w = JT[x][y] ? z : 1; int s = J3[x][y]; r[x] += b[y] * w * f[s] + b[9 + y] * w * f[9 + s] + b[y] * w * (JS[x][y] - JT[x][y]) * f[9 + s]; r[9 + x] += b[y] * w * f[9 + s]; } return r; }
static double dot(const St& a, const St& b) { double s = 0; for (int i = 0; i < 18; i++) s += a[i] * b[i]; return s; }
static St closef() { St f; f.fill(0); for (int s = 0; s < 9; s++) f[9 + s] = 1; return f; } // total Delta = sum of B entries once everything is glued at one edge
static void block(const Tree& T, const Tree& S, u32 del, Bl& out) { Ops A = ops(T, del), B = ops(S, del); A.o.pop_back(); B.o.pop_back(); int m = A.m, fr = m - 1; ll N = fr <= 9 ? 1 : 1ll << (fr - 9);
  static const unsigned long long pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull, 0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  Z a[40], b[40]; const Z one = _mm512_set1_epi64(-1), zero = _mm512_setzero_si512(); for (int i = 1; i < m; i++) { if (i <= 6) a[i] = _mm512_set1_epi64(pat[i - 1]); else if (i <= 9) { alignas(64) unsigned long long q[8]; for (int j = 0; j < 8; j++) q[j] = (j >> (i - 7)) & 1 ? ~0ull : 0; a[i] = _mm512_load_si512(q); } else a[i] = zero; b[i] = _mm512_xor_si512(a[i], one); }
  Z valid = one; if (fr < 9) { alignas(64) unsigned long long q[8] = {0}; for (int j = 0; j < (1 << fr); j++) q[j / 64] |= 1ull << (j % 64); valid = _mm512_load_si512(q); }
  int KM = min(fr / 2 + 1, 7); /* at most 15 leaves */ double c0[9][8] = {{0}}, c1[9][8] = {{0}}; 
  auto pass = [&](const Ops& O, Z* c, Z* st) { for (int i = 0; i < 3; i++) c[i] = zero; int s = m; for (auto& o : O.o) { Z ia = _mm512_and_si512(a[o[0]], a[o[1]]), ib = _mm512_and_si512(b[o[0]], b[o[1]]); Z cf = _mm512_ternarylogic_epi64(ia, ib, ib, 0x03); a[s] = _mm512_or_si512(ia, cf); b[s] = _mm512_or_si512(ib, cf); s++; addp(c, 3, cf); } int t = O.o.empty() ? 1 : s - 1; st[0] = _mm512_andnot_si512(b[t], a[t]); st[1] = _mm512_andnot_si512(a[t], b[t]); st[2] = _mm512_and_si512(a[t], b[t]); };
  for (ll w = 0; w < N; w++) { if (w) { int i = 10 + __builtin_ctzll(w); a[i] = _mm512_xor_si512(a[i], one); b[i] = _mm512_xor_si512(b[i], one); } Z t[3], s[3], x[3], y[3]; pass(A, t, x); pass(B, s, y);
    for (int k = 0; k <= KM; k++) { Z M = valid; for (int p = 0; p < 3; p++) M = _mm512_and_si512(M, k >> p & 1 ? t[p] : _mm512_xor_si512(t[p], one)); if (_mm512_test_epi64_mask(M, M) == 0) continue; for (int q = 0; q < 9; q++) { Z Q = _mm512_ternarylogic_epi64(M, x[q / 3], y[q % 3], 0x80); ll n0 = _mm512_reduce_add_epi64(_mm512_popcnt_epi64(Q)); if (!n0) continue; ll u = 0; for (int p = 0; p < 3; p++) u += (ll)_mm512_reduce_add_epi64(_mm512_popcnt_epi64(_mm512_and_si512(Q, s[p]))) << p; c0[q][k] += n0; c1[q][k] += u - k * n0; } } }
  for (int i = 0; i < NZ; i++) { double nr = pow(lam[i], -fr); for (int q = 0; q < 9; q++) { double u = 0, v = 0; for (int k = 0; k <= KM; k++) { u += c0[q][k] * pw[i][k]; v += c1[q][k] * pw[i][k]; } out[i][q] = u * nr; out[i][9 + q] = v * nr; } } }
typedef array<St, NZ> Sz;
static array<St, NZ> covec(const vector<const array<St, NZ>*>& sib) { array<St, NZ> r; for (int i = 0; i < NZ; i++) { St f = closef(); for (int j = (int)sib.size() - 1; j >= 0; j--) f = pull(f, (*sib[j])[i], zs[i]); r[i] = f; } return r; }
