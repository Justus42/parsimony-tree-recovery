// Quartet sums of one rooted block (leaf 0 = a very large common outside), normalised by lambda^n.  kind 0 = coin-flip weights, kind 1 = H-weights.
#pragma once
#include "comp.h"
static int kind; static double pd[NZ][40], hd[NZ][40], pinf[NZ], xinf[NZ], hinf[NZ];  // P_d, H_d divided by lambda^d
static void init() { initJ(); for (int i = 0; i < NZ; i++) { double L = lam[i], z = zs[i]; double p[40], h[40]; p[1] = p[2] = 1; h[0] = 1; h[1] = .5; for (int d = 3; d < 40; d++) p[d] = p[d - 1] + 2 * z * p[d - 2]; for (int d = 2; d < 40; d++) h[d] = h[d - 1] + 2 * z * h[d - 2]; p[0] = 0; for (int d = 0; d < 40; d++) pd[i][d] = p[d] / pow(L, d), hd[i][d] = h[d] / pow(L, d); pinf[i] = 1 / (2 * L - 1); hinf[i] = .5; } }
// quartet sum of one block, the outside being a very large common tree
struct Rep { int l; double c; array<double, NZ> w; };
static void quart(const Tree& T, const Tree& S, double* out) { int N = T.n; vector<array<int, 3>> sz(2 * N, {0, 0, 0}); // -1 = contains the outside
  function<int(int, int)> cnt = [&](int v, int p) -> int { if (v < N) return v ? 1 : -1; int s = 0; bool inf = false; for (int i = 0; i < 3; i++) if (T.a[v][i] != p) { int q = cnt(T.a[v][i], v); if (q < 0) inf = true; else s += q; } return inf ? -1 : s; };
  for (int v = N; v < 2 * N - 2; v++) for (int i = 0; i < 3; i++) sz[v][i] = cnt(T.a[v][i], v);
  static int d[32][32]; for (int s = 0; s < N; s++) { function<void(int, int, int)> f = [&](int v, int p, int k) { if (v < N) { d[s][v] = k; if (v != s) return; } for (int i = 0; i < S.deg(v); i++) if (S.a[v][i] != p) f(S.a[v][i], v, k + 1); }; f(s, -1, 0); }
  function<void(int, int, Rep, vector<Rep>&)> rep = [&](int v, int p, Rep r, vector<Rep>& o) { if (v < N) { r.l = v; for (int i = 0; i < NZ; i++) r.w[i] *= v ? 1 / lam[i] : pinf[i]; o.push_back(r); return; } int q[2], s[2], k = 0; for (int i = 0; i < 3; i++) if (T.a[v][i] != p) { q[k] = T.a[v][i]; s[k++] = sz[v][i]; } for (int i = 0; i < 2; i++) { Rep x = r; x.c /= 2; for (int j = 0; j < NZ; j++) x.w[j] *= s[1 - i] < 0 ? hinf[j] : hd[j][s[1 - i]]; rep(q[i], v, x, o); } };
  for (int i = 0; i < NZ; i++) out[i] = 0; Rep one; one.c = 1; one.w.fill(1);
  for (int v = N; v < 2 * N - 2; v++) for (int i = 0; i < 3; i++) { int w = T.a[v][i]; if (w < v || w < N) continue; vector<Rep> b[4]; int k = 0; array<double, NZ> P; P.fill(1); auto side = [&](int x, int skip) { for (int j = 0; j < 3; j++) if (T.a[x][j] != skip) { rep(T.a[x][j], x, one, b[k++]); for (int q = 0; q < NZ; q++) P[q] *= sz[x][j] < 0 ? pinf[q] : pd[q][sz[x][j]]; } }; side(v, w); side(w, v);
    double pr = 0; for (auto& a : b[0]) for (auto& c : b[1]) for (auto& e : b[2]) for (auto& f : b[3]) if (!(d[a.l][c.l] + d[e.l][f.l] < d[a.l][e.l] + d[c.l][f.l])) { if (kind == 0) pr += a.c * c.c * e.c * f.c; else for (int q = 0; q < NZ; q++) out[q] += a.w[q] * c.w[q] * e.w[q] * f.w[q]; } if (kind == 0) for (int q = 0; q < NZ; q++) out[q] += pr * P[q]; } }
