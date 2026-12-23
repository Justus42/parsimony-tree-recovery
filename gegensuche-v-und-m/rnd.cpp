// rnd n samples kind seed : M' for one pair of large trees by plain random sampling with standard error.  kind 0 two independent random trees (random insertion),
// 1 two caterpillars with independent random orders, 2 caterpillar and balanced, independent labels, 3 T random and S after n/10 random nearest neighbour interchanges, 4 the same with n/2
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
using namespace std; typedef mt19937_64 Rng;
struct T { int n; vector<int> L, R, order; int root; }; // rooted, leaves 0..n-1, inner n..2n-2
static void ord(T &t) { t.order.clear(); vector<int> s{t.root}; while (!s.empty()) { int x = s.back(); s.pop_back(); if (x < t.n) continue; t.order.push_back(x); s.push_back(t.L[x]); s.push_back(t.R[x]); } reverse(t.order.begin(), t.order.end()); }
static T build(int n, int kind, Rng &r) { T t; t.n = n; t.L.assign(2 * n, -1); t.R = t.L; vector<int> p(n); for (int i = 0; i < n; i++) p[i] = i; shuffle(p.begin(), p.end(), r);
    if (kind == 1) { int a = p[0]; for (int i = 1; i < n; i++) { t.L[n + i - 1] = a; t.R[n + i - 1] = p[i]; a = n + i - 1; } t.root = a; }
    else if (kind == 2) { vector<int> q = p; int nx = n; size_t h = 0; while (q.size() - h > 1) { t.L[nx] = q[h]; t.R[nx] = q[h + 1]; h += 2; q.push_back(nx++); } t.root = q[h]; }
    else { t.root = n; t.L[n] = p[0]; t.R[n] = p[1]; vector<int *> e; for (int i = 2; i < n; i++) { int v = n + i - 1; int k = r() % (2 * i - 1); int *s; if (k == 0) s = &t.root; else { int in = (k - 1) / 2; s = (k - 1) % 2 ? &t.R[n + in] : &t.L[n + in]; } t.L[v] = *s; t.R[v] = p[i]; *s = v; } }
    ord(t); return t; }
static void nni(T &t, Rng &r) { while (true) { int v = t.n + r() % (t.n - 1); bool a = r() & 1; int &x = a ? t.L[v] : t.R[v]; int &o = a ? t.R[v] : t.L[v]; if (x < t.n) continue; swap(o, r() & 1 ? t.L[x] : t.R[x]); return; } }
int main(int, char **v) { int n = atoi(v[1]); long N = atol(v[2]) / 64; int kind = atoi(v[3]); Rng r(atoi(v[4])); T A = build(n, kind == 2 ? 1 : kind >= 3 ? 0 : kind, r), B = kind >= 3 ? A : build(n, kind, r); if (kind >= 3) { for (int i = 0; i < (kind == 3 ? n / 10 : n / 2); i++) nni(B, r); ord(B); }
    vector<uint64_t> a(2 * n), b(2 * n), la(n); double g2 = 0, g3 = 0, gm = 0; vector<array<double, 2>> bl; double c = n / 3.0; const int BL = 50; double s[BL][3] = {};
    for (long q = 0; q < N; q++) { for (int l = 0; l < n; l++) la[l] = r(); int c1[64] = {}, c2[64] = {}; auto run = [&](T &t, int *cn) { for (int l = 0; l < n; l++) { a[l] = la[l]; b[l] = ~la[l]; } uint64_t p[12] = {}; for (int x : t.order) { uint64_t i0 = a[t.L[x]] & a[t.R[x]], i1 = b[t.L[x]] & b[t.R[x]], u = ~(i0 | i1); a[x] = i0 | u; b[x] = i1 | u; for (int k = 0; u; k++) { uint64_t z = p[k] & u; p[k] ^= u; u = z; } } for (int i = 0; i < 64; i++) for (int k = 0; k < 12; k++) cn[i] += (p[k] >> i & 1) << k; }; run(A, c1); run(B, c2); double *z = s[q % BL]; for (int i = 0; i < 64; i++) { double W = c2[i] - c1[i], m = (c1[i] + c2[i]) / 2.0 - c; z[0] += W * W; z[1] += m * W * W; z[2] += W * W * W; } }
    auto val = [&](double x2, double xm, double x3) { return 3 * (xm / x2 + c - (2.0 * n - 7) / 6) - x3 / x2 / 2; }; for (auto &z : s) { g2 += z[0]; gm += z[1]; g3 += z[2]; } double sd = 0; for (auto &z : s) { double d = val(z[0], z[1], z[2]) - val(g2, gm, g3); sd += d * d; }
    printf("n=%d kind %d M' = %.3f +- %.3f   <W^2>/n = %.4f  ratio 3R'/((n-8)R) = %.5f\n", n, kind, val(g2, gm, g3), sqrt(sd / BL / (BL - 1)), g2 / (N * 64) / n, 1 + val(g2, gm, g3) / (n - 8)); }
