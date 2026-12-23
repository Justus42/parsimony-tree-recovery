// Moments of rooted pairs (T-part, S-part) and the gluing steps, used by beam.cpp and generations.cpp.
//
// State of a rooted pair (T-part, S-part on the same leaves): for each pair of messages (u_T, u_S) the moments
//   E[1], E[t], E[t^2], E[W], E[tW], E[t^2 W]   with W = s - t, t centred at (leaves)/3, uniform characters.
// Gluing: common join (P,Q);  exchange ((P,Q),R) in T against ((P,R),Q) in S.
// e = 17/18 + (2/9)(-1/2)^n - E[tau^2 W]/E[W^2],  E[W^2] = -2 E[tau W],  tau = t - E t.
#pragma once
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <set>
#include <string>
#include <vector>
using namespace std;
#ifdef LONG
typedef long double D;
#else
typedef double D;
#endif
struct St { D m[9][8]; };                         // state 3*uT+uS; messages 0 = a, 1 = b, 2 = *
int J[3][3], C[3][3];
void init_tables() { for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { J[a][b] = a == 2 ? b : b == 2 ? a : a == b ? a : 2; C[a][b] = a != 2 && b != 2 && a != b; } }
struct Node { St s; long long n; int type; const Node *p, *q, *r; bool trivial; };
inline void addprod(const D* x, const D* y, int cT, int cS, D* z) {
    // (t1+t2+cT), (W1+W2+cS-cT)
    D a0 = x[0] * y[0], a1 = x[0] * y[1] + x[1] * y[0], a2 = x[0] * y[2] + 2 * x[1] * y[1] + x[2] * y[0];
    D b0 = x[0] * y[3] + x[3] * y[0], b1 = x[0] * y[4] + x[1] * y[3] + x[3] * y[1] + x[4] * y[0];
    D b2 = x[0] * y[5] + 2 * x[1] * y[4] + x[2] * y[3] + x[3] * y[2] + 2 * x[4] * y[1] + x[5] * y[0];
    for (int i = 0; i < cT; i++) { a2 += 2 * a1 + a0; a1 += a0; b2 += 2 * b1 + b0; b1 += b0; }
    D dW = cS - cT;
    b0 += dW * a0; b1 += dW * a1; b2 += dW * a2;
    z[0] += a0; z[1] += a1; z[2] += a2; z[3] += b0; z[4] += b1; z[5] += b2;
}
void join(const St& x, const St& y, St& z) {
    memset(&z, 0, sizeof z);
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++)
        addprod(x.m[i], y.m[j], C[i / 3][j / 3], C[i % 3][j % 3], z.m[3 * J[i / 3][j / 3] + J[i % 3][j % 3]]);
}
void exchange(const St& p, const St& q, const St& r, St& z) {      // T: ((p,q),r)   S: ((p,r),q)
    memset(&z, 0, sizeof z);
    for (int i = 0; i < 9; i++) {
        int pt = i / 3, ps = i % 3;
        for (int j = 0; j < 9; j++) {
            int qt = j / 3, qs = j % 3;
            D h[8] = {0}; int xt = J[pt][qt], c1 = C[pt][qt];
            addprod(p.m[i], q.m[j], 0, 0, h);
            for (int k = 0; k < 9; k++) {
                int rt = k / 3, rs = k % 3, ys = J[ps][rs];
                addprod(h, r.m[k], c1 + C[xt][rt], C[ps][rs] + C[ys][qs], z.m[3 * J[xt][rt] + J[ys][qs]]);
            }
        }
    }
}
void close_pair(const St& x, const St& y, long long n, D& N, D& Dn) {    // N = e * Dn, Dn = E[W^2]
    D z[8] = {0};
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++) addprod(x.m[i], y.m[j], C[i / 3][j / 3], C[i % 3][j % 3], z);
    D q = pow((D)-0.5, (D)n), mu = -(D)2 / 9 * (1 - q);                 // E t - n/3
    D t2W = z[5] - 2 * mu * z[4] + mu * mu * z[3], tW = z[4] - mu * z[3];
    Dn = -2 * tW; N = ((D)17 / 18 + (D)2 / 9 * q) * Dn - t2W;
}
void label(const Node* x, int& next, string& T, string& S) {
    if (x->type == 0) { T = S = to_string(next++); return; }
    string a, b, c, d, e, f; label(x->p, next, a, b); label(x->q, next, c, d);
    if (x->type == 1) { T = "(" + a + "," + c + ")"; S = "(" + b + "," + d + ")"; return; }
    label(x->r, next, e, f); T = "((" + a + "," + c + ")," + e + ")"; S = "((" + b + "," + f + ")," + d + ")";
}
void normalise(St& x, long long n) {                // removes rounding drift: total 1, E[W] = 0, E t = -(2/9)(1 - (-1/2)^n)
    D s = 0, w = 0, t = 0; for (int i = 0; i < 9; i++) { s += x.m[i][0]; }
    for (int i = 0; i < 9; i++) for (int j = 0; j < 6; j++) x.m[i][j] /= s;
    for (int i = 0; i < 9; i++) { w += x.m[i][3]; t += x.m[i][1]; }
    D d = -(D)2 / 9 * (1 - pow((D)-0.5, (D)n)) - t;
    for (int i = 0; i < 9; i++) {
        D* m = x.m[i]; for (int j = 0; j < 3; j++) m[3 + j] -= w * m[j];
        m[2] += 2 * d * m[1] + d * d * m[0]; m[1] += d * m[0]; m[5] += 2 * d * m[4] + d * d * m[3]; m[4] += d * m[3];
    }
}
