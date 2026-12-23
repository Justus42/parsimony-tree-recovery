// Search for small margins at finite a (a = 0 is Fischer's conjecture itself) among pairs glued from small rearrangements.
//
// Usage: edge_beam N keep3 keep2 seconds seed
// A rooted pair is stored by its generating functions  A = sum_x z^t / 2^n,  B = sum_x z^t (s - t) / 2^n  for each pair of
// messages (u_T, u_S), evaluated at M roots of unity (half of them, by symmetry). Gluing as in state.h.
// margin(a) = V [z^k](1+2z)^a Delta / [z^(k-1)](1+2z)^a H,  V = (2n+6a)/27,  k the largest with n + 2a >= 3k + 3.
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
const int M = 64, P = 40, H = M / 2 + 1;           // H = 33 points, padded to 40 doubles
struct Poly { double r[P], i[P]; };
struct St { Poly A[9], B[9]; };
int J[3][3], C[3][3];
Poly zpow[3];
struct Node { St s; int n, type; const Node *p, *q, *r; bool trivial; };
inline void addprod(const Poly& a1, const Poly& b1, const Poly& a2, const Poly& b2, int cT, double dW, Poly& A, Poly& B) {
    const Poly& z = zpow[cT];
    for (int j = 0; j < P; j++) {
        double ar = a1.r[j] * a2.r[j] - a1.i[j] * a2.i[j], ai = a1.r[j] * a2.i[j] + a1.i[j] * a2.r[j];
        double br = a1.r[j] * b2.r[j] - a1.i[j] * b2.i[j] + b1.r[j] * a2.r[j] - b1.i[j] * a2.i[j] + dW * ar;
        double bi = a1.r[j] * b2.i[j] + a1.i[j] * b2.r[j] + b1.r[j] * a2.i[j] + b1.i[j] * a2.r[j] + dW * ai;
        A.r[j] += ar * z.r[j] - ai * z.i[j]; A.i[j] += ar * z.i[j] + ai * z.r[j];
        B.r[j] += br * z.r[j] - bi * z.i[j]; B.i[j] += br * z.i[j] + bi * z.r[j];
    }
}
void join(const St& x, const St& y, St& z) {
    memset(&z, 0, sizeof z);
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++) { int cT = C[i / 3][j / 3], o = 3 * J[i / 3][j / 3] + J[i % 3][j % 3];
        addprod(x.A[i], x.B[i], y.A[j], y.B[j], cT, C[i % 3][j % 3] - cT, z.A[o], z.B[o]); }
}
void exchange(const St& p, const St& q, const St& r, St& z) {      // T: ((p,q),r)   S: ((p,r),q)
    static thread_local Poly A[27], B[27]; memset(A, 0, sizeof A); memset(B, 0, sizeof B); memset(&z, 0, sizeof z);
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++) { int c = C[i / 3][j / 3], o = 9 * J[i / 3][j / 3] + 3 * (i % 3) + j % 3; addprod(p.A[i], p.B[i], q.A[j], q.B[j], c, -c, A[o], B[o]); }
    for (int o = 0; o < 27; o++) for (int k = 0; k < 9; k++) {
        int xt = o / 9, ps = o / 3 % 3, qs = o % 3, rt = k / 3, rs = k % 3, ys = J[ps][rs], cT = C[xt][rt], cS = C[ps][rs] + C[ys][qs], out = 3 * J[xt][rt] + J[ys][qs];
        addprod(A[o], B[o], r.A[k], r.B[k], cT, cS - cT, z.A[out], z.B[out]);
    }
}
void close_pair(const St& x, const St& y, Poly& B) {               // Delta / 2^n
    Poly A; memset(&A, 0, sizeof A); memset(&B, 0, sizeof B);
    for (int i = 0; i < 9; i++) for (int j = 0; j < 9; j++) { int c = C[i / 3][j / 3]; addprod(x.A[i], x.B[i], y.A[j], y.B[j], c, C[i % 3][j % 3] - c, A, B); }
}
void label(const Node* x, int& next, string& T, string& S) {
    if (x->type == 0) { T = S = to_string(next++); return; }
    string a, b, c, d, e, f; label(x->p, next, a, b); label(x->q, next, c, d);
    if (x->type == 1) { T = "(" + a + "," + c + ")"; S = "(" + b + "," + d + ")"; return; }
    label(x->r, next, e, f); T = "((" + a + "," + c + ")," + e + ")"; S = "((" + b + "," + f + ")," + d + ")";
}
struct Row { vector<double> nr, ni, dr, di; int a, k; };             // linear forms on the values of Delta
vector<Row> rows_for(int n) {
    vector<Row> out; int L = min(n / 2, M - 1);
    auto lch = [](double a, double b) { return b < 0 || b > a ? -1e300 : lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1); };
    vector<int> as; int a0 = 0; while ((n + 2 * a0) % 3) a0++;
    as.push_back(0); if (a0 == 0) a0 = 3; as.push_back(a0); as.push_back(a0 + 3 * (n / 6)); as.push_back(-1);
    for (int a : as) {
        vector<double> nu(L + 1), de(L + 1); int k = a < 0 ? 0 : (n + 2 * a - 3) / 3;
        if (a < 0) for (int j = 0; j <= L; j++) { nu[j] = -3.0 * j * (j - 1) + 2.0 * (n - 5) * j; de[j] = -6.0 * j; }
        else { auto f = [&](int kk, int j) { return kk < j ? 0.0 : exp(lch(a, kk - j) + (kk - j) * log(2.0) - a * log(3.0)); };
            for (int j = 0; j <= L; j++) { nu[j] = (2.0 * n + 6 * a) / 27 * f(k, j); for (int i = j; i <= L; i++) de[j] += f(k - 1, i); } }
        Row R; R.a = a; R.k = k; R.nr.assign(P, 0); R.ni = R.dr = R.di = R.nr;
        for (int q = 0; q < H; q++) { complex<double> u = 0, v = 0; double w = (q == 0 || q == M / 2 ? 1.0 : 2.0) / M;
            for (int j = 0; j <= L; j++) { complex<double> e = polar(1.0, -2 * M_PI * q * j / M); u += nu[j] * e; v += de[j] * e; }
            R.nr[q] = w * u.real(); R.ni[q] = -w * u.imag(); R.dr[q] = w * v.real(); R.di[q] = -w * v.imag(); }
        out.push_back(R);
    }
    return out;
}
int main(int argc, char** argv) {
    int N = atoi(argv[1]), K3 = atoi(argv[2]), K2 = atoi(argv[3]); double limit = atof(argv[4]); mt19937_64 rng(atoi(argv[5]));
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { J[a][b] = a == 2 ? b : b == 2 ? a : a == b ? a : 2; C[a][b] = a != 2 && b != 2 && a != b; }
    memset(zpow, 0, sizeof zpow);
    for (int c = 0; c < 3; c++) for (int q = 0; q < H; q++) { zpow[c].r[q] = cos(2 * M_PI * q * c / M); zpow[c].i[q] = sin(2 * M_PI * q * c / M); }
    auto t0 = chrono::steady_clock::now(); auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<St> block(20); memset(&block[1], 0, sizeof(St));
    for (int q = 0; q < H; q++) block[1].A[0].r[q] = block[1].A[4].r[q] = .5;
    for (int d = 2; d < 20; d++) join(block[d - 1], block[1], block[d]);
    vector<vector<unique_ptr<Node>>> best(N + 1);
    { auto x = make_unique<Node>(); x->s = block[1]; x->n = 1; x->type = 0; x->p = x->q = x->r = nullptr; x->trivial = true; best[1].push_back(move(x)); }
    vector<int> ctx{1, 2, 3, 4, 5, 6, 12, 13};
    vector<vector<Row>> rows(N + 20); for (int n = 9; n < N + 20; n++) rows[n] = rows_for(n);
    const int R = 4; int nc = ctx.size() * R * 2;
    struct Job { int type; const Node *p, *q, *r; };
    vector<St> big(1, block[1]);
    vector<vector<double>> gb(N + 20, vector<double>(R, 1e9)); vector<vector<string>> gt(N + 20, vector<string>(R));
    int reached = 0; long long total = 0;
    for (int n = 2; n <= N && secs() < limit; n++) {
        St trivial_n; join(big.back(), block[1], trivial_n);
        vector<Job> jobs;
        for (int a = 1; 2 * a <= n; a++) for (size_t i = 0; i < best[a].size(); i++) for (size_t j = (2 * a == n ? i : 0); j < best[n - a].size(); j++)
            if (!(best[a][i]->trivial && best[n - a][j]->trivial)) jobs.push_back({1, best[a][i].get(), best[n - a][j].get(), nullptr});
        for (int a = 1; a <= n - 2; a++) for (int b = 1; a + b < n; b++) { int c = n - a - b;
            for (size_t i = 0; i < best[a].size() && (int)i < K3; i++) for (size_t j = 0; j < best[b].size() && (int)j < K3; j++) for (size_t k = 0; k < best[c].size() && (int)k < K3; k++)
                if (b != c || j != k || !best[b][j]->trivial) jobs.push_back({2, best[a][i].get(), best[b][j].get(), best[c][k].get()}); }
        vector<vector<float>> val(nc, vector<float>(jobs.size(), 1e9f));
        total += jobs.size();
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t i = 0; i < jobs.size(); i++) {
            const Job& b = jobs[i]; St s; if (b.type == 1) join(b.p->s, b.q->s, s); else exchange(b.p->s, b.q->s, b.r->s, s);
            for (size_t c = 0; c < ctx.size(); c++) {
                int nn = n + ctx[c]; if (nn < 9) continue;
                Poly D; close_pair(s, block[ctx[c]], D);
                for (int m = 0; m < R; m++) { const Row& w = rows[nn][m]; double u = 0, v = 0;
                    for (int q = 0; q < H; q++) { u += w.nr[q] * D.r[q] + w.ni[q] * D.i[q]; v += w.dr[q] * D.r[q] + w.di[q] * D.i[q]; }
                    if (fabs(v) < 1e-10 && fabs(u) < 1e-10) continue;
                    val[(c * R + m) * 2][i] = v > 0 ? u / v : -1e6; val[(c * R + m) * 2 + 1][i] = (u - 0.2 * v) * (m == 3 ? 1 : n); }
            }
        }
        vector<vector<int>> ord(nc); int keepc = max(3, K2 / 6);
        for (int c = 0; c < nc; c++) { ord[c].resize(jobs.size()); for (size_t i = 0; i < jobs.size(); i++) ord[c][i] = i; size_t m = min<size_t>(jobs.size(), 2 * keepc);
            partial_sort(ord[c].begin(), ord[c].begin() + m, ord[c].end(), [&](int a, int b) { return val[c][a] < val[c][b]; }); ord[c].resize(m); }
        auto make = [&](int i) { const Job& b = jobs[i]; auto x = make_unique<Node>(); if (b.type == 1) join(b.p->s, b.q->s, x->s); else exchange(b.p->s, b.q->s, b.r->s, x->s);
            x->n = n; x->type = b.type; x->p = b.p; x->q = b.q; x->r = b.r; x->trivial = false; return x; };
        for (size_t c = 0; c < ctx.size(); c++) for (int m = 0; m < R; m++) { int id = (c * R + m) * 2, nn = n + ctx[c]; if (ord[id].empty()) continue; int i = ord[id][0];
            if (val[id][i] < gb[nn][m] - 1e-6) { gb[nn][m] = val[id][i]; auto x = make(i); int nx = 0; string T, S, b; label(x.get(), nx, T, S); b = to_string(nx++); for (int d = 1; d < ctx[c]; d++) b = "(" + b + "," + to_string(nx++) + ")"; gt[nn][m] = "(" + T + "," + b + ") (" + S + "," + b + ")"; } }
        { auto x = make_unique<Node>(); x->s = trivial_n; x->n = n; x->type = 1; x->p = best[n - 1][0].get(); x->q = best[1][0].get(); x->r = nullptr; x->trivial = true; best[n].push_back(move(x)); }
        big.push_back(trivial_n);
        set<pair<long long, long long>> seen; vector<int> order(nc); for (int c = 0; c < nc; c++) order[c] = c;
        for (int k = 0; k < 2 * keepc && (int)best[n].size() < K2; k++) { shuffle(order.begin(), order.end(), rng); for (int c : order) { if ((int)best[n].size() >= K2) break; if (k >= (int)ord[c].size()) continue;
            int i = ord[c][k]; if (val[c][i] > 1e8) continue; auto x = make(i);
            pair<long long, long long> key(llround(x->s.B[2].r[3] * 1e10) ^ llround(x->s.B[8].r[2] * 1e10) << 20, llround(x->s.B[0].r[1] * 1e10));
            if (!seen.insert(key).second) continue; best[n].push_back(move(x)); } }
        reached = n;
    }
    printf("sizes up to %d, %lld glued parts, %.0fs\n", reached, total, secs());
    for (int n = 9; n <= reached; n++) { printf("n %d", n); for (int m = 0; m < R; m++) printf("  (%d,%d) %.5f", rows[n][m].a, rows[n][m].k, gb[n][m]); puts(""); 
        for (int m : {0, 1, 2, 3}) printf("PAIR %d %d %d %s\n", n, rows[n][m].a, rows[n][m].k, gt[n][m].c_str()); }
}
