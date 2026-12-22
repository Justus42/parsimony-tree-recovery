// Independent interval check of the three estimates in sieben-bloecke/BEWEIS.md section 3 (reviewer's program, shares no code with
// kernel.cpp).
//
//   kern small  PAIRS m            Re G(-1/2+iy) >= y^2/2 on [0, 0.1]
//   kern middle PAIRS m lo hi N C  Re G(-1/2+iy) >= C y^2 on [lo, hi], N cells
//   kern tail   PAIRS m            upper bound for R/4^15 at k = 14 and for the factor from k to k+1
//
// A function of q near a point c is a power series f = sum f_j t^j, t = q - c, known by discs around f_0 ... f_{J-1} and a bound
// for sum_{j>=J} |f_j| s^j, where |t| <= s on the cell.  These bounds multiply, no derivatives on the cell are needed.  On [0, 0.1]
// there is one single expansion at c = -1/2: there f_0 = 0 and all f_j are real, so Re G / y^2 = -f_2 + f_4 y^2 - ...
// All radii are computed with rounding towards +infinity; centres get a radius of 2e-14 times the size of the operands, more than
// (2J+4) * 2^-52 * sqrt(2) for J <= 16.
#include <bits/stdc++.h>
#include <cfenv>
using namespace std;
typedef complex<double> cd;
const double U = 2e-14;
const int MINSUM = 45, D = 18;
static inline double up(double x, double y) { return sqrt(x * x + y * y); }  // upper bound in upward mode

template <int J> struct Ser {
    double x[J], y[J], r[J], T;
};
template <int J> struct Kit {
    double pw[2 * J];  // upper bounds for s^j
    typedef Ser<J> F;
    static F zero() { F o; memset(&o, 0, sizeof o); return o; }
    static F cst(double v) { F o = zero(); o.x[0] = v; return o; }
    static F add(const F& a, const F& b) {
        F o;
        for (int j = 0; j < J; j++) {
            o.x[j] = a.x[j] + b.x[j]; o.y[j] = a.y[j] + b.y[j];
            o.r[j] = a.r[j] + b.r[j] + U * (up(a.x[j], a.y[j]) + up(b.x[j], b.y[j]));
        }
        o.T = a.T + b.T;
        return o;
    }
    static F neg(F a) { for (int j = 0; j < J; j++) a.x[j] = -a.x[j], a.y[j] = -a.y[j]; return a; }
    F mul(const F& a, const F& b) const {
        F o;
        double A[J], B[J], na = 0, nb = 0;
        for (int j = 0; j < J; j++) {
            A[j] = up(a.x[j], a.y[j]); B[j] = up(b.x[j], b.y[j]);
            na += (A[j] + a.r[j]) * pw[j]; nb += (B[j] + b.r[j]) * pw[j];
        }
        for (int j = 0; j < J; j++) {
            double x = 0, y = 0, r = 0;
            for (int i = 0; i <= j; i++) {
                int l = j - i;
                x += a.x[i] * b.x[l] - a.y[i] * b.y[l];
                y += a.x[i] * b.y[l] + a.y[i] * b.x[l];
                r += A[i] * b.r[l] + a.r[i] * (B[l] + b.r[l]) + U * A[i] * B[l];
            }
            o.x[j] = x; o.y[j] = y; o.r[j] = r;
        }
        double T = a.T * (nb + b.T) + na * b.T;
        for (int i = 1; i < J; i++)
            for (int l = J - i; l < J; l++) T += (A[i] + a.r[i]) * (B[l] + b.r[l]) * pw[i + l];
        o.T = T;
        return o;
    }
    double norm(const F& a) const { double n = a.T; for (int j = 0; j < J; j++) n += (up(a.x[j], a.y[j]) + a.r[j]) * pw[j]; return n; }

    // 1/(w + sg t), sg = +-1, |w| > s
    F inv(cd w, double sg) const {
        F o = zero();
        cd iw = 1. / w, c = iw;
        double a = -(-(sqrt(norm2dn(w)))), rho = pw[1] / a * (1 + 1e-12);
        if (!(rho < 1)) abort();
        double p = 1 / a * (1 + 1e-12);
        for (int j = 0; j < J; j++) {
            o.x[j] = c.real(); o.y[j] = c.imag(); o.r[j] = 1e-13 * up(c.real(), c.imag());
            c *= -sg * iw;
            p *= rho;
        }
        o.T = p / (1 - rho) * (1 + 1e-9);
        return o;
    }
    static double norm2dn(cd w) { return (w.real() * w.real() + w.imag() * w.imag()) * (1 - 1e-13); }
};

struct Pair { vector<int> T, S; vector<vector<int>> D; };  // D[M][t] = coefficient of z^t in D_M
int m;
int cost(const vector<int>& post, const int* col) {
    int st[32][2], n = 0;
    for (int v : post)
        if (v >= 0) { st[n][0] = col[v] == 1 ? 99 : 0; st[n++][1] = col[v] == 0 ? 99 : 0; }
        else {
            int *b = st[n - 1], *a = st[n - 2];
            int p = min(a[0], a[1] + 1) + min(b[0], b[1] + 1), q = min(a[1], a[0] + 1) + min(b[1], b[0] + 1);
            a[0] = p; a[1] = q; n--;
        }
    return min(st[0][0], st[0][1]);
}
vector<Pair> read(const char* name) {
    vector<Pair> P;
    ifstream f(name);
    string line, w;
    while (getline(f, line)) {
        Pair p;
        bool sd = false;
        stringstream s(line);
        while (s >> w) if (w == "|") sd = true; else (sd ? p.S : p.T).push_back(stoi(w));
        p.D.assign(1 << m, vector<int>(5, 0));
        for (int M = 0; M < 1 << m; M++)
            for (int c = 0; c < 1 << m; c++) {
                if (c & ~M) continue;
                int col[16];
                for (int i = 0; i < m; i++) col[i] = M >> i & 1 ? c >> i & 1 : -1;
                int t = cost(p.T, col), s = cost(p.S, col);
                p.D[M].at(t) += s - t;
            }
        P.push_back(p);
    }
    if (P.empty()) abort();
    return P;
}

template <int J> struct Cell {
    Kit<J> K;
    typedef Ser<J> F;
    F A, B0, B1, front, z;
    vector<F> pow_, cls;  // q^d and a common enclosure of all q^e, e >= d
    double s;
    void init(cd c, double s_, bool classes) {
        s = s_;
        K.pw[0] = 1;
        for (int j = 1; j < 2 * J; j++) K.pw[j] = K.pw[j - 1] * s;
        F q = K.zero();
        q.x[0] = c.real(); q.y[0] = c.imag();
        if (J > 1) q.x[1] = 1; else q.T = s;
        F i1 = K.inv(cd(1, 0) - c, -1), i2 = K.inv(cd(1, 0) + c, 1), one = K.cst(1);
        // 1 -+ c is computed with an error below 1e-16; the relative radius 1e-13 in inv covers it
        A = K.mul(K.add(one, q), i1);
        B0 = K.neg(K.mul(q, i1));
        B1 = i1;
        F i22 = K.mul(i2, i2);
        front = K.mul(K.add(one, K.neg(q)), K.mul(i22, i2));
        z = K.mul(K.mul(K.cst(-0.5), q), i22);
        if (!classes) return;
        pow_.assign(D + 1, one);
        for (int d = 1; d <= D; d++) pow_[d] = K.mul(pow_[d - 1], q);
        cls.assign(D + 2, K.zero());
        const int E = 400;
        double ac = up(c.real(), c.imag()) * (1 + 1e-14), Q = ac + s;
        if (Q > 0.8) abort();
        for (int j = 0; j < J; j++) {
            vector<cd> v(E + 1);
            for (int e = 0; e <= E; e++) {
                cd p = 1;
                for (int i = 0; i < e - j; i++) p *= c;
                double b = e >= j;
                for (int i = 0; i < j; i++) b *= double(e - i) / (i + 1);
                v[e] = b * p;
            }
            for (int d = 1; d <= D + 1; d++) {
                double best = 1e300;
                for (int a = d; a < d + 8; a++)
                    for (int b = a; b < d + 8; b++) {
                        cd h = 0.5 * (v[a] + v[b]);
                        double r = up(h.real(), h.imag()) + abs(v[E]);  // covers all e >= E, where the sizes decrease
                        if (r >= 1e300) abort();
                        double big = 0;
                        for (int e = d; e <= E; e++) big = max(big, up((v[e] - h).real(), (v[e] - h).imag()) + 1e-12 * abs(v[e]));
                        r = max(r, big) * (1 + 1e-12);
                        if (r < best) { best = r; cls[d].x[j] = h.real(); cls[d].y[j] = h.imag(); cls[d].r[j] = r; }
                    }
            }
        }
        // sum_{j>=J} binom(e,j) |c|^(e-j) s^j for every e
        vector<double> t(E + 1, 0);
        for (int e = J; e <= E; e++) {
            double b = 1;
            for (int j = 1; j <= e; j++) {
                b *= double(e - j + 1) / j;
                if (j >= J) {
                    double term = exp(log(b) + (e - j) * log(ac) + j * log(s)) * (1 + 1e-9);
                    t[e] += term;
                }
            }
        }
        double run = pow(Q, E) * (1 + 1e-9);
        for (int e = E; e >= 1; e--) {
            run = max(run, t[e]);
            if (e <= D + 1) cls[e].T = run;
        }
    }
    // coefficients C_M; bit i of M: factor q^{d_i}
    vector<F> coeff(const Pair& P) const {
        vector<F> v(1 << m), zp(5);
        zp[0] = front;
        for (int j = 1; j < 5; j++) zp[j] = K.mul(zp[j - 1], z);
        for (int M = 0; M < 1 << m; M++) {
            v[M] = K.zero();
            for (int j = 0; j < 5; j++) if (P.D[M][j]) v[M] = K.add(v[M], K.mul(K.cst(P.D[M][j]), zp[j]));
        }
        for (int i = 0; i < m; i++)
            for (int M = 0; M < 1 << m; M++)
                if (!(M >> i & 1)) {
                    F f = v[M], g = K.mul(A, v[M | 1 << i]);
                    v[M] = K.add(K.mul(B0, f), g);
                    v[M | 1 << i] = K.add(K.mul(B1, f), K.neg(g));
                }
        return v;
    }
};

template <int J> struct Search {
    const Cell<J>* c;
    bool small;
    double need;
    long nodes = 0, leaves = 0;
    double least = 1e9;
    typedef Ser<J> F;
    // lower bound for Re G / y^2 on the cell (small) or Re G on the cell
    double lower(const F& f) const {
        double loss = 0;  // upper bound for -(Re ...)
        if (small) {  // minus the polynomial -f_2 + f_4 v - f_6 v^2 ..., v = y^2 in [0, s^2], on 64 pieces
            double worst = -1e300, s2 = c->K.pw[2];
            const int N = 64;
            for (int i = 0; i < N; i++) {
                double a = s2 * i / N * (1 - 1e-12), b = s2 * (i + 1) / N, val = f.x[2], pa = 1, pb = 1;
                for (int j = 4, sg = -1; j < J; j += 2, sg = -sg) {
                    pa *= a * (1 - 1e-12); pb *= b;
                    double k = sg * f.x[j];
                    val += k > 0 ? k * pb : k * pa;
                }
                worst = max(worst, val);
            }
            double err = 0, p = 1;
            for (int j = 2; j < J; j += 2) { err += f.r[j] * p; p *= s2; }
            loss = worst + err + f.T / (s2 * (1 - 1e-12)) + 1e-12;
        } else {
            loss = -f.x[0] + f.r[0] + f.T + 1e-13;
            if (J > 1) loss += (fabs(f.y[1]) + f.r[1]) * c->K.pw[1];
            for (int j = 2; j < J; j++) loss += (up(f.x[j], f.y[j]) + f.r[j]) * c->K.pw[j];
        }
        return -loss;
    }
    bool rest_ok(const F* t, int len, int d) const {  // block of the top bit has size >= d, all others any size
        F b[128];
        copy(t, t + len, b);
        for (int l = len / 2, e = d; l; l /= 2, e = 1)
            for (int i = 0; i < l; i++) b[i] = c->K.add(b[i], c->K.mul(c->cls[e], b[i + l]));
        return lower(b[0]) >= need;
    }
    bool run(const F* t, int len, int sum, bool cls) {
        nodes++;
        if (len == 1) {
            if (!cls && sum < MINSUM) return true;
            leaves++;
            double v = lower(t[0]);
            least = min(least, v);
            return v >= need;
        }
        int h = len / 2;
        F b[64];
        for (int d = 1; d <= D + 1; d++) {
            if (rest_ok(t, len, d)) return true;
            const F& u = d <= D ? c->pow_[d] : c->cls[d];
            for (int i = 0; i < h; i++) b[i] = c->K.add(t[i], c->K.mul(u, t[i + h]));
            if (!run(b, h, sum + d, cls || d > D)) return false;
        }
        return true;
    }
};

template <int J> int scan(const vector<Pair>& P, bool small, double lo, double hi, int N, double C) {
    vector<Cell<J>> cells(N);
    int bad = 0;
    long nodes = 0;
    double least = 1e9;
#pragma omp parallel reduction(+ : bad, nodes)
    {
        fesetround(FE_UPWARD);
#pragma omp for schedule(dynamic, 1)
        for (int j = 0; j < N; j++) {
            double h = (hi - lo) / N;
            if (small) cells[j].init(cd(-0.5, 0), hi, true);
            else cells[j].init(cd(-0.5, lo + (j + 0.5) * h), h / 2 * (1 + 1e-9), true);
        }
#pragma omp for collapse(2) schedule(dynamic, 1)
        for (int j = 0; j < N; j++)
            for (size_t p = 0; p < P.size(); p++) {
                Search<J> S;
                S.c = &cells[j];
                S.small = small;
                double yh = (lo + (hi - lo) * (j + 1) / N) * (1 + 1e-12);
                S.need = small ? C : C * yh * yh;
                auto v = cells[j].coeff(P[p]);
                bool ok = S.run(v.data(), 1 << m, 0, false);
                if (!ok) { bad++; printf("  fails: pair %zu cell %d\n", p, j); }
                nodes += S.nodes;
#pragma omp critical
                least = min(least, S.least);
            }
    }
    printf("m=%d %s [%g,%g] C=%g: %s (%zu pairs, %d cells, %ld nodes)\n", m, small ? "small" : "middle", lo, hi, C, bad ? "FAILED" : "OK", P.size(), N, nodes);
    return bad;
}

int main(int argc, char** argv) {
    string mode = argv[1];
    m = atoi(argv[3]);
    auto P = read(argv[2]);
    if (mode == "small") return scan<16>(P, true, 0, 0.1, 1, 0.5) > 0;
    if (mode == "middle") return scan<3>(P, false, atof(argv[4]), atof(argv[5]), atoi(argv[6]), atof(argv[7])) > 0;
    // tail: polygon -1/2+0.54i, 0.1+0.55i, 1/2 and its mirror image
    cd pt[3] = {cd(-0.5, 0.54), cd(0.1, 0.55), cd(0.5, 0)};
    const int NS = 900;
    double worst = 0, fac = 0;
#pragma omp parallel reduction(max : worst, fac)
    {
        fesetround(FE_UPWARD);
#pragma omp for schedule(dynamic, 1)
        for (size_t p = 0; p < P.size(); p++) {
            double R = 0;
            for (int g = 0; g < 2; g++)
                for (int i = 0; i < NS; i++) {
                    cd c = pt[g] + (pt[g + 1] - pt[g]) * ((i + 0.5) / NS), dir = pt[g + 1] - pt[g];
                    double L = up(dir.real(), dir.imag()) / NS, s = L / 2 * (1 + 1e-9);
                    Cell<1> cell;
                    cell.init(c, s, false);
                    auto v = cell.coeff(P[p]);
                    double Q = up(c.real(), c.imag()) + s, G = 0;
                    for (int M = 0; M < 1 << m; M++) {
                        double w = cell.K.norm(v[M]);
                        for (int b = 0; b < __builtin_popcount(M); b++) w *= Q;
                        G += w;
                    }
                    double a = (up(c.real(), c.imag()) * (1 - 1e-13) - s) * (1 - 1e-13), b = (up(c.real() + 1, c.imag()) * (1 - 1e-13) - s) * (1 - 1e-13);
                    double f = 1 / (4 * a * b) * (1 + 1e-12), W = 1;
                    fac = max(fac, f);
                    for (int e = 0; e < 15; e++) W *= f;
                    R += 2 * L * G * W;
                }
            worst = max(worst, R);
        }
    }
    printf("m=%d tail: R/4^15 <= %.4e at k=14, factor per step in k <= %.4f\n", m, worst, fac);
}
