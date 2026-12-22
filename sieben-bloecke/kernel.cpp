// Certified lower bounds for Re G(-1/2+iy), see BEWEIS.md section 3.  G belongs to a pair (T,S) of trees on m blocks.
//
//   kernel small  m Y1 cells C  K0 pairs      Re G >= C y^2 for 0 <= y <= Y1
//   kernel middle m Y1 Y2 cells C K0 pairs    Re G >= C y^2 for Y1 <= y <= Y2
//   kernel tail   m Y0 Y2 C K0 pairs          rest of the contour is smaller than the part 0 <= y <= Y0, for all k >= K0
//
// All block sizes d >= 1 are covered; combinations with total size below 3*K0+3 are skipped.
// Numbers are balls: centre and radius.  Every operation enlarges the radius by EPS times the size of the operands,
// far more than the rounding error of doubles (about 1e-16 per operation).
#include <bits/stdc++.h>
using namespace std;
typedef complex<double> cd;
const double EPS = 1e-14;

struct Ball { double x, y, r, a; };  // centre x+iy, radius r, a = upper bound for |x+iy|
static inline double mag(double x, double y) { return sqrt(x * x + y * y) * (1 + 4e-16) + 1e-150; }
static inline Ball make(double x, double y, double r) { return {x, y, r, mag(x, y)}; }
static inline Ball operator+(const Ball& a, const Ball& b) { return make(a.x + b.x, a.y + b.y, (a.r + b.r) * (1 + EPS) + EPS * (a.a + b.a)); }
static inline Ball operator-(const Ball& a) { return {-a.x, -a.y, a.r, a.a}; }
static inline Ball operator*(const Ball& a, const Ball& b) {
    return make(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x, (a.a * b.r + b.a * a.r + a.r * b.r) * (1 + EPS) + EPS * a.a * b.a);
}
Ball num(double v) { return make(v, 0, 0); }
Ball inverse(const Ball& b) {
    double a = abs(cd(b.x, b.y));
    if (a < 2 * b.r) abort();
    cd i = 1. / cd(b.x, b.y);
    return make(i.real(), i.imag(), b.r / (a * (a - b.r)) * (1 + EPS) + EPS / a);
}

// Taylor coefficients f^(i)(q)/i!, i = 0..ORD, as functions of q
const int NT = 5;
int ORD = 4;
struct Jet { Ball f[NT]; };
static inline Jet operator+(const Jet& a, const Jet& b) {
    Jet o;
    for (int i = 0; i <= ORD; i++) o.f[i] = a.f[i] + b.f[i];
    return o;
}
static inline Jet operator*(const Jet& a, const Jet& b) {
    Jet o;
    for (int i = 0; i <= ORD; i++) {
        double x = 0, y = 0, r = 0;
        for (int j = 0; j <= i; j++) {
            const Ball &u = a.f[j], &v = b.f[i - j];
            x += u.x * v.x - u.y * v.y;
            y += u.x * v.y + u.y * v.x;
            r += u.a * v.r + v.a * u.r + u.r * v.r + EPS * u.a * v.a;  // EPS also covers the at most five additions
        }
        o.f[i] = make(x, y, r * (1 + EPS));
    }
    return o;
}
Jet operator-(Jet a) { for (auto& b : a.f) b = -b; return a; }
Jet constant(double v) { Jet o; for (auto& b : o.f) b = num(0); o.f[0] = num(v); return o; }
Jet inverse(const Jet& a) {
    Jet o = constant(0);
    o.f[0] = inverse(a.f[0]);
    for (int i = 1; i <= ORD; i++) {
        Ball s = num(0);
        for (int j = 1; j <= i; j++) s = s + a.f[j] * o.f[i - j];
        o.f[i] = -(s * o.f[0]);
    }
    return o;
}

int m, n3;
const int D = 16;  // block sizes 1..D one by one, larger ones as a class

// everything that depends on q only, for q in a ball
struct Point {
    Jet both, star0, star1, front, z;
    vector<Jet> u, tail;  // u[d] = q^d; tail[d] contains q^e for every e >= d
};
Point point(cd centre, double rad) {
    Point p;
    Jet one = constant(1), q = constant(0);
    q.f[0] = make(centre.real(), centre.imag(), rad);
    q.f[1] = num(1);
    Jet up = one + q, w = one + -q, iw = inverse(w), iu = inverse(up), iu2 = iu * iu;
    p.both = up * iw;       // message a or b: (1+q)N_d = both*(1-u)
    p.star0 = -(q * iw);    // message *: 1-N_d = star0 + star1*u
    p.star1 = iw;
    p.front = w * (iu2 * iu);
    p.z = (q * constant(-0.5)) * iu2;
    double Q = (abs(centre) + rad) * (1 + EPS);
    if (Q > 0.95) abort();
    p.u.resize(D + 2);
    p.tail.resize(D + 2);
    Jet c = one;
    for (int d = 0; d <= D + 1; d++) { p.u[d] = c; c = c * q; }
    for (int o = 0; o < NT; o++) {  // binom(e,o) Q^(e-o) decreases once e > o/log(1/Q) (< 80), so 600 terms give the supremum
        double b = 0;
        for (int e = D + 1; e < D + 600; e++) {
            double t = pow(Q, e - o);
            for (int j = 0; j < o; j++) t *= double(e - j) / (j + 1);
            b = max(b, t);
        }
        p.tail[D + 1].f[o] = make(0, 0, b * (1 + 1e-9));
    }
    for (int d = D; d >= 1; d--)
        for (int o = 0; o < NT; o++) {  // a ball around both balls
            Ball a = p.u[d].f[o], b = p.tail[d + 1].f[o], h;
            if (o > ORD) { p.tail[d].f[o] = num(0); continue; }
            double s = abs(cd(a.x - b.x, a.y - b.y));
            if (s * (1 + EPS) + a.r <= b.r) h = b;
            else if (s * (1 + EPS) + b.r <= a.r) h = a;
            else {
                double R = (s + a.r + b.r) / 2, f = (R - a.r) / s;
                h = make(a.x + (b.x - a.x) * f, a.y + (b.y - a.y) * f, R * (1 + 1e-12) + 1e-15);
            }
            p.tail[d].f[o] = h;
        }
    return p;
}

struct Pair { vector<int> T, S; vector<int> t, diff; };
int changes(const vector<int>& tree, const int* msg) {
    int st[32], n = 0, c = 0;
    for (int v : tree)
        if (v >= 0) st[n++] = msg[v];
        else {
            int b = st[--n], a = st[--n], j = a & b;
            if (!j) { c++; j = a | b; }
            st[n++] = j;
        }
    return c;
}
vector<Pair> read_pairs(const char* name) {
    ifstream f(name);
    vector<Pair> P;
    string line, w;
    while (getline(f, line)) {
        Pair p;
        stringstream s(line);
        bool second = false;
        while (s >> w)
            if (w == "|") second = true;
            else (second ? p.S : p.T).push_back(stoi(w));
        for (int i = 0; i < n3; i++) {
            int msg[16], j = i;
            for (int e = m - 1; e >= 0; e--) { msg[e] = j % 3 + 1; j /= 3; }  // 1 = a, 2 = b, 3 = *
            int t = changes(p.T, msg);
            p.t.push_back(t);
            p.diff.push_back(changes(p.S, msg) - t);
        }
        P.push_back(p);
    }
    if (P.empty()) { puts("no pairs"); exit(2); }
    return P;
}

// G = sum over subsets M of the blocks of C_M * prod_{i in M} q^{d_i}; returns the C_M, block 0 = highest bit
vector<Jet> coefficients(const Point& p, const Pair& P) {
    vector<Jet> zp(*max_element(P.t.begin(), P.t.end()) + 1), t(n3);
    zp[0] = p.front;
    for (size_t j = 1; j < zp.size(); j++) zp[j] = zp[j - 1] * p.z;
    for (int j = 0; j < n3; j++) t[j] = constant(P.diff[j]) * zp[P.t[j]];
    int len = n3, out = 1;
    for (int e = 0; e < m; e++) {
        int h = len / 3;
        vector<Jet> nt(2 * h * out);
        for (int j = 0; j < h; j++)
            for (int o = 0; o < out; o++) {
                Jet ab = p.both * (t[j * out + o] + t[(h + j) * out + o]);
                const Jet& s = t[(2 * h + j) * out + o];
                nt[2 * (j * out + o)] = ab + p.star0 * s;
                nt[2 * (j * out + o) + 1] = -ab + p.star1 * s;
            }
        t.swap(nt);
        len = h;
        out *= 2;
    }
    return t;
}

struct Twin { Jet c, w; };  // the same quantity at the centre of a cell and on the whole cell

// lower bound on the cell q = centre + i*delta, |delta| <= r:  Re G (order 0) or (d^2/dy^2 Re G)/2 (order 2)
static double lower(const Twin& g, int order, double r) {
    const Ball *c = g.c.f, *w = g.w.f;
    if (order == 0) return c[0].x - c[0].r - r * (fabs(c[1].y) + c[1].r) - r * r * (w[2].a + w[2].r) - 1e-13;
    return -c[2].x - c[2].r - 3 * r * (fabs(c[3].y) + c[3].r) - 6 * r * r * (w[4].a + w[4].r) - 1e-13;
}

// Search over all block sizes for one pair and a list of cells at once.
struct Search {
    vector<Point> c, w;
    double r, h, C, y_hi;
    int order, minsum;
    long nodes = 0;

    // do the lower bounds v[j] on the cells prove the claim?
    bool enough(const double* v) const {
        if (order == 0) return v[0] >= C * y_hi * y_hi;
        // E(y) = Re G - C y^2 has E(0) = E'(0) = 0 and E'' >= 2(v[j]-C) on cell j; follow the worst case from cell to cell
        double E = 0, E1 = 0;
        for (size_t j = 0; j < c.size(); j++) {
            double e = v[j] - C - 1e-12, En = E + E1 * h + e * h * h;
            if (e < 0 ? En < 0 : (E1 < 0 && E + E1 * h < 0)) return false;
            E = En;
            E1 += 2 * e * h;
        }
        return true;
    }
    // next block has any size >= d, all later blocks any size >= 1
    bool bound(const Twin* t, int len, int d) const {
        double v[64];
        Twin b[128];
        for (size_t j = 0; j < c.size(); j++) {
            copy(t + j * len, t + (j + 1) * len, b);
            for (int l = len / 2, dd = d; l >= 1; l /= 2, dd = 1)
                for (int i = 0; i < l; i++) {
                    b[i].c = b[i].c + c[j].tail[dd] * b[i + l].c;
                    b[i].w = b[i].w + w[j].tail[dd] * b[i + l].w;
                }
            v[j] = lower(b[0], order, r);
            if (order == 2 && j == 0 && v[0] < C) return false;
        }
        return enough(v);
    }
    bool run(const Twin* t, int len, int sum, bool large) {
        nodes++;
        size_t J = c.size();
        if (len == 1) {
            if (!large && sum < minsum) return true;
            double v[64];
            for (size_t j = 0; j < J; j++) v[j] = lower(t[j], order, r);
            return enough(v);
        }
        int half = len / 2;
        vector<Twin> b(half * J);
        for (int d = 1; d <= D + 1; d++) {
            if (bound(t, len, d)) return true;  // settles all sizes >= d of this block
            for (size_t j = 0; j < J; j++) {
                const Jet &uc = d <= D ? c[j].u[d] : c[j].tail[d], &uw = d <= D ? w[j].u[d] : w[j].tail[d];
                const Twin* s = t + j * len;
                for (int i = 0; i < half; i++) {
                    b[j * half + i].c = s[i].c + uc * s[i + half].c;
                    b[j * half + i].w = s[i].w + uw * s[i + half].w;
                }
            }
            if (!run(b.data(), half, sum + d, large || d > D)) return false;
        }
        return true;
    }
};

bool check(const Pair& P, double lo, double hi, int cells, int order, double C, int K0, long& nodes) {
    Search s;
    s.h = (hi - lo) / cells;
    s.r = s.h / 2 * (1 + 1e-9);
    s.C = C;
    s.y_hi = hi;
    s.order = order;
    s.minsum = 3 * K0 + 3;
    vector<Twin> t;
    for (int j = 0; j < cells; j++) {
        cd q(-0.5, lo + (j + 0.5) * s.h);
        s.c.push_back(point(q, 0));
        s.w.push_back(point(q, s.r));
        auto a = coefficients(s.c[j], P), b = coefficients(s.w[j], P);
        for (int i = 0; i < 1 << m; i++) t.push_back({a[i], b[i]});
    }
    bool ok = s.run(t.data(), 1 << m, 0, false);
    nodes += s.nodes;
    return ok;
}

int main(int argc, char** argv) {
    if (argc < 8) { puts("see head of file"); return 2; }
    string mode = argv[1];
    m = atoi(argv[2]);
    n3 = lround(pow(3, m));
    auto P = read_pairs(argv[argc - 1]);
    int K0 = atoi(argv[argc - 2]), bad = 0;
    double C = atof(argv[argc - 3]);
    long nodes = 0;
    if (mode == "small") {
        ORD = 4;
        double Y1 = atof(argv[3]);
        int cells = atoi(argv[4]);
        if (cells > 64) return 2;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : nodes, bad)
        for (size_t p = 0; p < P.size(); p++)
            if (!check(P[p], 0, Y1, cells, 2, C, K0, nodes)) { bad++; printf("  pair %zu fails\n", p); }
        printf("m=%d small  y in [0,%g], C=%g, k>=%d: %s  (%zu pairs, %d cells, %ld nodes)\n", m, Y1, C, K0, bad ? "FAILED" : "OK", P.size(), cells, nodes);
    } else if (mode == "middle") {
        ORD = 2;
        double Y1 = atof(argv[3]), Y2 = atof(argv[4]);
        int cells = atoi(argv[5]);
#pragma omp parallel for collapse(2) schedule(dynamic, 1) reduction(+ : nodes, bad)
        for (int j = 0; j < cells; j++)
            for (size_t p = 0; p < P.size(); p++)
                if (!check(P[p], Y1 + (Y2 - Y1) * j / cells, Y1 + (Y2 - Y1) * (j + 1) / cells, 1, 0, C, K0, nodes)) { bad++; printf("  pair %zu cell %d fails\n", p, j); }
        printf("m=%d middle y in [%g,%g], C=%g, k>=%d: %s  (%zu pairs, %d cells, %ld nodes)\n", m, Y1, Y2, C, K0, bad ? "FAILED" : "OK", P.size(), cells, nodes);
    } else if (mode == "tail") {
        ORD = 0;
        double Y0 = atof(argv[3]), Y2 = atof(argv[4]), worst = 0, step = 0;
        cd pts[3] = {cd(-0.5, Y2), cd(0.1, 0.55), cd(0.5, 0)};
        const int NS = 600, NI = 200000;
        double lo = 0, hi = 0, lo1 = 0, h = Y0 / NI;  // Riemann sums for int_0^Y0 y^2 (1+4y^2)^(-k-1) dy at k = K0, K0+1
        for (int i = 0; i < NI; i++) {
            double a = i * h, b = a + h;
            lo += a * a * pow(1 + 4 * b * b, -K0 - 1.) * h;
            hi += b * b * pow(1 + 4 * a * a, -K0 - 1.) * h;
            lo1 += a * a * pow(1 + 4 * b * b, -K0 - 2.) * h;
        }
        double main_part = 2 * C * lo * (1 - 1e-9), grow = lo1 / hi * (1 - 1e-9);
#pragma omp parallel for schedule(dynamic, 1) reduction(max : worst, step)
        for (size_t p = 0; p < P.size(); p++) {
            double R = 0;
            for (int s = 0; s < 2; s++)
                for (int i = 0; i < NS; i++) {
                    cd mid = pts[s] + (pts[s + 1] - pts[s]) * ((i + 0.5) / NS);
                    double r = abs(pts[s + 1] - pts[s]) / NS / 2 * (1 + 1e-9), Q = (abs(mid) + r) * (1 + EPS), g = 0;
                    double W = 4 * (abs(mid) - r) * (abs(1. + mid) - r) * (1 - 1e-12);  // <= 4|q(1+q)|
                    auto c = coefficients(point(mid, r), P[p]);
                    for (int M = 0; M < 1 << m; M++) g += (c[M].f[0].a + c[M].f[0].r) * pow(Q, __builtin_popcount(M));
                    R += 2 * 2 * r * g * pow(W, -K0 - 1.);  // both halves of the contour
                    step = max(step, 1 / W);
                }
            worst = max(worst, R * (1 + 1e-6));
        }
        bad = !(worst < main_part && step < grow);
        printf("m=%d tail   k>=%d: %s  main part >= %.3e, tail <= %.3e; per step in k: tail factor <= %.4f, main factor >= %.4f\n", m, K0, bad ? "FAILED" : "OK", main_part, worst, step, grow);
    } else return 2;
    return bad > 0;
}
