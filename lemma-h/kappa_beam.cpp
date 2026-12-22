// Beam search for large values of the four parts of kappa (versuche/kappa.md). Floating point: a hint, not a proof.
// A cluster carries, for one leaf set, a rooted piece of T and rooted pieces of R1 and R2, with the first two moments of l(x, T) for each
// triple of messages (T, R1, R2). Clusters grow by common joins, by joins of three clusters in different orders, and by appending 1 to 3
// leaves to a chain in every possible order. o = E[tau^2 u1 u2], e = Cov(tau^2, u1^2 u2^2), u1, u2 = root messages of R1, R2.
// usage: ./kappa_beam K rounds KG MODE 5 0 outfile (the 5 is the largest gadget, the 0 is unused)      MODE 5: -o, 6: -e, 7: o, 8: e      e.g. ./kappa_beam 25 20 7 7 5 0 out.txt
// output: size class (number of leaves, powers of two from 32 on), largest value, number of leaves, construction (".." = too long)
#include <bits/stdc++.h>
using namespace std;
typedef double D;
// state (uT,u1,u2) -> [mass, tau, tau^2] ; tau centred by n/3
struct C {
    D v[27][3];
    int n;
    string nm;
    D sc;
};
int J[3][3] = {{0, 0, 1}, {0, 1, 2}, {1, 2, 2}}; // index 0:-1,1:0,2:+1 ; opposite ->0(idx1)
struct T {
    int a, b, r, c;
};
vector<T> tab;
C join(const C &A, const C &B) {
    C R;
    memset(R.v, 0, sizeof R.v);
    R.n = A.n + B.n;
    for (auto &t : tab) {
        const D *p = A.v[t.a], *q = B.v[t.b];
        D m = p[0] * q[0];
        if (m == 0)
            continue;
        D x = p[1] * q[0] + p[0] * q[1], y = p[2] * q[0] + 2 * p[1] * q[1] + p[0] * q[2];
        D *o = R.v[t.r];
        o[0] += m;
        o[1] += x + t.c * m;
        o[2] += y + t.c * (2 * x + m);
    }
    return R;
}
// different topology: gadget on 3 clusters: T uses ((0,1),2); R1 uses topology p, R2 uses topology q  (0:((0,1),2) 1:((0,2),1) 2:((1,2),0))
int jn(int a, int b) {
    a--;
    b--;
    int s = a + b;
    return (s > 0) - (s < 0) + 1;
}
int tp(int p, int a, int b, int c) { return p == 0 ? jn(jn(a, b), c) : p == 1 ? jn(jn(a, c), b) : jn(jn(b, c), a); }
C gad(const C &A, const C &B, const C &E, int p, int q) {
    C R;
    memset(R.v, 0, sizeof R.v);
    R.n = A.n + B.n + E.n;
    for (int a = 0; a < 27; a++)
        if (A.v[a][0] > 0)
            for (int b = 0; b < 27; b++)
                if (B.v[b][0] > 0) {
                    const D *x = A.v[a], *y = B.v[b];
                    D m = x[0] * y[0], m1 = x[1] * y[0] + x[0] * y[1], m2 = x[2] * y[0] + 2 * x[1] * y[1] + x[0] * y[2];
                    int aT = a / 9, bT = b / 9, ab = jn(aT, bT), c0 = (aT - 1) * (bT - 1) < 0;
                    for (int c = 0; c < 27; c++)
                        if (E.v[c][0] > 0) {
                            const D *z = E.v[c];
                            int cT = c / 9;
                            int k = c0 + ((ab - 1) * (cT - 1) < 0);
                            D M = m * z[0], M1 = m1 * z[0] + m * z[1], M2 = m2 * z[0] + 2 * m1 * z[1] + m * z[2];
                            int r = jn(ab, cT) * 9 + tp(p, a / 3 % 3, b / 3 % 3, c / 3 % 3) * 3 + tp(q, a % 3, b % 3, c % 3);
                            D *o = R.v[r];
                            o[0] += M;
                            o[1] += M1 + k * M;
                            o[2] += M2 + k * (2 * M1 + k * M);
                        }
                }
    return R;
}
void val(const C &A, D &o, D &e) {
    D t = 0, t2 = 0, mm = 0, x = 0, y = 0, z = 0, s = 0;
    for (int i = 0; i < 27; i++) {
        int a = i / 3 % 3 - 1, b = i % 3 - 1;
        const D *v = A.v[i];
        t += v[1];
        t2 += v[2];
        s += v[0];
        int g = a * b, m = g * g;
        x += g * v[2];
        y += g * v[1];
        z += g * v[0];
        mm += m * v[0];
    }
    // recentre
    D mu = t;
    D c2 = t2 - 2 * mu * t + mu * mu;
    o = x - 2 * mu * y + mu * mu * z;
    D q = 0, q1 = 0;
    for (int i = 0; i < 27; i++) {
        int a = i / 3 % 3 - 1, b = i % 3 - 1;
        if (a * b) {
            q += A.v[i][2];
            q1 += A.v[i][1];
        }
    }
    e = q - 2 * mu * q1 + mu * mu * mm - c2 * mm;
}
struct Q {
    int x;
    shared_ptr<Q> l, r;
};
typedef shared_ptr<Q> PT;
PT mk(int x) {
    auto q = make_shared<Q>();
    q->x = x;
    return q;
}
PT mk(PT a, PT b) {
    auto q = make_shared<Q>();
    q->x = -1;
    q->l = a;
    q->r = b;
    return q;
}
vector<PT> ins(PT t, int x) {
    vector<PT> o = {mk(t, mk(x))};
    if (t->x < 0) {
        for (auto &q : ins(t->l, x))
            o.push_back(mk(q, t->r));
        for (auto &q : ins(t->r, x))
            o.push_back(mk(t->l, q));
    }
    return o;
}
vector<PT> all(vector<int> L) {
    if (L.empty())
        return {nullptr};
    vector<PT> c = {mk(L[0])};
    for (size_t i = 1; i < L.size(); i++) {
        vector<PT> d;
        for (auto &t : c)
            for (auto &q : ins(t, L[i]))
                d.push_back(q);
        c = d;
    }
    return c;
}
pair<int, int> ev(PT t, int s) {
    if (!t)
        return {1, 0};
    if (t->x >= 0)
        return {(s >> t->x & 1) ? 2 : 0, 0};
    auto a = ev(t->l, s), b = ev(t->r, s);
    return {jn(a.first + 1 - 0, b.first + 1 - 0) * 0 + ((a.first + b.first - 2 > 0) - (a.first + b.first - 2 < 0) + 1),
            a.second + b.second + ((a.first - 1) * (b.first - 1) < 0)};
}
string nms(PT t) {
    if (!t)
        return "-";
    if (t->x >= 0)
        return to_string(t->x);
    return "(" + nms(t->l) + nms(t->r) + ")";
}
void bases(int m, vector<C> &L) {
    vector<int> X;
    for (int i = 0; i < m; i++)
        X.push_back(i);
    auto A = all(X);
    set<vector<long>> seen;
    for (auto &T : A)
        for (int z = 1; z < (1 << m); z++) {
            vector<int> a, b;
            for (int i = 0; i < m; i++)
                (z >> i & 1 ? a : b).push_back(i);
            auto P = all(a), R = all(b);
            for (auto &p : P)
                for (auto &r : R) {
                    C c;
                    memset(c.v, 0, sizeof c.v);
                    c.n = m;
                    for (int s = 0; s < (1 << m); s++) {
                        auto t = ev(T, s);
                        int k = t.first * 9 + ev(p, s).first * 3 + ev(r, s).first;
                        D w = 1. / (1 << m), u = t.second - m / 3.;
                        c.v[k][0] += w;
                        c.v[k][1] += w * u;
                        c.v[k][2] += w * u * u;
                    }
                    vector<long> key;
                    for (auto &q : c.v)
                        for (D d : q)
                            key.push_back(lround(d * 1e9));
                    if (!seen.insert(key).second)
                        continue;
                    c.nm = "{" + nms(T) + "|" + nms(p) + "|" + nms(r) + "}";
                    L.push_back(c);
                }
        }
}
struct Op {
    vector<array<int, 3>> m;
    string nm;
    int k;
    double w;
}; // from state a -> to state r cost c, per leaf colouring
vector<Op> ops;
pair<int, int> ev0(PT t, int s, int u0) {
    if (!t)
        return {1, 0};
    if (t->x >= 0)
        return {t->x == 0 ? u0 : ((s >> (t->x - 1) & 1) ? 2 : 0), 0};
    auto a = ev0(t->l, s, u0), b = ev0(t->r, s, u0);
    int q = a.first + b.first - 2;
    return {(q > 0) - (q < 0) + 1, a.second + b.second + ((a.first - 1) * (b.first - 1) < 0)};
}
void mkops(int M) {
    for (int m = 1; m <= M; m++) {
        vector<int> X;
        for (int i = 0; i <= m; i++)
            X.push_back(i);
        auto A = all(X);
        set<vector<int>> seen;
        for (auto &T : A)
            for (int z = 0; z < (1 << m); z++) {
                vector<int> a = {0}, b = {0};
                for (int i = 1; i <= m; i++)
                    (z >> (i - 1) & 1 ? a : b).push_back(i);
                auto P = all(a), R = all(b);
                for (auto &p : P)
                    for (auto &r : R) {
                        Op o;
                        o.k = m;
                        o.w = 1. / (1 << m);
                        map<array<int, 3>, int> cn;
                        vector<int> key;
                        for (int s = 0; s < (1 << m); s++)
                            for (int q = 0; q < 27; q++) {
                                auto t = ev0(T, s, q / 9);
                                int k = t.first * 9 + ev0(p, s, q / 3 % 3).first * 3 + ev0(r, s, q % 3).first;
                                cn[{q, k, t.second}]++;
                            }
                        for (auto &x : cn) {
                            key.push_back(x.first[0] * 10000 + x.first[1] * 100 + x.first[2] * 10 + x.second);
                            for (int i = 0; i < x.second; i++)
                                o.m.push_back(x.first);
                        }
                        if (!seen.insert(key).second)
                            continue;
                        o.nm = "{" + nms(T) + "|" + nms(p) + "|" + nms(r) + "}";
                        ops.push_back(o);
                    }
            }
    }
}
C app(const Op &o, const C &A) {
    C R;
    memset(R.v, 0, sizeof R.v);
    R.n = A.n + o.k;
    D sh = -o.k / 3.;
    for (auto &e : o.m) {
        const D *p = A.v[e[0]];
        if (p[0] == 0)
            continue;
        D c = e[2] + sh;
        D *q = R.v[e[1]];
        q[0] += o.w * p[0];
        q[1] += o.w * (p[1] + c * p[0]);
        q[2] += o.w * (p[2] + 2 * c * p[1] + c * c * p[0]);
    }
    return R;
}
int main(int c, char **v) {
    int K = atoi(v[1]), it = atoi(v[2]), KG = atoi(v[3]), mode = atoi(v[4]);
    for (int a = 0; a < 27; a++)
        for (int b = 0; b < 27; b++) {
            int x[3] = {a / 9, a / 3 % 3, a % 3}, y[3] = {b / 9, b / 3 % 3, b % 3};
            tab.push_back({a, b, jn(x[0], y[0]) * 9 + jn(x[1], y[1]) * 3 + jn(x[2], y[2]), (x[0] - 1) * (y[0] - 1) < 0});
        }
    auto leaf = [&](int w) {
        C R;
        memset(R.v, 0, sizeof R.v);
        R.n = 1;
        R.nm = w == 1 ? "1" : "2";
        for (int s = 0; s < 3; s += 2) {
            int i = s * 9 + (w == 1 ? s * 3 + 1 : 3 + s);
            R.v[i][0] = .5;
            R.v[i][1] = .5 * (-1 / 3.);
            R.v[i][2] = .5 / 9;
        }
        return R;
    };
    // tau=t-n/3: leaf contributes -1/3
    vector<C> L = {leaf(1), leaf(2)}, P = L;
    vector<C> B0;
    int BM = c > 5 ? atoi(v[5]) : 4;
    for (int m = 2; m <= BM; m++)
        bases(m, B0);
    fprintf(stderr, "bases %zu\n", B0.size());
    map<int, pair<D, string>> best;
    mkops(3);
    fprintf(stderr, "ops %zu\n", ops.size());
    auto fun = [&](const C &A) {
        D o, e;
        val(A, o, e);
        return mode == 5   ? -o
               : mode == 6 ? -e
               : mode == 7 ? o
               : mode == 8 ? e
               : mode == 3 ? (e - o) / 2
               : mode == 4 ? (o - e) / 2
               : mode == 0 ? fabs(o)
               : mode == 1 ? fabs(e)
                           : fabs(e - o) / 2;
    };
    for (int s = 0; s < it; s++) {
        vector<C> R(L);
        size_t n = L.size();
        size_t o = R.size();
        R.resize(o + n * (n + 1) / 2);
#pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < n; i++)
            for (size_t j = 0; j <= i; j++) {
                C r = join(L[i], L[j]);
                r.nm = L[i].nm.size() + L[j].nm.size() < 300 ? "(" + L[i].nm + L[j].nm + ")" : "..";
                R[o + i * (i + 1) / 2 + j] = r;
            }
        if (s == 0)
            for (auto &b : B0)
                R.push_back(b);
        {
            size_t na = n;
            size_t o = R.size();
            R.resize(o + na * ops.size());
#pragma omp parallel for schedule(dynamic, 64)
            for (size_t q = 0; q < na * ops.size(); q++) {
                auto &O = ops[q % ops.size()];
                C x = app(O, L[q / ops.size()]);
                x.nm = L[q / ops.size()].nm.size() < 300 ? L[q / ops.size()].nm + O.nm : "..";
                R[o + q] = x;
            }
        }
        size_t g = min<size_t>(KG, n);
        o = R.size();
        R.resize(o + g * g * g * 9);
#pragma omp parallel for schedule(dynamic)
        for (size_t q = 0; q < g * g * g * 9; q++) {
            size_t r = q;
            int pp = r % 9;
            r /= 9;
            int a = r % g, b = r / g % g, d = r / g / g;
            C x = gad(L[a], L[b], L[d], pp / 3, pp % 3);
            string z = L[a].nm + "," + L[b].nm + "," + L[d].nm;
            x.nm = z.size() < 300 ? "<" + to_string(pp) + ":" + z + ">" : "..";
            R[o + q] = x;
        }
#pragma omp parallel for schedule(dynamic)
        for (size_t i = 0; i < R.size(); i++) {
            D b = fun(R[i]);
            for (auto &p : P)
                b = max(b, fun(join(R[i], p)));
            R[i].sc = b;
        }
        for (auto &r : R) {
            D b = fun(r);
            int k = r.n <= 32 ? r.n : 32 << (int)floor(log2(r.n / 32.));
            auto &x = best[k];
            if (b > x.first + 1e-12)
                x = {b, to_string(r.n) + " " + r.nm};
        }
        sort(R.begin(), R.end(), [](const C &a, const C &b) { return a.sc > b.sc; });
        vector<C> N;
        map<int, int> cnt;
        for (auto &r : R) {
            if (!N.empty() && fabs(N.back().sc - r.sc) < 1e-12)
                continue;
            int k = r.n < 32 ? r.n / 3 : 10 + (int)(3 * log2(r.n / 32.));
            if (cnt[k]++ >= K)
                continue;
            N.push_back(r);
        }
        L = N;
        P.clear();
        P.push_back(leaf(1));
        P.push_back(leaf(2));
        for (size_t i = 0; i < L.size(); i += max<size_t>(1, L.size() / 14))
            P.push_back(L[i]);
        FILE *fo = fopen(v[7], "w");
        fprintf(fo, "mode %d round %d\n", mode, s);
        for (auto &x : best)
            fprintf(fo, "%d %.5f %s\n", x.first, x.second.first, x.second.second.substr(0, 300).c_str());
        fclose(fo);
    }
}
