// Fast evaluation of the joint cherry step J(i,j) for a pair of trees with common cherries collapsed.
//
// A weighted pair is (T', S', weights): two binary trees on leaves 0..m-1, every leaf has weight 1 or 2.
// Weight 2 stands for a cherry that T and S share.  n = m + (number of weight 2 leaves).
// Doubling a leaf: D[2] = D[1] + 2z D[0], where D[0] means "leaf removed" and D(z) = sum_x z^t (s - t).
// A leaf that must be available both present and removed is "ternary": colour 0, colour 1, absent.
// An absent leaf sends the neutral Fitch message {0,1}, which costs nothing and changes nothing.
//
//   E(z) = D(T,S) - (1+2z) D(T-ij, S-ij),   gain_j = [w^j](F(T,S) - F(T-ij,S-ij))
//        = 1/2 [z^(j+1)] E(z) (1+2z)^((3j+6-n)/2).
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <array>
#include <string>
#include <random>
#include <algorithm>
#include <chrono>
using namespace std;
typedef __m512i V;
#ifndef MAX_LEAVES
#define MAX_LEAVES 26
#endif
const int MAXM = MAX_LEAVES, DEG = 14;
typedef mt19937_64 Rng;

struct Tree { // unrooted; leaves 0..m-1 (degree 1), inner nodes m..2m-3 (degree 3)
    int m;
    int8_t nb[2 * MAXM][3];
    int size() const { return 2 * m - 2; }
    void rep(int v, int a, int b) {
        for (int k = 0; k < 3; k++)
            if (nb[v][k] == a) {
                nb[v][k] = b;
                return;
            }
        abort();
    }
    int post(int root, int out[][3]) const { // list of (node, child, child); returns count, top is last
        int st[2 * MAXM][2], sp = 0, cnt = 0;
        int v = nb[root][0];
        if (v < m)
            return 0;
        st[sp][0] = v;
        st[sp++][1] = root;
        while (sp) {
            int x = st[--sp][0], p = st[sp][1];
            int c[2], k = 0;
            for (int i = 0; i < 3; i++)
                if (nb[x][i] != p)
                    c[k++] = nb[x][i];
            out[cnt][0] = x;
            out[cnt][1] = c[0];
            out[cnt++][2] = c[1];
            for (int i = 0; i < 2; i++)
                if (c[i] >= m) {
                    st[sp][0] = c[i];
                    st[sp++][1] = x;
                }
        }
        reverse(out, out + cnt);
        return cnt;
    }
};
inline Tree star3(int m) {
    Tree t;
    t.m = m;
    memset(t.nb, -1, sizeof t.nb);
    for (int i = 0; i < 3; i++) {
        t.nb[i][0] = m;
        t.nb[m][i] = i;
    }
    return t;
}
// insert leaf l with inner node v into edge (a,b)
inline void insert_leaf(Tree &t, int l, int v, int a, int b) {
    t.rep(a, b, v);
    t.rep(b, a, v);
    t.nb[v][0] = a;
    t.nb[v][1] = b;
    t.nb[v][2] = l;
    t.nb[l][0] = v;
}
inline int edges(const Tree &t, int e[][2]) {
    int c = 0;
    for (int v = 0; v < t.size(); v++)
        for (int k = 0; k < (v < t.m ? 1 : 3); k++)
            if (t.nb[v][k] > v) {
                e[c][0] = v;
                e[c++][1] = t.nb[v][k];
            }
    return c;
}
inline Tree random_tree(int m, Rng &r) {
    Tree t = star3(m);
    vector<int> p(m);
    for (int i = 0; i < m; i++)
        p[i] = i;
    // build with the first leaves then relabel
    int e[4 * MAXM][2];
    for (int l = 3; l < m; l++) {
        int c = 0;
        for (int v = 0; v < 2 * m - 2; v++) {
            if (!(v < l || (v >= m && v < m + l - 2)))
                continue;
            for (int k = 0; k < (v < m ? 1 : 3); k++)
                if (t.nb[v][k] > v) {
                    e[c][0] = v;
                    e[c++][1] = t.nb[v][k];
                }
        }
        int q = r() % c;
        insert_leaf(t, l, m + l - 2, e[q][0], e[q][1]);
    }
    shuffle(p.begin(), p.end(), r);
    Tree u = t;
    for (int i = 0; i < m; i++) {
        u.nb[p[i]][0] = t.nb[i][0];
    }
    for (int v = m; v < 2 * m - 2; v++)
        for (int k = 0; k < 3; k++) {
            int x = t.nb[v][k];
            u.nb[v][k] = x < m ? p[x] : x;
        }
    return u;
}
inline void swap_leaves(Tree &t, int a, int b) {
    int x = t.nb[a][0], y = t.nb[b][0];
    if (x == y)
        return;
    t.rep(x, a, b);
    t.rep(y, b, a);
    t.nb[a][0] = y;
    t.nb[b][0] = x;
}
inline bool on_side(const Tree &t, int from, int via, int target) { // is target in the part reached from 'from' through 'via'
    int st[2 * MAXM][2], sp = 0;
    st[sp][0] = via;
    st[sp++][1] = from;
    while (sp) {
        int x = st[--sp][0], p = st[sp][1];
        if (x == target)
            return true;
        for (int k = 0; k < (x < t.m ? 1 : 3); k++)
            if (t.nb[x][k] != p) {
                st[sp][0] = t.nb[x][k];
                st[sp++][1] = x;
            }
    }
    return false;
}
inline void spr(Tree &t, Rng &r, bool near = false) { // prune subtree at inner node v (side s), regraft
    for (int tries = 0; tries < 50; tries++) {
        int v = t.m + r() % (t.m - 2), k = r() % 3;
        int s = t.nb[v][k], a = t.nb[v][(k + 1) % 3], b = t.nb[v][(k + 2) % 3];
        if (a < t.m && b < t.m)
            continue;
        int e[4 * MAXM][2];
        int c;
        if (near) {
            c = 0;
            for (int side = 0; side < 2; side++) {
                int q = side ? b : a;
                if (q >= t.m)
                    for (int i = 0; i < 3; i++)
                        if (t.nb[q][i] != v) {
                            e[c][0] = q;
                            e[c++][1] = t.nb[q][i];
                        }
            }
        } else {
            c = edges(t, e);
            int d = 0;
            for (int i = 0; i < c; i++) {
                int x = e[i][0], y = e[i][1];
                if (x == v || y == v)
                    continue;
                if (on_side(t, v, s, x))
                    continue;
                e[d][0] = x;
                e[d++][1] = y;
            }
            c = d;
        }
        if (!c)
            continue;
        int q = r() % c;
        int x = e[q][0], y = e[q][1];
        t.rep(a, v, b);
        t.rep(b, v, a);
        t.rep(x, y, v);
        t.rep(y, x, v);
        t.nb[v][0] = x;
        t.nb[v][1] = y;
        t.nb[v][2] = s;
        return;
    }
}
inline string nwk(const Tree &t, int v, int p, const int *w) {
    if (v < t.m) {
        char b[32];
        if (w && w[v] == 2)
            sprintf(b, "(%d,%d)", v, v + 100);
        else
            sprintf(b, "%d", v);
        return b;
    }
    string s = "(";
    bool f = true;
    for (int k = 0; k < 3; k++)
        if (t.nb[v][k] != p) {
            if (!f)
                s += ",";
            f = false;
            s += nwk(t, t.nb[v][k], v, w);
        }
    return s + ")";
}
inline string show(const Tree &t, const int *w) {
    int r = t.m - 1;
    string a;
    if (w && w[r] == 2) {
        char b[40];
        sprintf(b, "(%d,%d)", r, r + 100);
        a = b;
    } else
        a = to_string(r);
    return "(" + a + "," + nwk(t, t.nb[r][0], r, w) + ")";
}

const int JMAX = 36;
struct Orders { // gain_j = sum_k E_k M[j][k]
    int n;
    double M[JMAX + 1][DEG + 1];
    Orders(int n_ = 0) : n(n_) {
        for (int j = 0; j <= JMAX; j++)
            for (int k = 0; k <= DEG; k++) {
                int d = j + 1 - k;
                if (d < 0 || k == 0) {
                    M[j][k] = 0;
                    continue;
                }
                long double e = (3.0L * j + 6 - n) / 2, c = 0.5L;
                for (int i = 0; i < d; i++)
                    c *= 2 * (e - i) / (i + 1);
                M[j][k] = (double)c;
            }
    }
    void apply(const double *E, double *out, int J = JMAX) const {
        for (int j = 0; j <= J; j++) {
            double s = 0;
            for (int k = 1; k <= DEG; k++)
                s += E[k] * M[j][k];
            out[j] = s;
        }
    }
};

struct Frame { // leaf messages for a given choice of ternary leaves
    int m, root;
    vector<int> q;
    int bin;
    int wpb, nb, L;
    double scale; // q: ternary leaves except root; root is always ternary (0 or absent)
    V *a[MAXM], *b[MAXM];
    V *mem = nullptr;
    bool rootTern;
    vector<vector<int>> cfg; // per block: state of each leaf in tern order
    ~Frame() { free(mem); }
    Frame(int m_, const vector<int> &tern, int root_) : m(m_), root(root_) { // root must be in tern
        for (int x : tern)
            if (x != root)
                q.push_back(x);
        bin = m - 1 - (int)q.size();
        int pad = max(0, 9 - bin);
        scale = 1.0 / (1 << pad);
        wpb = 1 << max(0, bin - 9);
        nb = 2;
        for (size_t i = 0; i < q.size(); i++)
            nb *= 3;
        L = nb * wpb;
        mem = (V *)aligned_alloc(64, sizeof(V) * L * 2 * m);
        for (int l = 0; l < m; l++) {
            a[l] = mem + 2 * l * L;
            b[l] = a[l] + L;
        }
        const V one = _mm512_set1_epi64(-1), zero = _mm512_setzero_si512();
        static const uint64_t pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                                        0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
        int bi = 0;
        for (int l = 0; l < m; l++) {
            bool isq = (l == root) || find(q.begin(), q.end(), l) != q.end();
            if (isq)
                continue;
            for (int w = 0; w < L; w++) {
                int inner = w % wpb;
                V c;
                if (bi < 6)
                    c = _mm512_set1_epi64(pat[bi]);
                else if (bi < 9) {
                    uint64_t z[8];
                    for (int i = 0; i < 8; i++)
                        z[i] = (i >> (bi - 6) & 1) ? ~0ull : 0;
                    c = _mm512_loadu_si512(z);
                } else
                    c = (inner >> (bi - 9) & 1) ? one : zero;
                b[l][w] = c;
                a[l][w] = _mm512_xor_si512(c, one);
            }
            bi++;
        }
        cfg.resize(nb);
        for (int B = 0; B < nb; B++) {
            int x = B;
            cfg[B].assign(m, -1);
            int rs = x % 2;
            x /= 2;
            cfg[B][root] = rs ? 2 : 0;
            for (int l : q) {
                cfg[B][l] = x % 3;
                x /= 3;
            }
            for (int w = B * wpb; w < (B + 1) * wpb; w++)
                for (int l = 0; l < m; l++)
                    if (cfg[B][l] >= 0) {
                        int s = cfg[B][l];
                        a[l][w] = (s == 1) ? zero : one;
                        b[l][w] = (s == 0) ? zero : one;
                    }
        }
    }
    // number of changes as bit planes
    void planes(const Tree &t, V *p0, V *p1, V *p2, V *p3, V *buf) const {
        int o[MAXM][3];
        int c = t.post(root, o);
        V *A[2 * MAXM], *B[2 * MAXM];
        for (int l = 0; l < m; l++) {
            A[l] = a[l];
            B[l] = b[l];
        }
        for (int i = 0; i < c; i++) {
            A[o[i][0]] = buf + 2 * i * L;
            B[o[i][0]] = buf + (2 * i + 1) * L;
        }
        const V zero = _mm512_setzero_si512();
        for (int w = 0; w < L; w++)
            p0[w] = p1[w] = p2[w] = p3[w] = zero;
        for (int i = 0; i <= c; i++) {
            V *a1, *b1, *a2, *b2, *ao = nullptr, *bo = nullptr;
            if (i < c) {
                a1 = A[o[i][1]];
                b1 = B[o[i][1]];
                a2 = A[o[i][2]];
                b2 = B[o[i][2]];
                ao = A[o[i][0]];
                bo = B[o[i][0]];
            } else {
                a1 = A[t.nb[root][0]];
                b1 = B[t.nb[root][0]];
                a2 = a[root];
                b2 = b[root];
            }
            for (int w = 0; w < L; w++) {
                V i0 = _mm512_and_si512(a1[w], a2[w]), i1 = _mm512_and_si512(b1[w], b2[w]);
                V u = _mm512_ternarylogic_epi64(i0, i1, i1, 0x03); // ~(i0|i1)
                if (ao) {
                    ao[w] = _mm512_or_si512(i0, u);
                    bo[w] = _mm512_or_si512(i1, u);
                }
                V k = _mm512_and_si512(p0[w], u);
                p0[w] = _mm512_xor_si512(p0[w], u);
                V k2 = _mm512_and_si512(p1[w], k);
                p1[w] = _mm512_xor_si512(p1[w], k);
                V k3 = _mm512_and_si512(p2[w], k2);
                p2[w] = _mm512_xor_si512(p2[w], k2);
                p3[w] = _mm512_xor_si512(p3[w], k3);
            }
        }
    }
};
// D polynomial per block (over all colourings, complement included)
struct Work {
    vector<V> v;
    V *get(size_t n) {
        if (v.size() < n)
            v.resize(n);
        return v.data();
    }
};
struct TSide {
    vector<V> mask;
    int kmax;
    vector<double> N;
    int L;
}; // class masks of T
inline void prepT(const Frame &f, const Tree &T, TSide &ts, Work &wk) {
    int L = f.L;
    V *p = wk.get((size_t)L * (4 + 2 * f.m));
    f.planes(T, p, p + L, p + 2 * L, p + 3 * L, p + 4 * L);
    ts.L = L;
    ts.kmax = 0;
    ts.mask.assign((size_t)(DEG + 1) * L, _mm512_setzero_si512());
    ts.N.assign((size_t)f.nb * (DEG + 1), 0);
    const V one = _mm512_set1_epi64(-1);
    for (int k = 0; k <= min(DEG, f.m / 2); k++)
        for (int w = 0; w < L; w++) {
            V x = one;
            for (int b = 0; b < 4; b++) {
                V q = p[b * L + w];
                x = _mm512_and_si512(x, (k >> b & 1) ? q : _mm512_xor_si512(q, one));
            }
            ts.mask[(size_t)k * L + w] = x;
            long c = _mm512_reduce_add_epi64(_mm512_popcnt_epi64(x));
            if (c)
                ts.kmax = max(ts.kmax, k);
            ts.N[(w / f.wpb) * (DEG + 1) + k] += c;
        }
}
inline void deltas(const Frame &f, const TSide &ts, const Tree &S, double *D, Work &wk) { // D[block*(DEG+1)+k]
    int L = f.L;
    V *p = wk.get((size_t)L * (4 + 2 * f.m));
    f.planes(S, p, p + L, p + 2 * L, p + 3 * L, p + 4 * L);
    for (int B = 0; B < f.nb; B++)
        for (int k = 0; k <= DEG; k++) {
            if (k > ts.kmax) {
                D[B * (DEG + 1) + k] = 0;
                continue;
            }
            V s0 = _mm512_setzero_si512(), s1 = s0, s2 = s0, s3 = s0;
            const V *mk = &ts.mask[(size_t)k * L];
            for (int w = B * f.wpb; w < (B + 1) * f.wpb; w++) {
                s0 = _mm512_add_epi64(s0, _mm512_popcnt_epi64(_mm512_and_si512(mk[w], p[w])));
                s1 = _mm512_add_epi64(s1, _mm512_popcnt_epi64(_mm512_and_si512(mk[w], p[L + w])));
                s2 = _mm512_add_epi64(s2, _mm512_popcnt_epi64(_mm512_and_si512(mk[w], p[2 * L + w])));
                s3 = _mm512_add_epi64(s3, _mm512_popcnt_epi64(_mm512_and_si512(mk[w], p[3 * L + w])));
            }
            V s = _mm512_add_epi64(_mm512_add_epi64(s0, _mm512_slli_epi64(s1, 1)),
                                   _mm512_add_epi64(_mm512_slli_epi64(s2, 2), _mm512_slli_epi64(s3, 3)));
            double x = (double)_mm512_reduce_add_epi64(s) - k * ts.N[B * (DEG + 1) + k];
            D[B * (DEG + 1) + k] = x * f.scale * (f.cfg[B][f.root] == 0 ? 2 : 1);
        }
}

// One evaluator for fixed (m, weights, set of cherries of T'); a "cherry" is a weight 2 leaf or a pair of weight 1 leaves.
struct Cherry {
    int i, j;
}; // j = -1: weight 2 leaf i
struct Evaluator {
    int m, n;
    vector<int> w;
    vector<Cherry> ch;
    Frame *f;
    Orders ord;
    TSide ts;
    Work wk;
    vector<double> D;
    vector<vector<int>> coefFull;
    vector<vector<double>> pw;              // weights
    vector<vector<pair<int, double>>> full; // block -> shift with coefficient for the full pair
    vector<pair<int, int>> fullShift;       // per block: (use, shift) for D(T,S)
    vector<vector<int>> remUse;             // per cherry per block: shift or -1, for D(T-ij,S-ij)
    Evaluator(int m_, const int *w_, const vector<Cherry> &c) : m(m_), w(w_, w_ + m_), ch(c) {
        vector<int> tern;
        n = m;
        for (int i = 0; i < m; i++)
            if (w[i] == 2) {
                tern.push_back(i);
                n++;
            }
        for (auto &x : ch)
            if (x.j >= 0) {
                for (int y : {x.i, x.j})
                    if (find(tern.begin(), tern.end(), y) == tern.end())
                        tern.push_back(y);
            }
        int root = tern.empty() ? 0 : tern[0];
        f = new Frame(m, tern.empty() ? vector<int>{0} : tern, root);
        ord = Orders(n);
        D.resize((size_t)f->nb * (DEG + 1));
        auto shifts = [&](int ri, int rj, vector<int> &out) {
            out.assign(f->nb, -1);
            for (int B = 0; B < f->nb; B++) {
                int sh = 0;
                bool ok = true;
                for (int l = 0; l < m; l++) {
                    int s = f->cfg[B][l];
                    if (s < 0)
                        continue;
                    bool removed = (l == ri || l == rj);
                    if (removed) {
                        if (s != 2)
                            ok = false;
                    } else if (s == 2) {
                        if (w[l] == 2)
                            sh++;
                        else
                            ok = false;
                    }
                }
                if (ok)
                    out[B] = sh;
            }
        };
        remUse.resize(ch.size());
        shifts(-1, -1, fs);
        for (size_t c2 = 0; c2 < ch.size(); c2++)
            shifts(ch[c2].i, ch[c2].j, remUse[c2]);
    }
    vector<int> fs;
    ~Evaluator() { delete f; }
    void setT(const Tree &T) { prepT(*f, T, ts, wk); }
    void poly(const vector<int> &sh, double *E) {
        for (int k = 0; k <= DEG; k++)
            E[k] = 0;
        for (int B = 0; B < f->nb; B++)
            if (sh[B] >= 0) {
                double c = 1 << sh[B];
                for (int k = 0; k + sh[B] <= DEG; k++)
                    E[k + sh[B]] += c * D[B * (DEG + 1) + k];
            }
    }
    // value = max over suitable cherries of min_j gain_j/F_j; details optional
    double value(const Tree &S, int *bestc = nullptr, int *bestj = nullptr, bool worst = false, double stop = 1e9) {
        deltas(*f, ts, S, D.data(), wk);
        double E[DEG + 1], F[JMAX + 1], G[JMAX + 1], R[DEG + 1];
        poly(fs, E);
        if (E[1] == 0)
            return 9;
        ord.apply(E, F);
        double best = worst ? 9 : -9;
        for (size_t c = 0; c < ch.size(); c++) {
            poly(remUse[c], R);
            if (R[1] == 0)
                continue;
            double X[DEG + 1];
            for (int k = 0; k <= DEG; k++)
                X[k] = E[k] - R[k] - (k ? 2 * R[k - 1] : 0);
            ord.apply(X, G);
            double mn = 9;
            int mj = 0;
            for (int j = 1; j <= JMAX; j++) {
                double q = G[j] / F[j - 1];
                if (q < mn) {
                    mn = q;
                    mj = j;
                }
            }
            if (worst ? mn < best : mn > best) {
                best = mn;
                if (bestc)
                    *bestc = c;
                if (bestj)
                    *bestj = mj;
            }
            if (!worst && best >= stop)
                return best;
        }
        return best == -9 ? 9 : best;
    }
};
inline vector<Cherry> cherries(const Tree &T, const int *w) {
    vector<Cherry> c;
    for (int i = 0; i < T.m; i++)
        if (w[i] == 2)
            c.push_back({i, -1});
    for (int v = T.m; v < T.size(); v++) {
        int l[3], k = 0;
        for (int i = 0; i < 3; i++)
            if (T.nb[v][i] < T.m)
                l[k++] = T.nb[v][i];
        if (k == 2 && w[l[0]] == 1 && w[l[1]] == 1)
            c.push_back({l[0], l[1]});
    }
    return c;
}
// Newick parser for plain trees "(a,(b,c))" with integer names 0..m-1, first level has two or three children
inline Tree parse(const string &s, int m) {
    Tree t;
    t.m = m;
    memset(t.nb, -1, sizeof t.nb);
    int next = m;
    size_t p = 0;
    auto link = [&](int a, int b) {
        for (int x : {a, b}) {
            int y = x == a ? b : a;
            for (int k = 0; k < 3; k++)
                if (t.nb[x][k] < 0) {
                    t.nb[x][k] = y;
                    break;
                }
        }
    };
    struct R {
        static int go(const string &s, size_t &p, int &next, decltype(link) &lk, bool top) {
            if (s[p] != '(') {
                int v = 0;
                while (isdigit(s[p]))
                    v = v * 10 + s[p++] - '0';
                return v;
            }
            p++;
            vector<int> c;
            c.push_back(go(s, p, next, lk, false));
            while (s[p] == ',') {
                p++;
                c.push_back(go(s, p, next, lk, false));
            }
            p++;
            if (top && c.size() == 2) {
                lk(c[0], c[1]);
                return -1;
            }
            int v = next++;
            for (int x : c)
                lk(v, x);
            return v;
        }
    };
    R::go(s, p, next, link, true);
    return t;
}
