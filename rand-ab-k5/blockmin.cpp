// Complete over ALL trees S on m blocks, for each T pattern on stdin: smallest excess of S over T, split by the
// regrafting distance between S and T.  Derived from ../umhaengen-suche/exhaust.cpp (same input, same self-checks).
//
// stdin lines:  "<k> <s1,s2,...> <nested tree t>"      exact integers, n = sum of sizes
//               "inf:<x> <s1,...> <t>"   limit k -> infinity at n = 3k+3 (0 = infinite block), see grosse-k/limit.py
// usage: blockmin m
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
typedef unsigned char u8;
typedef unsigned short Mask;                      // clade of the tree rooted at leaf 0
static int m, allN;                               // allN = number of block states up to complement
static thread_local int N;                        // those of positive weight for the current pattern
static size_t TREES;
static vector<vector<u8>> allStates; static thread_local vector<vector<u8>> leafSet;
static vector<uint32_t> nbr;                      // neighbour lists, padded
static int WIDTH;

// A tree is a number in mixed radix: leaf i (i >= 2) goes to edge e_i of the tree on 0..i-1.
// Edges are named by the clade below them and listed in order of creation.
struct Clades { array<Mask, 24> e; int n; };
static void insertLeaf(Clades& c, int i, int at) {
    Mask x = c.e[at], b = 1 << i;
    for (int j = 0; j < c.n; j++) if (j != at && (c.e[j] & x) == x) c.e[j] |= b;
    c.e[c.n++] = x | b; c.e[c.n++] = b;
}
static Clades decode(size_t id) {
    int d[16]; for (int i = m - 1; i >= 2; i--) { d[i] = id % (2 * i - 3); id /= 2 * i - 3; }
    Clades c; c.n = 1; c.e[0] = 2;
    for (int i = 2; i < m; i++) insertLeaf(c, i, d[i]);
    return c;
}
static size_t encode(const Mask* q, int cnt) {
    Clades c; c.n = 1; c.e[0] = 2; size_t id = 0;
    for (int i = 2; i < m; i++) {
        Mask low = (1 << i) - 1, b = 1 << i, sib = 0; int best = 99;
        for (int j = 0; j < cnt; j++) if (q[j] & b) { Mask r = q[j] & low; int p = __builtin_popcount(r); if (p && p < best) best = p, sib = r; }
        int at = 0; while (c.e[at] != sib) at++;
        id = id * (2 * i - 3) + at; insertLeaf(c, i, at);
    }
    return id;
}
// all regraftings, as clade sets of the rooted tree
static void neighbours(const Clades& c, vector<uint32_t>& out) {
    out.clear(); Mask q[24];
    for (int a = 0; a < c.n; a++) {
        Mask A = c.e[a];
        // 1. move the clade A to another edge x of the rest (no target if A = everything but leaf 0)
        for (int x = 0; x < c.n; x++) {
            Mask X = c.e[x]; if (x == a || (X & A) == X) continue;          // inside A
            Mask Y = X & ~A;                                     // target edge in the tree without A
            int n = 0;
            for (int j = 0; j < c.n; j++) {
                Mask z = c.e[j];
                if ((z & A) == z) { q[n++] = z; continue; }      // A and inside
                Mask r = z & ~A;                                 // z without A
                q[n++] = ((r & Y) == Y && r != Y) ? r | A : r;
            }
            q[n++] = Y | A;
            // duplicates (the suppressed node) do no harm to encode
            out.push_back(encode(q, n));
        }
        // 2. move the complement of A (with leaf 0) to an edge x inside A = reroot A at x
        for (int x = 0; x < c.n; x++) {
            Mask X = c.e[x]; if (X == A || (X & A) != X) continue;
            int n = 0;
            for (int j = 0; j < c.n; j++) {
                Mask z = c.e[j];
                if ((z & A) != z) { q[n++] = z; continue; }      // outside A, contains A or disjoint
                if (z == A) { q[n++] = z; continue; }
                if ((z & X) == X && z != X) q[n++] = A & ~z;     // on the path from x to the old root of A: flipped
                else q[n++] = z;
            }
            q[n++] = A & ~X;
            out.push_back(encode(q, n));
        }
    }
    sort(out.begin(), out.end()); out.erase(unique(out.begin(), out.end()), out.end());
}

template <class W> struct Engine {
    vector<W> wt; vector<W> len; vector<vector<u8>> buf;
    W insertCost(const u8* d, const u8* u, const u8* l) {
        W c = 0; const W* w = wt.data();
#pragma omp simd reduction(+ : c)
        for (int i = 0; i < N; i++) { u8 x = d[i] & u[i]; x = x ? x : 3; c += (x & l[i]) ? W(0) : w[i]; }
        return c;
    }
    static void join(const u8* p, const u8* q, u8* r) { for (int i = 0; i < N; i++) { u8 x = p[i] & q[i]; r[i] = x ? x : 3; } }
    // t given by clades on leaves 0..i-1; L its length; id its number
    void rec(const Clades& c, int i, W L, size_t id) {
        int n = c.n; vector<vector<u8>> down(n, vector<u8>(N)), up(n, vector<u8>(N));
        vector<int> ord(n); for (int j = 0; j < n; j++) ord[j] = j;
        sort(ord.begin(), ord.end(), [&](int a, int b) { return __builtin_popcount(c.e[a]) < __builtin_popcount(c.e[b]); });
        vector<array<int, 2>> kid(n, {-1, -1});
        for (int s = 0; s < n; s++) for (int t = s + 1; t < n; t++) if ((c.e[ord[s]] & c.e[ord[t]]) == c.e[ord[s]]) { auto& k = kid[ord[t]]; k[k[0] >= 0] = ord[s]; break; }
        for (int j : ord) if (kid[j][0] < 0) down[j] = leafSet[__builtin_ctz(c.e[j])]; else join(down[kid[j][0]].data(), down[kid[j][1]].data(), down[j].data());
        up[ord[n - 1]] = leafSet[0];
        for (int s = n - 1; s >= 0; s--) { int j = ord[s]; if (kid[j][0] < 0) continue; for (int h = 0; h < 2; h++) join(up[j].data(), down[kid[j][1 - h]].data(), up[kid[j][h]].data()); }
        for (int e = 0; e < n; e++) {
            W l = L + insertCost(down[e].data(), up[e].data(), leafSet[i].data()); size_t z = id * n + e;
            if (i == m - 1) len[z] = l; else { Clades d = c; insertLeaf(d, i, e); rec(d, i + 1, l, z); }
        }
    }
    void run() {
        len.assign(TREES, 0); Clades c; c.n = 1; c.e[0] = 2; W L = 0;
        for (int i = 0; i < N; i++) if (!(leafSet[0][i] & leafSet[1][i])) L += wt[i];
        rec(c, 2, L, 0);
    }
};

static void parse(const string& s, size_t& p, vector<Mask>& cl, Mask& me) {
    if (s[p] == '(') { p++; Mask a, b; parse(s, p, cl, a); p++; parse(s, p, cl, b); p++; me = a | b; }
    else { int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0'); me = 1 << v; }
    cl.push_back(me);
}
static size_t treeId(const string& s) {
    vector<Mask> cl; Mask r; size_t p = 0; parse(s, p, cl, r); Mask all = (1 << m) - 1; vector<Mask> q;
    for (Mask x : cl) { if (x == all) continue; if (x & 1) x = all & ~x; if (x) q.push_back(x); }
    q.push_back(all & ~1); sort(q.begin(), q.end()); q.erase(unique(q.begin(), q.end()), q.end());
    return encode(q.data(), q.size());
}
static string text(size_t id) {
    Clades c = decode(id);
    auto go = [&](auto&& self, Mask x) -> string {
        if (__builtin_popcount(x) == 1) return to_string(__builtin_ctz(x));
        Mask best = 0; for (int j = 0; j < c.n; j++) { Mask y = c.e[j]; if (y != x && (y & x) == y && __builtin_popcount(y) > __builtin_popcount(best)) best = y; }
        return "(" + self(self, best) + "," + self(self, x & ~best) + ")";
    };
    return "(0," + go(go, (1 << m) - 2) + ")";
}
typedef array<double, 3> Ser;
static Ser mul(const Ser& a, const Ser& b) { return {a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[1] * b[1] + a[2] * b[0]}; }

// smallest E = excess of S over T by regrafting distance of S from T (NNI neighbours apart), and the
// smallest E / distance; accumulated over all patterns
struct Record { double v = 1e300; string who; };
static Record rec_[8]; static long long nonpos = 0, pairs_ = 0;       // 0 = NNI, 1 = other regrafting neighbours, i = distance i, 7 = E / distance
template <class W> static void solve(const vector<W>& wt, size_t T, double unit, double eps, const string& line) {
    Engine<W> g; g.wt = wt; g.run(); W lt = g.len[T];
    vector<signed char> dist(TREES, -1); vector<uint32_t> q{(uint32_t)T}; dist[T] = 0;
    for (size_t h = 0; h < q.size(); h++) for (int j = 0; j < WIDTH; j++) { uint32_t x = nbr[(size_t)q[h] * WIDTH + j]; if (dist[x] < 0) dist[x] = dist[q[h]] + 1, q.push_back(x); }
    Clades tc = decode(T); vector<Mask> own(tc.e.begin(), tc.e.begin() + tc.n); sort(own.begin(), own.end());
    double v[8]; size_t a[8]; for (int c = 0; c < 8; c++) v[c] = 1e300, a[c] = 0; long long bad = 0;
    for (size_t s = 0; s < TREES; s++) {
        if (s == T) continue;
        double E = 2 * unit * double(g.len[s] - lt); int c = min<int>(dist[s], 6);
        if (c == 1) { Clades d = decode(s); int miss = 0; for (int i = 0; i < d.n; i++) miss += !binary_search(own.begin(), own.end(), d.e[i]); c = miss > 1; }
        bad += E <= eps; if (E < v[c]) v[c] = E, a[c] = s;
        if (E / dist[s] < v[7]) v[7] = E / dist[s], a[7] = s;
    }
#pragma omp critical
    { nonpos += bad; pairs_ += TREES - 1; for (int c = 0; c < 8; c++) if (v[c] < rec_[c].v - 1e-12) rec_[c].v = v[c], rec_[c].who = line + " S=" + text(a[c]); }
}

// drop block states of weight 0
template <class W> static void compress(vector<W>& wt) {
    int c = 0;
    for (int i = 0; i < N; i++) if (wt[i] != 0) { wt[c] = wt[i]; for (auto& x : leafSet) x[c] = x[i]; c++; }
    N = c; wt.resize(c); for (auto& x : leafSet) x.resize(c);
}

int main(int argc, char** argv) {
    m = atoi(argv[1]); (void)argc;
    TREES = 1; for (int i = 3; i < m; i++) TREES *= 2 * i - 3;
    allStates.assign(m, {}); vector<int> c(m, 1);
    while (true) {
        int f = 0; while (f < m && c[f] == 3) f++;
        if (f < m && c[f] == 1) for (int i = 0; i < m; i++) allStates[i].push_back(c[i]);
        int i = 0; while (i < m && c[i] == 3) c[i++] = 1;
        if (i == m) break;
        c[i]++;
    }
    allN = allStates[0].size(); WIDTH = 2 * (m - 3) * (2 * m - 7);
    nbr.assign(TREES * WIDTH, 0); bool good = true;
#pragma omp parallel
    {
        vector<uint32_t> o;
#pragma omp for schedule(dynamic, 256)
        for (size_t s = 0; s < TREES; s++) {
            Clades d = decode(s); if (encode(d.e.data(), d.n) != s) good = false;
            neighbours(d, o); o.erase(remove(o.begin(), o.end(), (uint32_t)s), o.end());
            if ((int)o.size() != WIDTH) { good = false; continue; }        // known size of the regrafting neighbourhood
            copy(o.begin(), o.end(), nbr.begin() + s * WIDTH);
        }
    }
    if (!good) { puts("SELF-CHECK FAILED"); return 1; }
    fprintf(stderr, "m=%d trees=%zu regraftings each=%d states=%d\n", m, TREES, WIDTH, allN);
    vector<string> in; string x; while (getline(cin, x)) if (x.size()) in.push_back(x);
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t q = 0; q < in.size(); q++) {
        stringstream st(in[q]); string ks, sz, t; st >> ks >> sz >> t;
        vector<int> size; { stringstream y(sz); string v; while (getline(y, v, ',')) size.push_back(atoi(v.c_str())); }
        size_t T = treeId(t); Clades tc = decode(T);
        N = allN; leafSet = allStates;
        vector<int> l(N, 0);
        { vector<int> ord(tc.n); for (int j = 0; j < tc.n; j++) ord[j] = j; sort(ord.begin(), ord.end(), [&](int a, int b) { return __builtin_popcount(tc.e[a]) < __builtin_popcount(tc.e[b]); });
          vector<vector<u8>> d(tc.n);
          for (int s = 0; s < tc.n; s++) {
              Mask me = tc.e[ord[s]]; if (!(me & (me - 1))) { d[s] = leafSet[__builtin_ctz(me)]; continue; }
              vector<int> k; Mask got = 0; for (int r = s - 1; r >= 0; r--) { Mask y = tc.e[ord[r]]; if ((y & me) == y && !(y & got)) k.push_back(r), got |= y; }
              d[s].resize(N); for (int i = 0; i < N; i++) { u8 v = d[k[0]][i] & d[k[1]][i]; d[s][i] = v ? v : 3; l[i] += !v; }
          }
          for (int i = 0; i < N; i++) l[i] += !(d[tc.n - 1][i] & leafSet[0][i]); }
        if (ks[0] == 'i') {
            double lam = atof(ks.c_str() + 4); int small = 0; for (int v : size) small += v;
            vector<array<Ser, 2>> ser(m);
            for (int i = 0; i < m; i++) {
                if (size[i] == 0) { Ser is{1. / 3, -4. / 27, 6. / 243}, lm{1, 2. / 3, 5. / 27}; ser[i] = {is, mul(lm, is)}; continue; }
                vector<double> U(40, 0), B(40, 0); U[0] = 1;
                for (int z = 1; z < size[i]; z++) { auto u = U; for (int j = 0; j < 40; j++) U[j] += B[j]; for (int j = 39; j > 0; j--) B[j] = 2 * u[j - 1]; B[0] = 0; }
                for (int h = 0; h < 2; h++) { Ser r{0, 0, 0}; auto& V = h ? B : U; for (int j = 0; j < 40; j++) { r[0] += V[j]; r[1] += j * V[j]; r[2] += j * j * V[j] / 2; } for (auto& v : r) v /= exp2(size[i]); ser[i][h] = r; }
            }
            vector<double> wt(N);
            for (int i = 0; i < N; i++) { Ser y{1, (double)l[i], l[i] * l[i] / 2.0}; for (int j = 0; j < m; j++) y = mul(y, ser[j][leafSet[j][i] == 3]); wt[i] = y[1] * (small / 3.0 - 7.0 / 6 + lam) - y[2]; }
            compress(wt); solve<double>(wt, T, 13.5, 1e-9, in[q]);
        } else {
            int k = atoi(ks.c_str()); vector<array<vector<long long>, 2>> P(m);
            for (int i = 0; i < m; i++) { vector<long long> U(k + 1, 0), B(k + 1, 0); U[0] = 1; for (int z = 1; z < size[i]; z++) { auto u = U; for (int j = 0; j <= k; j++) U[j] += B[j]; for (int j = k; j > 0; j--) B[j] = 2 * u[j - 1]; B[0] = 0; } P[i] = {U, B}; }
            vector<int> wt(N); long long total = 0;
            for (int i = 0; i < N; i++) {
                vector<long long> y(k + 1, 0); if (l[i] > k) { wt[i] = 0; continue; } y[l[i]] = 1;
                for (int j = 0; j < m; j++) { auto& p = P[j][leafSet[j][i] == 3]; vector<long long> v(k + 1, 0); for (int a = 0; a <= k; a++) if (y[a]) for (int b = 0; a + b <= k; b++) v[a + b] += y[a] * p[b]; y = v; }
                wt[i] = y[k]; total += y[k] * m;
            }
            if (total >= (1ll << 31)) { puts("overflow, use smaller n"); exit(1); }
            compress(wt); solve<int>(wt, T, 1, 0, in[q]);
        }
    }
    printf("m=%d patterns=%zu pairs=%lld excess<=0: %lld\n", m, in.size(), pairs_, nonpos);
    const char* name[8] = {"NNI neighbour", "other regrafting", "distance 2", "distance 3", "distance 4", "distance 5", "distance 6+", "excess/distance"};
    for (int c = 0; c < 8; c++) if (rec_[c].who.size()) printf("  %-17s %.8g at %s\n", name[c], rec_[c].v, rec_[c].who.c_str());
}
