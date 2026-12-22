// Every labelled tree T' against a given T, no pruning, no symmetry: the excess and the two
// inequalities of schranke-5k/BEWEIS.md, section 4. With t = l(.,T), s = l(.,T'):
//   P = sum_{t=k} (s-k)_+ ,  N = sum_{t=k} (k-s)_+ ,  c = #{t <= k-1, s >= k},
//   (U) P > c     (L) c >= N     excess = P - N.
// Trees with n-1 leaves are enumerated by leaf insertion; from the bit-sliced changes s of such a
// tree the values for all 2n-5 positions of the last leaf follow by three population counts.
// stdin: "<k> <nested tree>" per line.  usage: ul_exhaustive [threads]     (n <= 16)
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef uint64_t u64;
static const int MAXN = 16, MAXW = 64;
struct Nest { int leaf, l, r; };
static vector<Nest> nest;
static int parse(const string& s, size_t& p) {
    if (s[p] == '(') { p++; int a = parse(s, p); p++; int b = parse(s, p); p++; nest.push_back({-1, a, b}); }
    else { int v = 0; while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0'); nest.push_back({v, -1, -1}); }
    return (int)nest.size() - 1;
}
static int fitch(int v, unsigned f, int& c) {
    if (nest[v].leaf >= 0) return 1 << ((f >> nest[v].leaf) & 1);
    int a = fitch(nest[v].l, f, c), b = fitch(nest[v].r, f, c);
    if (a & b) return a & b;
    c++; return 3;
}
static int n, k, WA, W;                              // words 0..WA-1: t = k, words WA..W-1: 1 <= t < k
static u64 X[MAXN][MAXW], valid[MAXW];
struct Stat {
    long long trees = 0, badU = 0, tieU = 0, badL = 0, tieL = 0, better = 0, equal = 0, minE = 1LL << 60, minEcount = 0;
    double minPc = 1e18, minCN = 1e18; string exL, exU;
    void merge(const Stat& o) {
        trees += o.trees; badU += o.badU; tieU += o.tieU; badL += o.badL; tieL += o.tieL; better += o.better; equal += o.equal;
        if (o.minE < minE) { minE = o.minE; minEcount = 0; } if (o.minE == minE) minEcount += o.minEcount;
        if (o.minPc < minPc) { minPc = o.minPc; exU = o.exU; } if (o.minCN < minCN) { minCN = o.minCN; exL = o.exL; }
    }
};
struct Worker {
    int par[2 * MAXN], ch[2 * MAXN][2], leaf[2 * MAXN], nodes, top;       // rooted below leaf 0
    alignas(64) u64 da[2 * MAXN][MAXW], db[2 * MAXN][MAXW], ua[2 * MAXN][MAXW], ub[2 * MAXN][MAXW], s0[MAXW], s1[MAXW], s2[MAXW], s3[MAXW];
    Stat st;
    int attach(int v, int x) {
        int w = nodes++, y = nodes++; leaf[y] = x; leaf[w] = -1; par[w] = par[v];
        if (par[v] < 0) top = w; else ch[par[v]][ch[par[v]][1] == v] = w;
        ch[w][0] = v; ch[w][1] = y; par[v] = par[y] = w; return w;
    }
    void detach(int v) { int w = par[v]; par[v] = par[w]; if (par[w] < 0) top = v; else ch[par[w]][ch[par[w]][1] == w] = v; nodes -= 2; }
    string text(int v) { return leaf[v] >= 0 ? to_string(leaf[v]) : "(" + text(ch[v][0]) + "," + text(ch[v][1]) + ")"; }
    void join(const u64* pa, const u64* pb, const u64* qa, const u64* qb, u64* ra, u64* rb) {
        for (int w = 0; w < W; w++) { u64 i = pa[w] & qa[w], j = pb[w] & qb[w], e = ~(i | j); ra[w] = i | e; rb[w] = j | e; }
    }
    void count(const u64* pa, const u64* pb, const u64* qa, const u64* qb) {   // add one change where disjoint
        for (int w = 0; w < W; w++) {
            u64 e = ~((pa[w] & qa[w]) | (pb[w] & qb[w])), c;
            c = s0[w] & e; s0[w] ^= e; e = c; c = s1[w] & e; s1[w] ^= e; e = c; c = s2[w] & e; s2[w] ^= e; s3[w] ^= c;
        }
    }
    void downs(int v) {
        if (leaf[v] >= 0) { for (int w = 0; w < W; w++) { da[v][w] = ~X[leaf[v]][w]; db[v][w] = X[leaf[v]][w]; } return; }
        int c = ch[v][0], d = ch[v][1]; downs(c); downs(d);
        join(da[c], db[c], da[d], db[d], da[v], db[v]); count(da[c], db[c], da[d], db[d]);
    }
    void ups(int v) {
        if (leaf[v] >= 0) return;
        int c = ch[v][0], d = ch[v][1];
        join(ua[v], ub[v], da[d], db[d], ua[c], ub[c]); join(ua[v], ub[v], da[c], db[c], ua[d], ub[d]); ups(c); ups(d);
    }
    void last() {
        int x = n - 1;
        for (int w = 0; w < W; w++) { s0[w] = s1[w] = s2[w] = s3[w] = 0; ua[top][w] = ~X[0][w]; ub[top][w] = X[0][w]; }
        downs(top); count(da[top], db[top], ua[top], ub[top]); ups(top);
        u64 ge[MAXW], km1[MAXW]; long long P0 = 0, N0 = 0, c0 = 0;
        for (int w = 0; w < W; w++) {
            u64 g = 0, e = 0;
            for (int v = 0; v < 16; v++) {
                u64 q = (v & 1 ? s0[w] : ~s0[w]) & (v & 2 ? s1[w] : ~s1[w]) & (v & 4 ? s2[w] : ~s2[w]) & (v & 8 ? s3[w] : ~s3[w]) & valid[w];
                if (v >= k) g |= q; if (v == k - 1) e = q;
                if (w < WA) { if (v > k) P0 += (v - k) * __builtin_popcountll(q); if (v < k) N0 += (k - v) * __builtin_popcountll(q); }
                else if (v >= k) c0 += __builtin_popcountll(q);
            }
            ge[w] = g; km1[w] = e;
        }
        const u64* s = X[x];
        for (int v = 0; v < nodes; v++) {
            long long dP = 0, dN = 0, dc = 0;
            const u64 *pa = da[v], *pb = db[v], *qa = ua[v], *qb = ub[v];
            for (int w = 0; w < W; w++) {
                u64 i = pa[w] & qa[w], j = pb[w] & qb[w], e = ~(i | j), a = i | e, b = j | e, g = ((s[w] & ~b) | (~s[w] & ~a)) & valid[w];
                if (w < WA) { dP += __builtin_popcountll(g & ge[w]); dN += __builtin_popcountll(g & ~ge[w]); }
                else dc += __builtin_popcountll(g & km1[w]);
            }
            long long P = 2 * (P0 + dP), N = 2 * (N0 - dN), c = 2 * (c0 + dc), E = P - N;
            st.trees++;
            if (P == 0 && N == 0 && c == 0) { st.trees--; own++; continue; }      // T itself (or same classes)
            st.badU += P < c; st.tieU += P == c; st.badL += c < N; st.tieL += c == N; st.better += E < 0; st.equal += E == 0;
            if (E < st.minE) { st.minE = E; st.minEcount = 0; } st.minEcount += E == st.minE;
            auto show = [&] { attach(v, x); string t = "(0," + text(top) + ") P=" + to_string(P) + " c=" + to_string(c) + " N=" + to_string(N); detach(v); return t; };
            if (c && (double)P / c < st.minPc) { st.minPc = (double)P / c; st.exU = show(); }
            if (N && (double)c / N < st.minCN) { st.minCN = (double)c / N; st.exL = show(); }
        }
    }
    long long own = 0;
    void go(int x) { if (x == n - 1) { last(); return; } int m = nodes; for (int v = 0; v < m; v++) { attach(v, x); go(x + 1); detach(v); } }
    void start() { nodes = 1; top = 0; par[0] = -1; leaf[0] = 1; attach(0, 2); }
};

int main(int argc, char** argv) {
    int threads = argc > 1 ? atoi(argv[1]) : 1; string s;
    while (cin >> k >> s) {
        nest.clear(); size_t p = 0; int root = parse(s, p); n = ((int)nest.size() + 1) / 2;
        vector<unsigned> A, B;
        for (unsigned f = 2; f < 1u << n; f += 2) { int c = 0; fitch(root, f, c); if (c == k) A.push_back(f); else if (c < k) B.push_back(f); }
        WA = ((A.size() + 63) / 64 + 7) / 8 * 8; W = WA + ((B.size() + 63) / 64 + 7) / 8 * 8;
        if (W > MAXW || n < 5) { fprintf(stderr, "size\n"); return 2; }
        for (auto& r : X) fill(r, r + MAXW, 0); fill(valid, valid + MAXW, 0);
        auto put = [&](const vector<unsigned>& C, int w0) { for (size_t j = 0; j < C.size(); j++) { valid[w0 + j / 64] |= 1ull << (j % 64); for (int i = 0; i < n; i++) if (C[j] >> i & 1) X[i][w0 + j / 64] |= 1ull << (j % 64); } };
        put(A, 0); put(B, WA);
        atomic<int> next{0}; vector<Stat> st(threads); vector<long long> own(threads, 0); vector<thread> team;
        for (int i = 0; i < threads; i++) team.emplace_back([&, i] {
            auto* w = new Worker;
            for (int j; (j = next++) < 15;) {                 // jobs: positions of leaves 3 and 4
                w->start(); w->attach(j / 5, 3); w->attach(j % 5, 4); w->go(5);
            }
            st[i] = w->st; own[i] = w->own; delete w;
        });
        for (auto& t : team) t.join();
        Stat r; long long o = 0; for (int i = 0; i < threads; i++) { r.merge(st[i]); o += own[i]; }
        if (o != 1) { fprintf(stderr, "T met %lld times\n", o); return 3; }
        printf("n=%d k=%d trees=%lld excess: better=%lld tie=%lld min=%lld (x%lld) | U: violated=%lld tie=%lld min P/c=%.4f %s | L: violated=%lld tie=%lld min c/N=%.4f %s | T=%s\n",
               n, k, r.trees, r.better, r.equal, r.minE, r.minEcount, r.badU, r.tieU, r.minPc, r.exU.c_str(), r.badL, r.tieL, r.minCN, r.exL.c_str(), s.c_str());
        fflush(stdout);
    }
}
