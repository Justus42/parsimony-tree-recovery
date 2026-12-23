// Tree search for S with small  ratio = V [z^k](1+2z)^a Delta / [z^(k-1)](1+2z)^a H  (or the excess e) for a given T.
//
// Usage: climb n chars seed seconds minblocks starts source      chars = 0: all 2^(n-1) characters (exact), else a random sample
//   source: a file with one T per line (insertion digits, rest of the line after '|' ignored), or  random
// Only pairs with at least minblocks maximal common blocks are accepted (at most 9 blocks are settled in kleine-bloecke/).
// Output: per T the smallest e, the smallest ratio at a = 0 and at one middle a, each with S, and every value <= 0.
// A sample only gives estimates; every pair reported from a sample has to be recounted exactly.
#include <immintrin.h>
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
typedef __m512i V;
typedef unsigned __int128 Mask;
const int CH = 32;                                   // words (512 characters each) handled together
int n, L;
struct Msg { V a[CH], b[CH]; };
inline void join(const Msg& x, const Msg& y, Msg& z) {
    for (int w = 0; w < CH; w++) {
        V a = _mm512_ternarylogic_epi64(_mm512_or_si512(x.a[w], y.a[w]), x.b[w], y.b[w], 0x10);
        V b = _mm512_ternarylogic_epi64(_mm512_or_si512(x.b[w], y.b[w]), x.a[w], y.a[w], 0x10);
        z.a[w] = a; z.b[w] = b;
    }
}
inline int conflict(const Msg& x, const Msg& y) {
    V s = _mm512_setzero_si512();
    for (int w = 0; w < CH; w++)
        s = _mm512_add_epi64(s, _mm512_popcnt_epi64(_mm512_or_si512(_mm512_and_si512(x.a[w], y.b[w]), _mm512_and_si512(x.b[w], y.a[w]))));
    return _mm512_reduce_add_epi64(s);
}

struct Tree { vector<int> par, l, r; int top; };     // leaves 0..n-1 (0 is the root), inner nodes n..2n-3
Tree from_digits(const vector<int>& d) {
    Tree t; t.par.assign(2 * n - 2, -1); t.l = t.r = t.par; t.top = 1; t.par[1] = 0;
    for (int i = 2; i < n; i++) {
        int e = d[i - 2], c = e < i - 1 ? e + 1 : n + (e - (i - 1)), p = n + i - 2, g = t.par[c];
        t.l[p] = c; t.r[p] = i; t.par[c] = t.par[i] = p; t.par[p] = g;
        if (g == 0) t.top = p; else (t.l[g] == c ? t.l[g] : t.r[g]) = p;
    }
    return t;
}
vector<int> preorder(const Tree& t, int v) {
    vector<int> o, st{v};
    while (!st.empty()) { int x = st.back(); st.pop_back(); o.push_back(x); if (x >= n) { st.push_back(t.l[x]); st.push_back(t.r[x]); } }
    return o;
}
string text(const Tree& t, int v) { return v < n ? to_string(v) : "(" + text(t, t.l[v]) + "," + text(t, t.r[v]) + ")"; }
string text(const Tree& t) { return "(0," + text(t, t.top) + ")"; }

inline void replace_kid(Tree& t, int g, int c, int p) { if (g == 0) t.top = p; else (t.l[g] == c ? t.l[g] : t.r[g]) = p; t.par[p] = g; }
// Move: down = prune the subtree at v and attach it to the edge above w; up = prune everything outside v, attach to the edge above w inside v.
struct Move { int v, w; bool up; };
Tree regraft(const Tree& s, const Move& m) {
    Tree t = s;
    if (!m.up) {
        int p = t.par[m.v], sib = t.l[p] == m.v ? t.r[p] : t.l[p], g = t.par[p];
        replace_kid(t, g, p, sib);
        int h = t.par[m.w]; replace_kid(t, h, m.w, p);
        t.l[p] = m.w; t.r[p] = m.v; t.par[m.w] = t.par[m.v] = p;
    } else {
        // re-root the subtree at v on the edge above w: reverse the path from w's parent up to v
        vector<int> path; for (int x = t.par[m.w]; x != m.v; x = t.par[x]) path.push_back(x);    // w's parent ... child of v
        if (path.empty()) return t;                      // the same tree again
        int below = m.w, last = path.back(), other = t.l[m.v] == last ? t.r[m.v] : t.l[m.v];
        // path[i] keeps its kid outside the path and gets path[i+1] (or 'other') as second kid
        for (size_t i = 0; i < path.size(); i++) {
            int x = path[i], nx = i + 1 < path.size() ? path[i + 1] : other;
            (t.l[x] == below ? t.l[x] : t.r[x]) = nx; t.par[nx] = x; below = x;
        }
        t.l[m.v] = m.w; t.r[m.v] = path[0]; t.par[m.w] = t.par[path[0]] = m.v;
    }
    return t;
}

// ---- common blocks via hashes of rooted subtrees ----
uint64_t mix(uint64_t x) { x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 27; x *= 0x94d049bb133111ebull; return x ^ x >> 31; }
inline uint64_t hj(uint64_t a, uint64_t b) { return mix(a * b + (a ^ b) * 0x9e3779b97f4a7c15ull + a + b); }
struct Dir { uint64_t h; Mask m; int size; };
void directed(const Tree& t, vector<Dir>& out) {
    static thread_local vector<Dir> dn, up; dn.resize(2 * n); up.resize(2 * n); out.clear();
    vector<int> o = preorder(t, t.top);
    auto leaf = [&](int i) { return Dir{mix(i + 12345), (Mask)1 << i, 1}; };
    auto jn = [&](const Dir& a, const Dir& b) { return Dir{hj(a.h, b.h), a.m | b.m, a.size + b.size}; };
    for (int i = o.size() - 1; i >= 0; i--) { int v = o[i]; dn[v] = v < n ? leaf(v) : jn(dn[t.l[v]], dn[t.r[v]]); }
    up[t.top] = leaf(0);
    for (int v : o) { if (v >= n) { up[t.l[v]] = jn(up[v], dn[t.r[v]]); up[t.r[v]] = jn(up[v], dn[t.l[v]]); } out.push_back(dn[v]); out.push_back(up[v]); }
}
int blocks(const unordered_set<uint64_t>& th, const Tree& s, vector<int>* sizes = nullptr) {
    static thread_local vector<Dir> d; directed(s, d);
    static thread_local vector<int> idx; idx.clear();
    for (size_t i = 0; i < d.size(); i++) if (th.count(d[i].h)) idx.push_back(i);
    sort(idx.begin(), idx.end(), [&](int a, int b) { return d[a].size > d[b].size; });
    Mask used = 0; int c = 0;
    for (int i : idx) if (!(d[i].m & used)) { used |= d[i].m; c++; if (sizes) sizes->push_back(d[i].size); }
    return c;
}

struct Data {                                        // characters sorted by t
    int chunks; vector<int> cls; vector<Msg> leaf;   // leaf[i * chunks + c]
    vector<double> tsum; vector<double> count;
};
int fitch_len(const Tree& t, const vector<int>& post, const vector<uint8_t>& x) {
    static thread_local vector<uint8_t> f; f.resize(2 * n);
    int c = 0;
    for (int v : post) if (v < n) f[v] = x[v] ? 2 : 1; else { int a = f[t.l[v]], b = f[t.r[v]]; if (a & b) f[v] = a & b; else { f[v] = 3; c++; } }
    return c + !(f[t.top] & (x[0] ? 2 : 1));
}
Data prepare(const Tree& T, long long chars, mt19937_64& g) {
    Data D; vector<int> o = preorder(T, T.top); reverse(o.begin(), o.end());
    long long N = chars ? chars : 1ll << (n - 1);
    vector<vector<uint8_t>> row(n, vector<uint8_t>()); vector<vector<long long>> cl(L + 1);
    vector<uint8_t> x(n);
    vector<Mask> all(N);
    for (long long i = 0; i < N; i++) {
        Mask m = 0;
        if (chars) { m = ((Mask)g() << 64 | g()); if (n < 128) m &= ((Mask)1 << n) - 1; if (m & 1) m ^= n < 128 ? ((Mask)1 << n) - 1 : ~(Mask)0; } else m = (Mask)i << 1;
        all[i] = m; for (int j = 0; j < n; j++) x[j] = m >> j & 1;
        cl[fitch_len(T, o, x)].push_back(i);
    }
    D.tsum.assign(L + 1, 0); D.count = D.tsum;
    vector<long long> seq; const long long U = CH * 512;
    for (int j = 0; j <= L; j++) {
        D.count[j] = cl[j].size(); D.tsum[j] = (double)j * cl[j].size();
        for (long long i : cl[j]) seq.push_back(i);
        while (seq.size() % U) seq.push_back(-1);
        while (D.cls.size() < seq.size() / U) D.cls.push_back(j);
    }
    D.chunks = D.cls.size(); D.leaf.assign((size_t)n * D.chunks, Msg());
    for (int i = 0; i < n; i++) for (int c = 0; c < D.chunks; c++) {
        uint64_t *a = (uint64_t*)D.leaf[(size_t)i * D.chunks + c].a, *b = (uint64_t*)D.leaf[(size_t)i * D.chunks + c].b;
        for (long long q = 0; q < U; q++) { long long id = seq[c * U + q]; bool y = id >= 0 && (all[id] >> i & 1); (y ? b : a)[q / 64] |= 1ull << (q % 64); }
    }
    return D;
}

// All SPR/TBR-type neighbours of S with their vectors c_j = sum over t = j of l(x, S').
void neighbours(const Tree& s, const Data& D, vector<Move>& mv, vector<float>& cost, vector<double>& own) {
    vector<int> o = preorder(s, s.top);
    vector<vector<int>> restord(2 * n), subord(2 * n);
    mv.clear(); vector<int> startd(2 * n, -1), startu(2 * n, -1);
    vector<vector<char>> inside(2 * n);
    for (int v : o) {
        if (v == s.top) continue;
        vector<int> sub = preorder(s, v); vector<char> in(2 * n, 0); for (int x : sub) in[x] = 1;
        int p = s.par[v]; startd[v] = mv.size();
        for (int x : o) if (!in[x] && x != p) { restord[v].push_back(x); mv.push_back({v, x, false}); }
    }
    for (int v : o) if (v >= n) {
        vector<int> sub = preorder(s, v); startu[v] = mv.size();
        for (int x : sub) if (x != v) { subord[v].push_back(x); mv.push_back({v, x, true}); }
    }
    cost.assign(mv.size() * (L + 1), 0); own.assign(L + 1, 0);
    static thread_local vector<Msg> dn, up, d2, u2; dn.resize(2 * n); up.resize(2 * n); d2.resize(2 * n); u2.resize(2 * n);
    Msg e;
    vector<int> cf(2 * n);
    for (int c = 0; c < D.chunks; c++) {
        int j = D.cls[c]; int c0 = 0;
        for (int i = o.size() - 1; i >= 0; i--) { int v = o[i]; if (v < n) dn[v] = D.leaf[(size_t)v * D.chunks + c]; else { join(dn[s.l[v]], dn[s.r[v]], dn[v]); c0 += conflict(dn[s.l[v]], dn[s.r[v]]); } }
        up[s.top] = D.leaf[c]; c0 += conflict(up[s.top], dn[s.top]); own[j] += c0;
        for (int v : o) if (v >= n) { join(up[v], dn[s.r[v]], up[s.l[v]]); join(up[v], dn[s.l[v]], up[s.r[v]]); }
        for (int v : o) {
            if (v != s.top) {
                int p = s.par[v], sib = s.l[p] == v ? s.r[p] : s.l[p];
                // rest tree: sib takes the place of p; new down messages above p
                static thread_local vector<char> ch; ch.assign(2 * n, 0);
                auto D2 = [&](int x) -> const Msg& { return ch[x] ? d2[x] : dn[x]; };
                int below = p; const Msg* bm = &dn[sib];
                for (int g = s.par[p]; g != 0; g = s.par[g]) { int ot = s.l[g] == below ? s.r[g] : s.l[g]; join(*bm, dn[ot], d2[g]); ch[g] = 1; bm = &d2[g]; below = g; }
                auto kid = [&](int x) { return x == p ? sib : x; };
                int top = kid(s.top); u2[top] = D.leaf[c];
                int base = 0; bool first = true; vector<int>& ro = restord[v];
                for (size_t q = 0; q < ro.size(); q++) {
                    int x = ro[q];
                    if (x >= n) { int a = kid(s.l[x]), b = kid(s.r[x]); join(u2[x], D2(b), u2[a]); join(u2[x], D2(a), u2[b]); }
                    join(u2[x], D2(x), e); cf[q] = conflict(e, dn[v]);
                    if (x == sib) { base = cf[q]; first = false; }
                }
                (void)first;
                for (size_t q = 0; q < ro.size(); q++) cost[(startd[v] + q) * (L + 1) + j] += c0 - base + cf[q];
            }
            if (v >= n) {
                u2[s.l[v]] = dn[s.r[v]]; u2[s.r[v]] = dn[s.l[v]];
                vector<int>& so = subord[v]; int base = 0;
                for (size_t q = 0; q < so.size(); q++) {
                    int x = so[q];
                    if (x >= n) { join(u2[x], dn[s.r[x]], u2[s.l[x]]); join(u2[x], dn[s.l[x]], u2[s.r[x]]); }
                    join(u2[x], dn[x], e); cf[q] = conflict(e, up[v]);
                    if (x == s.l[v]) base = cf[q];
                }
                for (size_t q = 0; q < so.size(); q++) cost[(startu[v] + q) * (L + 1) + j] += c0 - base + cf[q];
            }
        }
    }
}

struct Measure { string name; vector<double> num, den; };
double lchoose(double a, double b) { return b < 0 || b > a ? -1e300 : lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1); }
Measure measure(int a, int k) {                      // rows on d_j, a common factor is irrelevant
    Measure m; m.name = "a=" + to_string(a) + ",k=" + to_string(k); m.num.assign(L + 1, 0); m.den = m.num;
    auto f = [&](int kk, int j) { return kk < j ? 0.0 : exp(lchoose(a, kk - j) + (kk - j) * log(2.0) - (a * log(3.0))); };
    double v = (2.0 * n + 6 * a) / 27;
    for (int j = 0; j <= L; j++) { m.num[j] = v * f(k, j); double s = 0; for (int i = j; i <= L; i++) s += f(k - 1, i); m.den[j] = s; }
    return m;
}
Measure excess() {
    Measure m; m.name = "e"; for (int j = 0; j <= L; j++) { m.num.push_back(-3.0 * j * (j - 1) + 2.0 * (n - 5) * j); m.den.push_back(-6.0 * j); }
    // sum d_j = 0 for the full count, so constants are free; centring at the mean n/3 - 2/9 removes most sampling noise
    double t = n / 3.0 - 2.0 / 9, c = -3.0 * t * (t - 1) + 2.0 * (n - 5) * t;
    for (int j = 0; j <= L; j++) { m.num[j] -= c; m.den[j] += 6 * t; }
    return m;
}
template <class F> double quot(const Measure& m, const F* c, const Data& D) {
    double u = 0, v = 0; for (int j = 0; j <= L; j++) { double d = c[j] - D.tsum[j]; u += m.num[j] * d; v += m.den[j] * d; }
    return v > 1e-9 ? u / v : (v < -1e-9 ? -1e9 : 1e9);        // a negative denominator is reported as well
}

vector<int> random_digits(mt19937_64& g) {
    vector<int> d; int type = g() % 5;
    for (int i = 2; i < n; i++) {
        int E = 2 * i - 3;
        if (type == 0) d.push_back(g() % E);                                              // uniform
        else if (type == 1) d.push_back(g() % (i - 1));                                   // Yule: only leaf edges
        else if (type == 2) d.push_back(max(0, i - 2 - (int)(g() % 3)));                  // near a caterpillar
        else if (type == 3) d.push_back(i - 2 - (g() % 2 ? 0 : (int)(g() % min(i - 1, 6))));
        else d.push_back(i & 1 ? (int)(g() % (i - 1)) : max(0, (i - 2) / 2));             // balanced-like
    }
    return d;
}

int main(int argc, char** argv) {
    n = atoi(argv[1]); L = n / 2; long long chars = atoll(argv[2]); unsigned long long seed = atoll(argv[3]); double limit = atof(argv[4]);
    int minb = atoi(argv[5]), starts = atoi(argv[6]); string src = argv[7];
    auto t0 = chrono::steady_clock::now(); auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<vector<int>> list;
    if (src != "random") { ifstream f(src); string line; while (getline(f, line)) { istringstream a(line.substr(0, line.find('|'))); vector<int> d; int x; while (a >> x) d.push_back(x); if ((int)d.size() == n - 2) list.push_back(d); } }
    vector<Measure> ms{excess()};
    ms.push_back(measure(0, (n - 3) / 3));
    { int k = 1; while (3 * k + 3 < n + 2 * (n / 2) || (3 * k + 3 - n) % 2) k++; ms.push_back(measure((3 * k + 3 - n) / 2, k)); }
    int M = ms.size(); size_t next = 0; mutex mu; long long pairs = 0, nt = 0, bad = 0; bool cut = false;
    vector<double> gbest(M, 1e9); vector<string> gtxt(M);
    #pragma omp parallel
    {
        mt19937_64 g(seed * 1000003 + omp_get_thread_num());
        vector<Move> mv; vector<float> cost; vector<double> own;
        while (true) {
            size_t id; vector<int> d;
            { lock_guard<mutex> lk(mu); if (secs() > limit) { if (list.empty() || next < list.size()) cut = true; break; } id = next++; if (!list.empty()) { if (id >= list.size()) break; d = list[id]; } }
            if (d.empty()) d = random_digits(g);
            Tree T = from_digits(d); Data D = prepare(T, chars, g);
            unordered_set<uint64_t> th; { vector<Dir> q; directed(T, q); for (auto& x : q) th.insert(x.h); }
            vector<double> best(M, 1e9); vector<string> btxt(M); long long np = 0;
            for (int st = 0; st < starts * M; st++) {
                const Measure& m = ms[st % M];
                Tree S = st / M % 3 == 0 ? from_digits(random_digits(g)) : T;
                if (st / M % 3) { int r = 2 + g() % max(2, n / 4); for (int i = 0; i < r; i++) { // random moves
                    vector<int> o = preorder(S, S.top); Move q; do { q.v = o[g() % o.size()]; } while (q.v == S.top);
                    vector<int> in = preorder(S, q.v); q.up = false; int p = S.par[q.v]; vector<int> cand;
                    for (int x : o) if (x != p && find(in.begin(), in.end(), x) == in.end()) cand.push_back(x);
                    if (cand.empty()) continue;
                    q.w = cand[g() % cand.size()]; S = regraft(S, q); } }
                double cur = 1e18;
                for (int step = 0; step < 200 && secs() < limit + 30; step++) {
                    neighbours(S, D, mv, cost, own); np += mv.size();
                    if (step == 0 && blocks(th, S) >= minb) cur = quot(m, own.data(), D);
                    vector<pair<double, int>> r(mv.size());
                    for (size_t i = 0; i < mv.size(); i++) r[i] = {quot(m, &cost[i * (L + 1)], D), (int)i};
                    sort(r.begin(), r.end());
                    bool moved = false;
                    for (auto& [val, i] : r) {
                        if (val >= cur - 1e-9) break;
                        Tree Q = regraft(S, mv[i]);
                        if (blocks(th, Q) < minb) continue;
                        S = Q; cur = val; moved = true; break;
                    }
                    if (!moved) break;
                }
                if (cur < 1e8 && cur < best[st % M]) { best[st % M] = cur; vector<int> z; int b = blocks(th, S, &z); btxt[st % M] = " blocks " + to_string(b) + " S " + text(S); }
            }
            lock_guard<mutex> lk(mu);
            pairs += np; nt++;
            printf("T %zu %s\n", id, text(T).c_str());
            for (int i = 0; i < M; i++) { printf("   %s %.5f%s%s\n", ms[i].name.c_str(), best[i], btxt[i].c_str(), best[i] <= 0 ? "  VIOLATION" : ""); bad += best[i] <= 0;
                if (best[i] < gbest[i]) { gbest[i] = best[i]; gtxt[i] = " T " + text(T) + btxt[i]; } }
        }
    }
    printf("SUMMARY n %d chars %lld minblocks %d trees %lld%s pairs %lld violations %lld time %.0f\n", n, chars, minb, nt, cut ? " (time limit)" : "", pairs, bad, secs());
    for (int i = 0; i < M; i++) printf("SUMMARY %s %.5f%s\n", ms[i].name.c_str(), gbest[i], gtxt[i].c_str());
}
