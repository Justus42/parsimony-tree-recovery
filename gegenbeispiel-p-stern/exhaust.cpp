// P* for ALL trees S on n leaves, for the shapes of T given in a job file (shapes.py), conditions from forms.py.
//
// Usage: exhaust n r forms.txt jobs.txt first last seconds
// Every one of the 2^(n-1) characters with x_0 = a is one bit. Characters are grouped by t = l(x,T), so that popcounts
// give c_j = sum over t(x) = j of l(x,S) for all j at once. The trees S are built leaf by leaf; the cost of inserting
// leaf i at an edge is the number of characters whose message at that edge differs from x_i.
#include <immintrin.h>
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef __m512i V;
const int MAXN = 16, MAXW = 80, MAXJ = 8;

int n, L, ncond, nmeas, words, r_last;
int cls_begin[MAXJ + 2];                       // words of class t = j
long long tsum[MAXJ + 1];                      // sum of t over class j
vector<vector<double>> cond, meas;
vector<V> leafbits;                            // leaf i: words [i*words, (i+1)*words)
__m512d condc[4][MAXJ + 1], mnum[2][MAXJ + 1], mden[2][MAXJ + 1];
int condv, measv;
double cond_off[32], num_off[16];

struct Tree {                                  // rooted at leaf 0; nodes: leaves 1..n-1, inner n+i for inserted leaf i
    int m;                                     // leaves 0..m-1 present
    int8_t par[2 * MAXN], kid[2 * MAXN][2];
    int top;
};
void base_tree(Tree& t) { t.m = 2; memset(t.par, 0, sizeof t.par); memset(t.kid, 0, sizeof t.kid); t.top = 1; t.par[1] = 0; }
inline int edge_node(int i, int e) { return e < i - 1 ? e + 1 : n + 2 + (e - (i - 1)); }
inline void insert(Tree& t, int e) {
    int i = t.m, c = edge_node(i, e), p = n + i, g = t.par[c];
    t.kid[p][0] = c; t.kid[p][1] = i; t.par[c] = p; t.par[i] = p; t.par[p] = g;
    if (g == 0) t.top = p; else t.kid[g][t.kid[g][0] == c ? 0 : 1] = p;
    t.m++;
}
int fitch(const Tree& t, int v, unsigned x, int& cost) {        // returns set as bits 1 = a, 2 = b
    if (v < n) return (x >> v & 1) ? 2 : 1;
    int l = fitch(t, t.kid[v][0], x, cost), r = fitch(t, t.kid[v][1], x, cost);
    if (l & r) return l & r;
    cost++; return 3;
}
int length(const Tree& t, unsigned x) {
    int c = 0, s = fitch(t, t.top, x, c);
    return c + !(s & ((x & 1) ? 2 : 1));
}

struct Msg { V a[MAXW], b[MAXW]; };
inline void join(const Msg& x, const Msg& y, Msg& z) {           // Fitch: a if nobody says b, conflict gives *
    for (int w = 0; w < words; w++) {
        z.a[w] = _mm512_ternarylogic_epi64(_mm512_or_si512(x.a[w], y.a[w]), x.b[w], y.b[w], 0x10);
        z.b[w] = _mm512_ternarylogic_epi64(_mm512_or_si512(x.b[w], y.b[w]), x.a[w], y.a[w], 0x10);
    }
}
struct Level { Msg down[2 * MAXN], up[2 * MAXN], edge; };
struct Worker { Level lev[MAXN + 1]; };
vector<Msg> leafmsg;

void pass_messages(const Tree& t, Level& L_) {
    // down messages in post order, up messages in pre order
    int order[2 * MAXN], cnt = 0, st[2 * MAXN], sp = 0;
    st[sp++] = t.top;
    while (sp) { int v = st[--sp]; order[cnt++] = v; if (v >= n) { st[sp++] = t.kid[v][0]; st[sp++] = t.kid[v][1]; } }
    for (int i = cnt - 1; i >= 0; i--) {
        int v = order[i];
        if (v >= n) join(L_.down[t.kid[v][0]], L_.down[t.kid[v][1]], L_.down[v]);
    }
    L_.up[t.top] = leafmsg[0];
    for (int i = 0; i < cnt; i++) {
        int v = order[i];
        if (v >= n) {
            join(L_.up[v], L_.down[t.kid[v][1]], L_.up[t.kid[v][0]]);
            join(L_.up[v], L_.down[t.kid[v][0]], L_.up[t.kid[v][1]]);
        }
    }
}
inline void insertion_cost(const Level& L_, int c, int leaf, const long long* base, long long* out) {
    const V *da = L_.down[c].a, *db = L_.down[c].b, *ua = L_.up[c].a, *ub = L_.up[c].b, *x = &leafbits[leaf * words];
    for (int j = 0; j <= L; j++) {
        V s = _mm512_setzero_si512();
        for (int w = cls_begin[j]; w < cls_begin[j + 1]; w++) {
            V a = _mm512_ternarylogic_epi64(_mm512_or_si512(da[w], ua[w]), db[w], ub[w], 0x10);
            V b = _mm512_ternarylogic_epi64(_mm512_or_si512(db[w], ub[w]), da[w], ua[w], 0x10);
            s = _mm512_add_epi64(s, _mm512_popcnt_epi64(_mm512_ternarylogic_epi64(x[w], a, b, 0xCA)));   // x ? a : b
        }
        out[j] = base[j] + _mm512_reduce_add_epi64(s);
    }
}

struct Record { double val[16]; vector<int> arg[16]; long long total = 0, flagged = 0, equal = 0; vector<vector<int>> flags;
    Record() { for (double& v : val) v = 1e300; } };

inline void test(const long long* c, Record& R, const int* digits, int e) {
    __m512d s[4], u[2], v[2];
    for (int i = 0; i < condv; i++) s[i] = _mm512_setzero_pd();
    for (int i = 0; i < measv; i++) u[i] = v[i] = _mm512_setzero_pd();
    bool zero = true;
    for (int j = 1; j <= L; j++) {
        long long dj = c[j] - tsum[j];
        if (dj) zero = false;
        __m512d d = _mm512_set1_pd((double)dj);
        for (int i = 0; i < condv; i++) s[i] = _mm512_fmadd_pd(d, condc[i][j], s[i]);
        for (int i = 0; i < measv; i++) { u[i] = _mm512_fmadd_pd(d, mnum[i][j], u[i]); v[i] = _mm512_fmadd_pd(d, mden[i][j], v[i]); }
    }
    R.total++;
    if (zero) { R.equal++; return; }
    __mmask8 bad = 0;
    __m512d eps = _mm512_set1_pd(1e-7);
    for (int i = 0; i < condv; i++) bad |= _mm512_cmp_pd_mask(s[i], eps, _CMP_LT_OQ);
    if (bad) {
        R.flagged++;
        if (R.flags.size() < 100000) { vector<int> a(digits, digits + n - 1); a[n - 2] = e; R.flags.push_back(a); }
    }
    for (int i = 0; i < measv; i++) {
        __m512d q = _mm512_div_pd(u[i], v[i]);
        __mmask8 m = _mm512_cmp_pd_mask(q, _mm512_loadu_pd(R.val + 8 * i), _CMP_LT_OQ);
        if (m) {
            double t[8]; _mm512_storeu_pd(t, q);
            for (int l = 0; l < 8; l++) if (m >> l & 1) {
                R.val[8 * i + l] = t[l]; R.arg[8 * i + l].assign(digits, digits + n - 1); R.arg[8 * i + l][n - 2] = e;
            }
        }
    }
}

void extend(Worker& W, const Tree& t, const long long* base, int* digits, Record& R) {    // digits[i] = digit of leaf i+1
    int i = t.m, E = 2 * i - 3;
    Level& L_ = W.lev[i];
    pass_messages(t, L_);
    long long c[MAXJ + 1];
    for (int e = 0; e < E; e++) {
        insertion_cost(L_, edge_node(i, e), i, base, c);
        if (i == n - 1) test(c, R, digits, e);
        else { Tree s = t; insert(s, e); digits[i - 1] = e; extend(W, s, c, digits, R); }
    }
}

// ---- orbits of the trees on leaves 0..m-1 under the symmetries of T ----
long long code_of(const vector<vector<int>>& adj, const vector<int>& leafnode, int m) {
    // adj: unrooted tree, leafnode[i]: vertex that carries leaf i
    int N = adj.size();
    static thread_local int par[64], kid[64][2], name[64], st[64][2];
    int sp = 0;
    int root = leafnode[0];
    st[sp][0] = adj[root][0]; st[sp++][1] = root;
    while (sp) {
        --sp; int v = st[sp][0], p = st[sp][1], k = 0;
        par[v] = p; kid[v][0] = kid[v][1] = -1;
        for (int w : adj[v]) if (w != p) { kid[v][k++] = w; st[sp][0] = w; st[sp++][1] = v; }
    }
    for (int i = 0; i < N; i++) name[i] = -1;
    for (int i = 1; i < m; i++) name[leafnode[i]] = i;
    int sib[MAXN];
    for (int i = m - 1; i >= 2; i--) {
        int p = par[leafnode[i]], c = kid[p][0] == leafnode[i] ? kid[p][1] : kid[p][0], g = par[p];
        name[p] = n + i; sib[i] = c; par[c] = g;
        if (g != root) kid[g][kid[g][0] == p ? 0 : 1] = c;
    }
    long long code = 0;
    for (int i = 2; i < m; i++) {
        int x = name[sib[i]], d = x < n ? x - 1 : (i - 1) + (x - n - 2);
        code = code * (2 * i - 3) + d;
    }
    return code;
}
void decode(long long code, int m, int* digits) {
    for (int i = m - 1; i >= 2; i--) { digits[i - 1] = code % (2 * i - 3); code /= 2 * i - 3; }
}
Tree build(const int* digits, int m) { Tree t; base_tree(t); for (int i = 2; i < m; i++) insert(t, digits[i - 1]); return t; }
int find(vector<int>& p, int x) { while (p[x] != x) x = p[x] = p[p[x]]; return x; }

int main(int argc, char** argv) {
    n = atoi(argv[1]); r_last = atoi(argv[2]);
    { ifstream f(argv[3]); int nn; f >> nn >> L >> ncond >> nmeas;
      if (nn != n || L > MAXJ || ncond > 32 || nmeas > 16) { puts("bad forms file"); return 1; }
      cond.assign(ncond, vector<double>(L + 1)); meas.assign(2 * nmeas, vector<double>(L + 1));
      for (auto& r : cond) for (double& x : r) { string s; f >> s; x = strtod(s.c_str(), 0); }
      for (auto& r : meas) for (double& x : r) { string s; f >> s; x = strtod(s.c_str(), 0); } }
    condv = (ncond + 7) / 8; measv = (nmeas + 7) / 8;
    for (int j = 0; j <= L; j++) {
        for (int i = 0; i < condv; i++) { double b[8]; for (int l = 0; l < 8; l++) b[l] = cond[min(ncond - 1, 8 * i + l)][j]; condc[i][j] = _mm512_loadu_pd(b); }
        for (int i = 0; i < measv; i++) { double b[8], d[8]; for (int l = 0; l < 8; l++) { int q = min(nmeas - 1, 8 * i + l); b[l] = meas[2 * q][j]; d[l] = meas[2 * q + 1][j]; }
            mnum[i][j] = _mm512_loadu_pd(b); mden[i][j] = _mm512_loadu_pd(d); }
    }
    vector<pair<vector<int>, vector<vector<int>>>> jobs;
    { ifstream f(argv[4]); string line;
      while (getline(f, line)) {
          size_t bar = line.find('|'); istringstream a(line.substr(0, bar)); vector<int> d(1, 0), g; int x; while (a >> x) d.push_back(x);
          vector<vector<int>> gens; istringstream b(line.substr(bar + 1)); string tok;
          while (b >> tok) { if (tok == ";") { gens.push_back(g); g.clear(); } else g.push_back(stoi(tok)); }
          if (!g.empty()) gens.push_back(g);
          jobs.push_back({d, gens});
      } }
    int first = atoi(argv[5]), last = min<int>(atoi(argv[6]), jobs.size());
    double limit = atof(argv[7]);
    auto t0 = chrono::steady_clock::now();
    auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    int m = n - r_last;
    long long ntrees = 1; for (int i = 2; i < m; i++) ntrees *= 2 * i - 3;
    long long perpart = 1; for (int i = m; i < n; i++) perpart *= 2 * i - 3;
    unsigned nch = 1u << (n - 1);

    for (int job = first; job < last; job++) {
        if (secs() > limit) { printf("stopped before job %d\n", job); return 0; }
        const vector<int>& dT = jobs[job].first;
        Tree T = build(dT.data(), n);
        // characters sorted by t, padded with the constant character
        vector<vector<unsigned>> cls(L + 1);
        for (unsigned y = 0; y < nch; y++) { unsigned x = y << 1; cls[length(T, x)].push_back(x); }
        vector<unsigned> chars; words = 0;
        for (int j = 0; j <= L; j++) {
            cls_begin[j] = words; tsum[j] = (long long)j * cls[j].size();
            while (cls[j].size() % 512) cls[j].push_back(0);
            chars.insert(chars.end(), cls[j].begin(), cls[j].end()); words += cls[j].size() / 512;
        }
        cls_begin[L + 1] = words;
        if (words > MAXW) { puts("too many words"); return 1; }
        leafbits.assign(n * words, _mm512_setzero_si512()); leafmsg.assign(n, Msg());
        uint64_t* q = (uint64_t*)leafbits.data();
        for (int i = 0; i < n; i++) for (size_t c = 0; c < chars.size(); c++) if (chars[c] >> i & 1) q[(size_t)i * words * 8 + c / 64] |= 1ull << (c % 64);
        for (int i = 0; i < n; i++) for (int w = 0; w < words; w++) { leafmsg[i].b[w] = leafbits[i * words + w]; leafmsg[i].a[w] = _mm512_ternarylogic_epi64(leafbits[i * words + w], leafbits[0], leafbits[0], 0x0F); }
        // orbits
        vector<int> uf(ntrees); iota(uf.begin(), uf.end(), 0);
        for (auto& g : jobs[job].second) {
            vector<int> img(ntrees);
            #pragma omp parallel for schedule(static)
            for (long long c = 0; c < ntrees; c++) {
                int dg[MAXN] = {0}; decode(c, m, dg); Tree s = build(dg, m);
                vector<vector<int>> adj(2 * n); auto add = [&](int a, int b) { adj[a].push_back(b); adj[b].push_back(a); };
                add(0, s.top); for (int i = 2; i < m; i++) { add(n + i, s.kid[n + i][0]); add(n + i, s.kid[n + i][1]); }
                vector<int> ln(m); for (int i = 0; i < m; i++) ln[g[i]] = i;
                img[c] = code_of(adj, ln, m);
            }
            for (long long c = 0; c < ntrees; c++) { int a = find(uf, c), b = find(uf, img[c]); if (a != b) uf[max(a, b)] = min(a, b); }
        }
        vector<int> reps, size(ntrees, 0);
        for (long long c = 0; c < ntrees; c++) { size[find(uf, c)]++; if (uf[c] == c) reps.push_back(c); }
        Record best;
        long long covered = 0;
        #pragma omp parallel
        {
            Worker* W = (Worker*)aligned_alloc(64, sizeof(Worker));
            for (int l = 0; l <= n; l++) for (int i = 0; i < n; i++) W->lev[l].down[i] = leafmsg[i];
            Record R; long long cov = 0;
            #pragma omp for schedule(dynamic, 64)
            for (size_t q = 0; q < reps.size(); q++) {
                int dg[MAXN] = {0}; decode(reps[q], m, dg);
                Tree s; base_tree(s);
                long long c[MAXJ + 1] = {0}, c2[MAXJ + 1];
                // tree on leaves 0, 1: cost 1 iff x_1 = b
                for (int j = 0; j <= L; j++) { long long z = 0; for (int w = cls_begin[j]; w < cls_begin[j + 1]; w++) z += _mm512_reduce_add_epi64(_mm512_popcnt_epi64(leafbits[words + w])); c[j] = z; }
                for (int i = 2; i < m; i++) {
                    pass_messages(s, W->lev[i]);
                    insertion_cost(W->lev[i], edge_node(i, dg[i - 1]), i, c, c2); memcpy(c, c2, sizeof c);
                    insert(s, dg[i - 1]);
                }
                cov += (long long)size[reps[q]] * perpart;
                extend(*W, s, c, dg, R);
            }
            #pragma omp critical
            {
                covered += cov; best.total += R.total; best.flagged += R.flagged; best.equal += R.equal;
                for (auto& f : R.flags) best.flags.push_back(f);
                for (int l = 0; l < 16; l++) if (R.val[l] < best.val[l]) { best.val[l] = R.val[l]; best.arg[l] = R.arg[l]; }
            }
            free(W);
        }
        printf("job %d T", job); for (int i = 1; i < n - 1; i++) printf(" %d", dT[i]);
        printf(" | reps %zu evaluated %lld covered %lld equal %lld flagged %lld | min", reps.size(), best.total, covered, best.equal, best.flagged);
        for (int l = 0; l < nmeas; l++) if (best.val[l] < 1e299) printf(" %.6f", best.val[l]); else printf(" -");
        printf(" | argmin(a=0)"); for (size_t i = 1; i < best.arg[0].size(); i++) printf(" %d", best.arg[0][i]);
        printf(" | argmin(e)"); for (size_t i = 1; i < best.arg[nmeas - 1].size(); i++) printf(" %d", best.arg[nmeas - 1][i]);
        printf(" | %.0fs\n", secs());
        for (auto& f : best.flags) { printf("FLAG T"); for (int i = 1; i < n - 1; i++) printf(" %d", dT[i]); printf(" S"); for (int i = 1; i < n - 1; i++) printf(" %d", f[i]); puts(""); }
        fflush(stdout);
    }
}
