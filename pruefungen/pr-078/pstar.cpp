// Decide P* (all a >= 0, k >= 1) and the excess bound for every blueprint pair and every
// choice of block sizes.  Integers only.
//   pstar TABLE PLANS maxsize nmax r [v | dump STEP]
// v lists every case that is not proved; dump prints every STEP-th case per pair for check.py.
// sizes run over {1..maxsize}^m with sum <= nmax.
// Delta comes from Sankoff costs of all 3^m messages on T and on S.
#include <algorithm>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef __int128 big;
typedef long long ll;
const int P = 24;                                   // coefficients kept
struct Poly { ll c[P]; };
struct Row { bool strict; big x[P]; };
vector<Row> table_[64][2][9];
int tiers[64][2];
int m, maxsize, nmax, R, dump_ = 0;
Poly alpha_[16], beta_[16];                         // w_d = alpha_d w_1 + beta_d w_2

static big parse(const string& s) {
    big v = 0; size_t i = s[0] == '-';
    for (; i < s.size(); i++) v = v * 10 + (s[i] - '0');
    return s[0] == '-' ? -v : v;
}
static void addmul(Poly& r, const Poly& a, const Poly& small) {   // r += a * small
    for (int j = 0; j < P; j++) if (small.c[j])
        for (int i = 0; i + j < P; i++) r.c[i + j] += a.c[i] * small.c[j];
}

// parsimony length of all 3^m messages; digit 0 = a, 1 = b, 2 = star
static void lengths(const vector<int>& splits, vector<unsigned char>& out) {
    int N = 1; for (int i = 0; i < m; i++) N *= 3;
    vector<int> nodes(splits);
    for (int i = 1; i < m; i++) nodes.push_back(1 << i);
    nodes.push_back((1 << m) - 2);
    sort(nodes.begin(), nodes.end(), [](int a, int b) {
        int x = __builtin_popcount(a), y = __builtin_popcount(b);
        return x != y ? x < y : a < b; });
    vector<vector<unsigned char>> c0(nodes.size()), c1(nodes.size());
    auto leaf = [&](int i, vector<unsigned char>& a, vector<unsigned char>& b) {
        int step = 1; for (int j = 0; j < i; j++) step *= 3;
        a.resize(N); b.resize(N);
        for (int x = 0; x < N; x++) { int d = x / step % 3; a[x] = d == 1 ? 50 : 0; b[x] = d == 0 ? 50 : 0; }
    };
    vector<char> used(nodes.size(), 0);
    for (size_t v = 0; v < nodes.size(); v++) {
        if (__builtin_popcount(nodes[v]) == 1) { leaf(__builtin_ctz(nodes[v]), c0[v], c1[v]); continue; }
        c0[v].assign(N, 0); c1[v].assign(N, 0);
        int rest = nodes[v], kids = 0;
        for (int w = (int)v - 1; w >= 0 && rest; w--)
            if (!used[w] && (nodes[w] & ~nodes[v]) == 0) {
                used[w] = 1; rest &= ~nodes[w]; kids++;
                for (int x = 0; x < N; x++) {
                    unsigned char p = c0[w][x], q = c1[w][x];
                    c0[v][x] += min<unsigned char>(p, q + 1);
                    c1[v][x] += min<unsigned char>(q, p + 1);
                }
            }
        if (kids != 2 || rest) { puts("not a binary tree"); exit(1); }
    }
    vector<unsigned char> a, b;
    leaf(0, a, b);
    out.resize(N);
    auto &p = c0.back(), &q = c1.back();
    for (int x = 0; x < N; x++)
        out[x] = min<unsigned char>(a[x] + min<unsigned char>(p[x], q[x] + 1),
                                    b[x] + min<unsigned char>(q[x], p[x] + 1));
}

struct Stat {
    ll cases = 0, fail = 0, excess_cases = 0, excess_low = 0, excess_eq = 0;
    int top_tier = 0; ll maxsum = 0; big best_num = 0, best_den = 0;  // smallest excess, n >= 9
    string notes;
};

static bool test(const Poly& d, int n, int& top) {
    for (int k = 1; 3 * k + R <= n; k++) if (d.c[k] <= 0) return false;      // a = 0
    int L = n / 2;
    for (int s = 0; s < 2; s++) {
        bool ok = false;
        for (int t = 0; t < tiers[n][s] && !ok; t++) {
            ok = true;
            for (auto& r : table_[n][s][t]) {
                big v = 0;
                for (int i = 1; i <= L; i++) v += r.x[i] * d.c[i];
                if (v < 0 || (r.strict && v == 0)) { ok = false; break; }
            }
            if (ok && t > top) top = t;
        }
        if (!ok) return false;
    }
    return true;
}

static void leafcase(const Poly& d, const vector<int>& size, int n, int pair, Stat& st, bool verbose) {
    ll sum = 0, d0 = 0, d1 = 0, d2 = 0;
    for (int i = 0; i < P; i++) {
        sum += llabs(d.c[i]); d0 += d.c[i]; d1 += i * d.c[i]; d2 += (ll)i * (i - 1) * d.c[i];
        if (i > n / 2 && d.c[i]) { puts("degree too large"); exit(1); }
    }
    if (d.c[0] || d0 || d1 >= 0) { puts("Delta(0), Delta(1) or H(1) wrong"); exit(1); }
    if (sum > (1LL << 34)) { puts("coefficients too large"); exit(1); }
    st.maxsum = max(st.maxsum, sum);
    st.cases++;
    auto name = [&] { string s = "pair " + to_string(pair) + " sizes"; for (int x : size) s += " " + to_string(x); return s; };
    bool ok = test(d, n, st.top_tier);
    if (dump_ && (st.cases * 7919LL + pair) % dump_ == 0) {
        string o = "D " + to_string(pair) + " " + to_string(ok);
        for (int x : size) o += " " + to_string(x);
        o += " :";
        for (int i = 0; i <= n / 2; i++) o += " " + to_string(d.c[i]);
        st.notes += o + "\n";
    }
    if (!ok) {
        st.fail++;
        if (verbose) {
            st.notes += "NOT PROVED " + name() + " Delta";
            for (int i = 0; i <= n / 2; i++) st.notes += " " + to_string(d.c[i]);
            st.notes += "\n";
        }
    }
    if (n >= 9) {      // H(1) = -Delta'(1), H'(1) = -Delta''(1)/2; e = H'/H - (n-5)/3
        st.excess_cases++;
        big num = (big)3 * d2 - (big)2 * (n - 5) * d1, den = (big)6 * d1;     // e = num/den, den < 0
        num = -num; den = -den;
        big cmp = num * 15 - den * 2;
        if (cmp < 0) st.excess_low++;
        if (cmp == 0) { st.excess_eq++; if (verbose) st.notes += "EXCESS 2/15 " + name() + "\n"; }
        if (!st.best_den || num * st.best_den < st.best_num * den) { st.best_num = num; st.best_den = den; }
    }
}

// tensor: 2^rest polynomials, bit i = coordinate i has size 2 instead of 1
static void rec(const vector<Poly>& ten, int rest, vector<int>& size, int n, int pair, Stat& st, bool verbose) {
    if (!rest) { leafcase(ten[0], size, n, pair, st, verbose); return; }
    int half = 1 << (rest - 1);
    vector<Poly> sub(half);
    for (int d = 1; d <= maxsize && n + d + rest - 1 <= nmax; d++) {
        memset(sub.data(), 0, half * sizeof(Poly));
        for (int i = 0; i < half; i++) { addmul(sub[i], ten[i], alpha_[d]); addmul(sub[i], ten[i + half], beta_[d]); }
        size[rest - 1] = d;
        rec(sub, rest - 1, size, n + d, pair, st, verbose);
    }
}

int main(int argc, char** argv) {
    maxsize = atoi(argv[3]); nmax = atoi(argv[4]); R = atoi(argv[5]);
    bool verbose = argc > 6 && argv[6][0] == 'v';
    if (argc > 7) dump_ = atoi(argv[7]);
    { ifstream f(argv[1]); string line;
      while (getline(f, line)) { istringstream s(line); int n, sg, t, strict; s >> n >> sg >> t >> strict;
          Row r{}; r.strict = strict; string w; int i = 0; while (s >> w) r.x[i++] = parse(w);
          table_[n][sg][t].push_back(r); tiers[n][sg] = max(tiers[n][sg], t + 1); } }
    vector<vector<int>> Ts, Ss;
    { ifstream f(argv[2]); string line;
      while (getline(f, line)) { vector<int> a, b; bool second = false; istringstream s(line); string w;
          while (s >> w) if (w == ";") second = true; else (second ? b : a).push_back(stoi(w));
          Ts.push_back(a); Ss.push_back(b); } }
    m = Ts[0].size() + 3;
    alpha_[1].c[0] = 1; beta_[2].c[0] = 1;
    for (int d = 3; d < 16; d++) for (int i = 0; i < P; i++) {
        alpha_[d].c[i] = alpha_[d - 1].c[i] + (i ? 2 * alpha_[d - 2].c[i - 1] : 0);
        beta_[d].c[i] = beta_[d - 1].c[i] + (i ? 2 * beta_[d - 2].c[i - 1] : 0); }
    int N = 1; for (int i = 0; i < m; i++) N *= 3;
    vector<int> star(N, 0);
    for (int x = 0; x < N; x++) for (int i = 0, y = x; i < m; i++, y /= 3) if (y % 3 == 2) star[x] |= 1 << i;
    Stat all;
#pragma omp parallel
    {
        Stat st; vector<unsigned char> t, s;
#pragma omp for schedule(dynamic, 16)
        for (int p = 0; p < (int)Ts.size(); p++) {
            lengths(Ts[p], t); lengths(Ss[p], s);
            vector<Poly> D(1 << m); memset(D.data(), 0, sizeof(Poly) << m);
            for (int x = 0; x < N; x++) if (s[x] != t[x]) {
                // a star sent by a cherry carries weight 2z
                int c = __builtin_popcount(star[x]);
                D[star[x]].c[t[x] + c] += (ll)(s[x] - t[x]) << c;
            }
            for (int i = 0; i < m; i++) for (int v = 0; v < 1 << m; v++) if (v >> i & 1)
                for (int j = 0; j < P; j++) D[v].c[j] += D[v ^ 1 << i].c[j];
            vector<int> size(m);
            rec(D, m, size, 0, p, st, verbose);
        }
#pragma omp critical
        {
            all.cases += st.cases; all.fail += st.fail; all.excess_cases += st.excess_cases;
            all.excess_low += st.excess_low; all.excess_eq += st.excess_eq;
            all.top_tier = max(all.top_tier, st.top_tier); all.maxsum = max(all.maxsum, st.maxsum);
            if (st.best_den && (!all.best_den || st.best_num * all.best_den < all.best_num * st.best_den)) { all.best_num = st.best_num; all.best_den = st.best_den; }
            all.notes += st.notes;
        }
    }
    printf("m=%d r=%d sizes<=%d n<=%d: pairs %zu cases %lld not proved %lld | n>=9: %lld, excess<2/15: %lld, =2/15: %lld, min excess %.6f | highest tier %d, max sum|c| %lld\n",
           m, R, maxsize, nmax, Ts.size(), all.cases, all.fail, all.excess_cases, all.excess_low, all.excess_eq,
           all.best_den ? (double)all.best_num / (double)all.best_den : 0.0, all.top_tier, all.maxsum);
    fputs(all.notes.c_str(), stdout);
}
