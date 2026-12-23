// Direct test of the theorem on real trees, independent of the certificate and of the formula for Delta.
// All tree shapes R with N = n-2 leaves, all edges p for the cherry {i,j} of T, all ways to insert i and then j into R
// such that S does not have the cherry {i,j}.  Delta(T,S) = Sum_x z^l(x,T) (l(x,S)-l(x,T)) is counted by Fitch over all colourings.
// Test: [z^k](1+2z)^a Delta > 0 for all 1 <= k <= KMAX, a >= 0 with 3k+3 <= n+2a <= 3k+3+EXTRA.
// usage: check_trees n
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef __int128 big;
typedef vector<vector<int>> Tree;                    // adjacency lists, leaves are 0..n-1 (degree 1), inner nodes come later

static int LEAVES;
static bool leaf(int v) { return v < LEAVES; }

static vector<pair<int,int>> edges(const Tree& t) {
    vector<pair<int,int>> e;
    for (int u = 0; u < (int)t.size(); u++) for (int v : t[u]) if (u < v) e.push_back({u, v});
    return e;
}
static int insert_leaf(Tree& t, pair<int,int> e, int l) {      // returns the new inner node
    int m = t.size(); t.push_back({e.first, e.second, l});
    for (int& x : t[e.first]) if (x == e.second) { x = m; break; }
    for (int& x : t[e.second]) if (x == e.first) { x = m; break; }
    t[l] = {m};
    return m;
}
static string shape(const Tree& t, int v, int p) {
    if (leaf(v)) return "x";
    vector<string> s;
    for (int w : t[v]) if (w != p) s.push_back(shape(t, w, v));
    sort(s.begin(), s.end());
    string r = "("; for (auto& a : s) r += a; return r + ")";
}
static string canon(const Tree& t, int leaves) {
    string best;
    for (int l = 0; l < leaves; l++) { string s = shape(t, t[l][0], l); if (best.empty() || s < best) best = s; }
    return best;
}
static size_t M;                                     // number of colourings with leaf 0 coloured 0
struct Node { vector<uint8_t> set; };
static void fitch(const Tree& t, int v, int p, vector<uint8_t>& st, vector<uint8_t>& len) {
    st.resize(M);
    if (leaf(v)) { for (size_t x = 0; x < M; x++) st[x] = 1 + ((x >> (v - 1)) & 1); if (v == 0) fill(st.begin(), st.end(), 1); return; }
    bool first = true; vector<uint8_t> c;
    for (int w : t[v]) if (w != p) {
        if (first) { fitch(t, w, v, st, len); first = false; continue; }
        fitch(t, w, v, c, len);
        for (size_t x = 0; x < M; x++) { uint8_t i = st[x] & c[x], z = i == 0; len[x] += z; st[x] = z ? 3 : i; }
    }
}
static vector<uint8_t> lengths(const Tree& t) {
    vector<uint8_t> len(M, 0), st; fitch(t, t[0][0], 0, st, len);
    for (size_t x = 0; x < M; x++) len[x] += !(st[x] & 1);
    return len;
}
int main(int argc, char** argv) {
    int n = atoi(argv[1]), N = n - 2; const int KMAX = 14, EXTRA = 6;
    LEAVES = n; M = size_t(1) << (n - 1);
    map<string, Tree> cur;
    { Tree t(n); t[0] = {1}; t[1] = {0}; cur["x"] = t; }
    for (int l = 2; l < N; l++) {
        map<string, Tree> nx;
        for (auto& kv : cur) for (auto e : edges(kv.second)) { Tree t = kv.second; insert_leaf(t, e, l); nx.emplace(canon(t, l + 1), t); }
        cur = nx;
    }
    long pairs = 0, tests = 0, bad = 0; double least = 1e300; int lk = 0, la = 0;
    for (auto& kv : cur) {
        const Tree& R = kv.second; auto E = edges(R);
        vector<vector<uint8_t>> LT;
        for (auto e : E) { Tree t = R; int m = insert_leaf(t, e, n - 2); insert_leaf(t, {n - 2, m}, n - 1); LT.push_back(lengths(t)); }
        for (auto q1 : E) {
            Tree s1 = R; insert_leaf(s1, q1, n - 2);
            for (auto q2 : edges(s1)) {
                if (q2.first == n - 2 || q2.second == n - 2) continue;            // would create the cherry {i,j}
                Tree s = s1; insert_leaf(s, q2, n - 1); auto LS = lengths(s);
                for (auto& L : LT) {
                    vector<long> D(n + 1, 0);
                    for (size_t x = 0; x < M; x++) D[L[x]] += int(LS[x]) - int(L[x]);
                    pairs++;
                    for (int k = 1; k <= KMAX; k++) for (int a = max(0, (3 * k + 4 - n) / 2); n + 2 * a <= 3 * k + 3 + EXTRA; a++) {
                        if (n + 2 * a < 3 * k + 3) continue;
                        big s = 0, c = 1;                                         // c = binom(a,m) 2^m
                        for (int m = 0; m <= min(a, k); m++) { if (k - m <= n) s += c * D[k - m]; c = c * 2 * (a - m) / (m + 1); }
                        tests++;
                        if (s <= 0) { if (!bad++) printf("VIOLATION k=%d a=%d shape %s\n", k, a, kv.first.c_str()); }
                        if ((double)s < least) { least = (double)s; lk = k; la = a; }
                    }
                }
            }
        }
    }
    printf("n=%d: %zu shapes of R, %ld pairs (T,S), %ld inequalities, %ld violations; least value %.0f (half count) at k=%d a=%d\n",
           n, cur.size(), pairs, tests, bad, least, lk, la);
}
