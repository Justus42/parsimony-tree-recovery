// Reviewer's exhaustive check of Lemma 1 and Satz 1a (gemeinsame-kirsche/BERICHT.md, section 2).
// For every shape of T and EVERY S on n leaves: usage ./lemma n
// Trees are sets of splits (bit masks, side without leaf 0). g++ -O3 -std=c++17 -o /tmp/lemma lemma.cpp
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned M;
int n;
M full;
// rooted at leaf 0; node arrays
struct Tree { int l[24], r[24], root, cnt; };           // leaves 1..n-1 are nodes 1..n-1, inner nodes n..
static void splits(const Tree& t, int v, vector<M>& out, M& m) {
    if (v < n) { m = 1u << v; return; }
    M a, b; splits(t, t.l[v], out, a); splits(t, t.r[v], out, b);
    m = a | b; if (v != t.root) out.push_back(m);
}
static vector<M> split_set(const Tree& t) { vector<M> o; M m; splits(t, t.root, o, m); sort(o.begin(), o.end()); return o; }
static void all(const function<void(const Tree&)>& f) {
    Tree t; t.cnt = n; t.root = 1;
    function<void(int)> rec = [&](int leaf) {
        if (leaf == n) { f(t); return; }
        int v = t.cnt++;
        auto put = [&](int& slot) { int old = slot; t.l[v] = old; t.r[v] = leaf; slot = v; rec(leaf + 1); slot = old; };
        int hi = v;
        put(t.root);
        for (int x = n; x < hi; x++) { put(t.l[x]); put(t.r[x]); }
        t.cnt--;
    };
    rec(2);
}
static string shape(const vector<M>& s) {               // canonical form over all leaf roots
    set<M> q(s.begin(), s.end());
    auto has = [&](M m) { return __builtin_popcount(m) == 1 || __builtin_popcount(m) == n - 1 || q.count(m & 1 ? full ^ m : m); };
    function<string(M)> name = [&](M m) -> string {
        if (__builtin_popcount(m) == 1) return "x";
        for (M a = (m - 1) & m; a; a = (a - 1) & m) if (has(a) && has(m ^ a)) { string p = name(a), r = name(m ^ a); return p < r ? "(" + p + r + ")" : "(" + r + p + ")"; }
        abort();
    };
    string best;
    for (int i = 0; i < n; i++) { string c = name(full ^ (1u << i)); if (best.empty() || c < best) best = c; }
    return best;
}
static M norm(M m, M keep) { m &= keep; return (m & (keep & -keep)) ? keep ^ m : m; }
int main(int argc, char** argv) {
    n = atoi(argv[1]); full = (1u << n) - 1;
    map<string, vector<M>> shapes; long trees = 0;
    if (n <= 8) all([&](const Tree& t) { auto s = split_set(t); shapes.emplace(shape(s), s); });
    else {                                              // every 7th tree already meets all shapes; the known numbers are 6 (n = 9) and 11 (n = 10)
        long c = 0; all([&](const Tree& t) { if (c++ % 7 == 0) { auto s = split_set(t); shapes.emplace(shape(s), s); } });
    }
    vector<vector<M>> S; all([&](const Tree& t) { S.push_back(split_set(t)); trees++; });
    set<vector<M>> uniq; if (n <= 9) { uniq.insert(S.begin(), S.end()); if ((long)uniq.size() != trees) abort(); }
    printf("n = %d: %zu shapes of T, %ld trees S\n", n, shapes.size(), trees);
    long pairs = 0, lem = 0, nine = 0, sat = 0, only2222 = 0;
    for (auto& [nm, T] : shapes) {
        vector<M> ch;
        for (M s : T) { if (__builtin_popcount(s) == 2) ch.push_back(s); if (__builtin_popcount(s) == n - 2) ch.push_back(full ^ s); }
        vector<set<M>> R; vector<M> keep;
        for (M c : ch) { M k = full ^ c; keep.push_back(k); set<M> q; for (M s : T) { M x = norm(s, k); int p = __builtin_popcount(x); if (p > 1 && p < n - 3) q.insert(x); } R.push_back(q); if ((int)q.size() != n - 5) abort(); }
        for (auto& s : S) {
            if (s == T) continue;
            pairs++;
            auto inS = [&](M m) { return binary_search(s.begin(), s.end(), m & 1 ? full ^ m : m); };
            // block count: n - sum over maximal blocks (size-1), blocks found bottom-up in both orientations of the splits of T
            set<M> blocks; for (int i = 0; i < n; i++) blocks.insert(1u << i);
            vector<M> cand; for (M x : T) { cand.push_back(x); cand.push_back(full ^ x); }
            sort(cand.begin(), cand.end(), [](M a, M b) { return __builtin_popcount(a) < __builtin_popcount(b); });
            for (M x : cand) if (inS(x)) { bool ok = false; for (M b : blocks) if ((b & x) == b && blocks.count(x ^ b)) { ok = true; break; } if (ok) blocks.insert(x); }
            int m = 0; for (M b : blocks) { bool mx = true; for (M c : blocks) if (c != b && (b & c) == b) mx = false; m += mx; }
            bool diff = false, fit = false, hit = false;
            for (size_t i = 0; i < ch.size(); i++) {
                bool same = true; int two = 0; set<M> tw;
                for (M x : s) { M y = norm(x, keep[i]); int p = __builtin_popcount(y); if (p < 2 || p > n - 4) continue; if (!R[i].count(y)) { same = false; continue; } if (p == 2) tw.insert(y); if (n - 2 - p == 2) tw.insert(keep[i] ^ y); }
                two = tw.size();
                if (!same) { diff = true; if (n - 2 == 8 && two == 4) hit = true; else fit = true; }
            }
            lem += !diff;
            if (m >= 9) { nine++; sat += !fit; only2222 += hit; }
        }
    }
    printf("  pairs T != S: %ld, all cherries give equal trees (violates Lemma 1): %ld\n", pairs, lem);
    printf("  pairs with >= 9 blocks: %ld, some T-ij,S-ij = (2,2,2,2): %ld, no suitable cherry (violates Satz 1a): %ld\n", nine, only2222, sat);
}
