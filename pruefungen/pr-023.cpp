// Reviewer's check for pull request 23.  Shares no code with nachbarweg/.
// Scores are minima over all states of all inner nodes (min-plus recursion), not Fitch sets.
// Build: g++ -O3 -march=native -std=c++17 -o /tmp/pr023 pr-023.cpp
//   pr023 blocks n        every pair with 4 or 5 blocks on n leaves up to renaming the leaves: all sizes, all block shapes
//   pr023 blocks n seed   same, but one random shape per block and size pattern
//   pr023 all n           T over all shapes, S over all labelled trees on n leaves; blocks are found from the splits
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <memory>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef vector<uint8_t> Bytes;
typedef vector<ll> Poly;

struct Node; typedef shared_ptr<const Node> P;
struct Node { int leaf; P l, r; };
P lf(int i) { return make_shared<Node>(Node{i, nullptr, nullptr}); }
P nd(P a, P b) { return make_shared<Node>(Node{-1, a, b}); }

int N; size_t C;                               // characters with leaf N-1 in state 0; totals are doubled
struct Cost { Bytes c0, c1; };                 // cheapest colouring of the subtree with its root in state 0 / 1
typedef shared_ptr<const Cost> PC;
PC leafCost(int i) {
  auto c = make_shared<Cost>(); c->c0.resize(C); c->c1.resize(C);
  for (size_t x = 0; x < C; x++) { bool b = x >> i & 1; c->c0[x] = b ? 100 : 0; c->c1[x] = b ? 0 : 100; }
  return c;
}
PC combine(const Cost& a, const Cost& b) {
  auto c = make_shared<Cost>(); c->c0.resize(C); c->c1.resize(C);
  const uint8_t *a0 = a.c0.data(), *a1 = a.c1.data(), *b0 = b.c0.data(), *b1 = b.c1.data();
  uint8_t *o0 = c->c0.data(), *o1 = c->c1.data();
  for (size_t x = 0; x < C; x++) {
    uint8_t p = min<uint8_t>(a0[x], a1[x] + 1), q = min<uint8_t>(b0[x], b1[x] + 1);
    uint8_t r = min<uint8_t>(a1[x], a0[x] + 1), s = min<uint8_t>(b1[x], b0[x] + 1);
    o0[x] = p + q; o1[x] = r + s;
  }
  return c;
}
void edgeJoin(const Cost& a, const Cost& b, Bytes& o) {   // the two subtrees are joined by one edge
  o.resize(C);
  for (size_t x = 0; x < C; x++) {
    uint8_t p = min<uint8_t>(b.c0[x], b.c1[x] + 1), q = min<uint8_t>(b.c1[x], b.c0[x] + 1);
    o[x] = min<uint8_t>(a.c0[x] + p, a.c1[x] + q);
  }
}
PC cost(const P& t, const vector<PC>& sub) { return t->leaf >= 0 ? sub[t->leaf] : combine(*cost(t->l, sub), *cost(t->r, sub)); }
void score(const P& t, const vector<PC>& sub, Bytes& o) { edgeJoin(*cost(t->l, sub), *cost(t->r, sub), o); }
vector<ll> delta(const Bytes& t, const Bytes& s) {
  vector<ll> d(N + 1, 0);
  for (size_t x = 0; x < C; x++) d[t[x]] += (int)s[x] - (int)t[x];
  for (auto& v : d) v *= 2;
  return d;
}

// all unrooted trees on 0..m-1, as pairs joined by an edge
void insertions(const P& t, const P& x, vector<P>& out) {
  out.push_back(nd(t, x));
  if (t->leaf < 0) {
    vector<P> a; insertions(t->l, x, a); for (auto& u : a) out.push_back(nd(u, t->r));
    a.clear(); insertions(t->r, x, a); for (auto& u : a) out.push_back(nd(t->l, u));
  }
}
vector<P> unrooted(int m) {                    // root at leaf 0: rooted trees on 1..m-1
  vector<P> cur{lf(1)};
  for (int i = 2; i < m; i++) { vector<P> nx; for (auto& t : cur) insertions(t, lf(i), nx); cur.swap(nx); }
  for (auto& t : cur) t = nd(lf(0), t);
  return cur;
}
int mask(const P& t, int m, set<int>* s) {     // splits, written as the side without leaf 0
  int r = t->leaf >= 0 ? 1 << t->leaf : mask(t->l, m, s) | mask(t->r, m, s);
  int f = (1 << m) - 1, c = r & 1 ? f & ~r : r, k = __builtin_popcount(c);
  if (k > 1 && k < m - 1) s->insert(c);
  return r;
}
set<int> splits(const P& t, int m) { set<int> s; mask(t, m, &s); return s; }

map<int, vector<P>> shapeMemo;
const vector<P>& rootedShapes(int d) {
  auto& v = shapeMemo[d];
  if (v.empty()) {
    if (d == 1) v.push_back(lf(0));
    for (int a = 1; 2 * a <= d; a++) {
      vector<P> A = rootedShapes(a), B = rootedShapes(d - a);
      for (size_t i = 0; i < A.size(); i++) for (size_t j = 2 * a == d ? i : 0; j < B.size(); j++) shapeMemo[d].push_back(nd(A[i], B[j]));
    }
  }
  return shapeMemo[d];
}
PC shapeCost(const P& t, int& next, const vector<PC>& leafs) {
  if (t->leaf >= 0) return leafs[next++];
  PC a = shapeCost(t->l, next, leafs), b = shapeCost(t->r, next, leafs);
  return combine(*a, *b);
}

// formulas (4) and (5) of BEWEIS.md
Poly mulp(const Poly& a, const Poly& b) { Poly r(a.size() + b.size() - 1, 0); for (size_t i = 0; i < a.size(); i++) for (size_t j = 0; j < b.size(); j++) r[i + j] += a[i] * b[j]; return r; }
void addp(Poly& a, const Poly& b, ll c) { if (a.size() < b.size()) a.resize(b.size(), 0); for (size_t i = 0; i < b.size(); i++) a[i] += c * b[i]; }
Poly Xp(int d) { Poly a{1}, b{1}; for (int i = 2; i < d; i++) { Poly c = b; Poly s{0}; s.insert(s.end(), a.begin(), a.end()); addp(c, s, 2); a = b; b = c; } return b; }
Poly Yp(int d) { if (d == 1) return Poly{0}; Poly s{0}; Poly x = Xp(d - 1); for (ll v : x) s.push_back(2 * v); return s; }
int quartet(const set<int>& s, int m, int skip) {        // the split of the tree without one leaf, as a mask
  int f = ((1 << m) - 1) & ~(skip >= 0 ? 1 << skip : 0);
  for (int c : s) { int a = c & f, b = f & ~a; if (__builtin_popcount(a) == 2 && __builtin_popcount(b) == 2) return min(a, b); }
  abort();
}
Poly formulaR(const set<int>& T, const set<int>& S, const vector<int>& sz, int& missing) {
  int m = sz.size(), f = (1 << m) - 1; missing = -1;
  Poly r{1};
  if (m == 4) { for (int p : sz) r = mulp(r, Xp(p)); return r; }
  for (int c : T) if (S.count(c)) {
    int a = __builtin_popcount(c) == 2 ? c : f & ~c, q = 0;
    for (int i = 0; i < m; i++) if (a >> i & 1) q += sz[i]; else r = mulp(r, Xp(sz[i]));
    return mulp(r, Xp(q));
  }
  r = Poly{2}; for (int p : sz) r = mulp(r, Xp(p));
  for (int i = 0; i < m; i++) {
    if (quartet(T, m, i) == quartet(S, m, i)) { if (missing >= 0) abort(); missing = i; continue; }
    Poly q = Yp(sz[i]); for (int j = 0; j < m; j++) if (j != i) q = mulp(q, Xp(sz[j]));
    addp(r, q, 1);
  }
  return r;
}

void init(int n) { N = n; C = (size_t)1 << (n - 1); }
string showSizes(const vector<int>& v) { string s; for (int x : v) s += (s.empty() ? "" : ",") + to_string(x); return s; }

int runBlocks(int n, bool sample, unsigned seed) {
  init(n); mt19937 rng(seed);
  vector<PC> leafs; for (int i = 0; i < n; i++) leafs.push_back(leafCost(i));
  ll bad = 0, mismatch = 0;
  for (int m = 4; m <= 5; m++) {
    vector<P> trees = unrooted(m); vector<set<int>> sp; for (auto& t : trees) sp.push_back(splits(t, m));
    set<int> want = m == 4 ? set<int>{12} : set<int>{28, 24};        // 01|23 and 01|2|34
    size_t it = find(sp.begin(), sp.end(), want) - sp.begin(); if (it == sp.size()) abort();
    ll pairs = 0, noCommon = 0, cntA = 0, cntB = 0; vector<ll> lo(n + 1, 1LL << 60), nonpos(n + 1, 0), loNC(n + 1, 1LL << 60);
    vector<int> sz(m, 1);
    vector<vector<int>> comps;
    auto rec = [&](auto&& self, int i, int left) -> void { if (i == m - 1) { sz[i] = left; comps.push_back(sz); return; }
      for (int a = 1; left - a >= m - 1 - i; a++) { sz[i] = a; self(self, i + 1, left - a); } };
    rec(rec, 0, n);
    for (auto& s : comps) {
      vector<vector<PC>> opt(m); int off = 0;
      for (int i = 0; i < m; i++) {
        const auto& sh = rootedShapes(s[i]);
        if (sample) { int nx = off; opt[i].push_back(shapeCost(sh[rng() % sh.size()], nx, leafs)); }
        else for (auto& q : sh) { int nx = off; opt[i].push_back(shapeCost(q, nx, leafs)); }
        off += s[i];
      }
      vector<Poly> F(trees.size());
      for (size_t j = 0; j < trees.size(); j++) if (j != it) {
        int miss; Poly R = formulaR(sp[it], sp[j], s, miss); F[j] = mulp(R, Poly{0, 2, -2}); F[j].resize(max<size_t>(F[j].size(), n + 1), 0);
      }
      vector<size_t> ix(m, 0); Bytes tv, sv;
      while (true) {
        vector<PC> sub; for (int i = 0; i < m; i++) sub.push_back(opt[i][ix[i]]);
        score(trees[it], sub, tv);
        for (size_t j = 0; j < trees.size(); j++) if (j != it) {
          score(trees[j], sub, sv); auto d = delta(tv, sv); pairs++;
          bool common = false; for (int c : sp[it]) common |= sp[j].count(c) > 0;
          if (m == 5 && !common) { noCommon++; int miss; formulaR(sp[it], sp[j], s, miss); (miss >= 0 ? cntA : cntB)++; }
          for (size_t k = 0; k < F[j].size(); k++) if ((k < d.size() ? d[k] : 0) != F[j][k]) { mismatch++; break; }
          for (int k = 1; k <= n; k++) { lo[k] = min(lo[k], d[k]); if (m == 5 && !common) loNC[k] = min(loNC[k], d[k]); nonpos[k] += d[k] <= 0; if (n >= 3 * k + 3 && d[k] <= 0) { bad++; printf("COUNTEREXAMPLE m=%d sizes %s k=%d value %lld\n", m, showSizes(s).c_str(), k, d[k]); } }
        }
        int i = 0; while (i < m && ++ix[i] == opt[i].size()) ix[i++] = 0;
        if (i == m) break;
      }
    }
    printf("n=%d blocks=%d%s size patterns %zu, pairs %lld", n, m, sample ? " (one random shape each)" : "", comps.size(), pairs);
    if (m == 5) printf(" (no common split: %lld, case 3a %lld, case 3b %lld)", noCommon, cntA, cntB);
    printf("\n");
    for (int k = 1; 3 * k + 2 <= n; k++) {
      printf("   k=%d %s smallest value %lld, pairs with value <= 0: %lld", k, n >= 3 * k + 3 ? "n>=3k+3" : "n=3k+2 (control)", lo[k], nonpos[k]);
      if (m == 5) printf(", smallest without common split %lld", loNC[k]);
      printf("\n");
    }
  }
  printf("   deviations from formulas (4),(5): %lld, counterexamples in range: %lld\n", mismatch, bad);
  return bad || mismatch;
}

int blockCount(const set<int>& T, const set<int>& S, int n) {   // number of maximal common blocks
  int f = (1 << n) - 1, m = 0; vector<int> cand;
  for (int i = 0; i < n; i++) cand.push_back(1 << i);
  for (int c : T) if (S.count(c)) for (int A : {c, f & ~c}) {
    auto inside = [&](const set<int>& X) { set<int> r; for (int d : X) for (int B : {d, f & ~d}) if ((B & ~A) == 0) r.insert(B); return r; };
    if (inside(T) == inside(S)) cand.push_back(A);
  }
  for (int a : cand) { bool mx = true; for (int b : cand) if (a != b && (a & ~b) == 0) mx = false; m += mx; }
  return m;
}
string canon(const P& t) { if (t->leaf >= 0) return "o"; string a = canon(t->l), b = canon(t->r); return a < b ? "(" + a + b + ")" : "(" + b + a + ")"; }
void rerootings(const P& d, const P& u, set<string>& out) {
  string a = canon(d), b = canon(u); out.insert(a < b ? a + "|" + b : b + "|" + a);
  if (d->leaf < 0) { rerootings(d->l, nd(d->r, u), out); rerootings(d->r, nd(d->l, u), out); }
}
int runAll(int n) {
  init(n);
  vector<PC> leafs; for (int i = 0; i < n; i++) leafs.push_back(leafCost(i));
  vector<P> trees = unrooted(n); map<string, P> shapes;
  for (auto& t : trees) { set<string> s; rerootings(t->r, t->l, s); shapes.emplace(*s.begin(), t); }
  vector<set<int>> sp; for (auto& t : trees) sp.push_back(splits(t, n));
  map<int, ll> cnt; map<int, vector<ll>> lo; ll bad = 0, wrongCount = 0;
  vector<Bytes> val(trees.size());
  for (size_t j = 0; j < trees.size(); j++) score(trees[j], leafs, val[j]);
  for (auto& kv : shapes) {
    size_t it = find(trees.begin(), trees.end(), kv.second) - trees.begin(); map<int, ll> here;
    for (size_t j = 0; j < trees.size(); j++) if (sp[j] != sp[it]) {
      int m = blockCount(sp[it], sp[j], n); here[m]++; cnt[m]++;
      auto d = delta(val[it], val[j]); auto& L = lo[m]; if (L.empty()) L.assign(n + 1, 1LL << 60);
      for (int k = 1; k <= n; k++) { L[k] = min(L[k], d[k]); if (m <= 5 && n >= 3 * k + 3 && d[k] <= 0) bad++; }
    }
    // expected: 2 neighbours per inner edge; 10 trees without common split per pair of adjacent inner edges
    int full = (1 << n) - 1; ll adj = 0; vector<int> e(sp[it].begin(), sp[it].end());
    for (size_t a = 0; a < e.size(); a++) for (size_t b = a + 1; b < e.size(); b++) {
      bool ok = false;                          // adjacent: sides A, B disjoint and the rest of the tree is one block
      for (int A : {e[a], full & ~e[a]}) for (int B : {e[b], full & ~e[b]}) if (!(A & B)) { int R = full & ~(A | B);
        if (__builtin_popcount(R) == 1 || sp[it].count(R & 1 ? full & ~R : R)) ok = true; }
      adj += ok;
    }
    if (here[4] != 2 * (n - 3) || here[5] != 10 * adj) wrongCount++;
  }
  printf("n=%d all trees: shapes of T %zu, trees S %zu\n", n, shapes.size(), trees.size());
  for (auto& kv : cnt) { printf("   blocks %d: pairs %lld, smallest value", kv.first, kv.second); for (int k = 1; 3 * k + 2 <= n; k++) printf(" k=%d%s: %lld", k, n >= 3 * k + 3 ? "" : " (control)", lo[kv.first][k]); printf("\n"); }
  printf("   shapes with unexpected number of 4- or 5-block partners: %lld, counterexamples with at most 5 blocks: %lld\n", wrongCount, bad);
  return bad || wrongCount;
}
int main(int c, char** v) {
  if (c < 3) return 2;
  int n = atoi(v[2]);
  return string(v[1]) == "all" ? runAll(n) : runBlocks(n, c > 3, c > 3 ? atoi(v[3]) : 0);
}
