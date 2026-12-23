// Independent recount for the review of pull request 140 (J*: remove a cherry, M*: remove a leaf). No code from it.
// For each case the integer polynomial  P = Delta(T,S) - (1+2z)^(q-1) Delta(T',S')  over all 2^n colourings is printed once,
// with its multiplicity; q = 2: T' = T minus a cherry of T, q = 1: T' = T minus a leaf.  check_step.py does the rest.
//   step all n q [part parts]      every shape of T, every cherry (leaf), every S
//   step random n1 n2 pairs q seed
// Lengths in T (mode all): breadth-first search with the edge splits as generators. Lengths in S: Sankoff costs.
// In mode all the removed leaves carry the last labels, S is grown from S' by inserting them on every edge.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned char u8;
typedef vector<int> Vi;
typedef pair<int, int> E;
struct Tree { int n; vector<Vi> g; };
static void link(Tree& t, int a, int b) { t.g[a].push_back(b); t.g[b].push_back(a); }
static void cut(Tree& t, int a, int b) {
  t.g[a].erase(find(t.g[a].begin(), t.g[a].end(), b)); t.g[b].erase(find(t.g[b].begin(), t.g[b].end(), a)); }
static vector<E> edges(const Tree& t) { vector<E> e; for (int a = 0; a < (int)t.g.size(); a++) for (int b : t.g[a]) if (a < b) e.push_back({a, b}); return e; }
static void insert_leaf(Tree& t, int leaf, int in, E e) { cut(t, e.first, e.second); link(t, e.first, in); link(t, e.second, in); link(t, leaf, in); }
static int remove_leaf(Tree& t, int leaf) { int v = t.g[leaf][0]; cut(t, leaf, v); int a = t.g[v][0], b = t.g[v][1]; cut(t, v, a); cut(t, v, b); link(t, a, b); return v; }
static Tree start(int n) { Tree t; t.n = n; t.g.assign(2 * n - 2, Vi()); for (int i = 0; i < 3; i++) link(t, i, n); return t; }
static string code(const Tree& t, int v, int p) { if (v < t.n) return "o"; vector<string> s; for (int w : t.g[v]) if (w != p) s.push_back(code(t, w, v)); sort(s.begin(), s.end()); string r = "("; for (auto& x : s) r += x; return r + ")"; }
static string shape(const Tree& t) { string best; for (auto e : edges(t)) { string a = code(t, e.first, e.second), b = code(t, e.second, e.first), s = min(a, b) + max(a, b); if (best.empty() || s < best) best = s; } return best; }
static Tree relabel(const Tree& t, const Vi& p) { Tree u = t; for (auto& l : u.g) l.clear(); for (auto e : edges(t)) link(u, e.first < t.n ? p[e.first] : e.first, e.second < t.n ? p[e.second] : e.second); return u; }
static vector<u8> cayley(const Tree& t, int leaves) {  // leaves 0..leaves-1 present; result for masks of 0..n-2, leaf n-1 = 0
  int M = 1 << leaves; Vi gen; function<int(int, int)> below = [&](int v, int p) { if (v < t.n) return 1 << v; int m = 0; for (int w : t.g[v]) if (w != p) m |= below(w, v); return m; };
  for (auto e : edges(t)) gen.push_back(below(e.first, e.second));
  vector<u8> d(M, 255); Vi q{0, M - 1}; d[0] = d[M - 1] = 0;
  for (size_t i = 0; i < q.size(); i++) for (int m : gen) if (d[q[i] ^ m] == 255) { d[q[i] ^ m] = d[q[i]] + 1; q.push_back(q[i] ^ m); }
  vector<u8> r(1 << (t.n - 1)); for (int x = 0; x < (int)r.size(); x++) r[x] = d[x & (M - 1)]; return r; }
struct Sankoff {
  int n, N; vector<vector<u8>> a, b;
  Sankoff(int n) : n(n), N(1 << (n - 1)), a(2 * n, vector<u8>(N)), b(a) { for (int i = 0; i < n; i++) for (int x = 0; x < N; x++) { int c = i < n - 1 ? x >> i & 1 : 0; a[i][x] = c ? 100 : 0; b[i][x] = c ? 0 : 100; } }
  void go(const Tree& t, int v, int p) { if (v < n) return; int k[2], i = 0; for (int w : t.g[v]) if (w != p) { go(t, w, v); k[i++] = w; }
    u8 *a0 = a[k[0]].data(), *a1 = b[k[0]].data(), *b0 = a[k[1]].data(), *b1 = b[k[1]].data(), *r0 = a[v].data(), *r1 = b[v].data();
#pragma GCC ivdep
    for (int x = 0; x < N; x++) { u8 p0 = min<u8>(a0[x], a1[x] + 1), p1 = min<u8>(a1[x], a0[x] + 1), q0 = min<u8>(b0[x], b1[x] + 1), q1 = min<u8>(b1[x], b0[x] + 1); r0[x] = p0 + q0; r1[x] = p1 + q1; } }
  void run(const Tree& t, vector<u8>& s) { int l = 0; while (t.g[l].empty()) l++; int v = t.g[l][0]; go(t, v, l); s.resize(N);
    u8 *p = a[v].data(), *q = b[v].data(), *c = a[l].data(), *o = s.data();
#pragma GCC ivdep
    for (int x = 0; x < N; x++) o[x] = c[x] ? min<u8>(p[x] + 1, q[x]) : min<u8>(p[x], q[x] + 1); } };
struct Side { int J; vector<vector<u8>> mask; vector<long> base;
  Side(const vector<u8>& t, int J) : J(J), mask(J + 1, vector<u8>(t.size())), base(J + 1) { for (size_t x = 0; x < t.size(); x++) { mask[t[x]][x] = 255; base[t[x]] += t[x]; } }
  void D(const vector<u8>& s, long* d) const { for (int k = 0; k <= J; k++) { const u8 *m = mask[k].data(), *o = s.data(); unsigned c = 0; int N = s.size(); for (int x = 0; x < N; x++) c += o[x] & m[x]; d[k] = (long)c - base[k]; } } };
typedef vector<long> P;
static map<P, long> found;
static void put(int n, int q, const long* d, const long* e, int J) {  // sums over 2^(n-1) colourings
  P p(J + 3); p[0] = n; bool z = true; for (int k = 0; k <= J; k++) z &= !d[k];
  for (int k = 0; k <= J; k++) p[1 + k] += 2 * d[k];
  for (int k = 0; k <= J; k++) if (e[k]) { if (q == 1) p[1 + k] -= e[k]; else { p[1 + k] -= e[k] / 2; p[2 + k] -= e[k]; } }
  if (!z) found[p]++; }
int main(int c, char** v) {
  if (c < 4) return 1;
  long pairs = 0, cases = 0;
  if (!strcmp(v[1], "all")) {
    int n = atoi(v[2]), q = atoi(v[3]), part = c > 5 ? atoi(v[4]) : 0, parts = c > 5 ? atoi(v[5]) : 1, J = n / 2;
    vector<Tree> layer{start(n)};
    for (int i = 3; i < n; i++) { vector<Tree> next; set<string> s; for (auto& a : layer) for (auto e : edges(a)) { Tree b = a; insert_leaf(b, i, n + i - 2, e); if (s.insert(shape(b)).second) next.push_back(b); } layer = next; }
    struct Var { Side t, u; }; vector<Var> vars;
    for (auto& T : layer) { vector<Vi> rem;
      for (int i = 0; i < n; i++) if (q == 1) rem.push_back({i}); else for (int j = i + 1; j < n; j++) if (T.g[i][0] == T.g[j][0]) rem.push_back({i, j});
      for (auto& r : rem) { Vi p(n, -1); int hi = n - 1, lo = 0; for (int i : r) p[i] = hi--; for (int i = 0; i < n; i++) if (p[i] < 0) p[i] = lo++;
        Tree A = relabel(T, p), B = A; for (int i = 0; i < q; i++) remove_leaf(B, n - 1 - i);
        if (n - q < 3) return 1;
        vars.push_back({Side(cayley(A, n), J), Side(cayley(B, n - q), J)}); } }
    fprintf(stderr, "n = %d q = %d: %zu shapes, %zu removals\n", n, q, layer.size(), vars.size());
    Sankoff K(n); vector<u8> s; Tree t = start(n); long no = 0; vector<array<long, 12>> e(vars.size());
    function<void(int)> rec = [&](int i) {
      if (i == n - q) { if (no++ % parts != part) return; K.run(t, s); for (size_t a = 0; a < vars.size(); a++) { e[a].fill(0); vars[a].u.D(s, e[a].data()); } }
      if (i == n) { K.run(t, s); long d[12] = {}; for (size_t a = 0; a < vars.size(); a++) { vars[a].t.D(s, d); put(n, q, d, e[a].data(), J); } return; }
      for (auto x : edges(t)) { Tree old = t; insert_leaf(t, i, n + i - 2, x); rec(i + 1); t = old; } };
    rec(3);
  } else {
    int n1 = atoi(v[2]), n2 = atoi(v[3]), count = atoi(v[4]), q = atoi(v[5]); mt19937 g(atoi(v[6])); vector<Sankoff*> K(32, nullptr);
    for (int z = 0; z < count; z++) { int n = n1 + g() % (n2 - n1 + 1), J = n / 2; if (!K[n]) K[n] = new Sankoff(n);
      auto rnd = [&] { Tree t = start(n); int cat = g() % 3; for (int i = 3; i < n; i++) { auto e = edges(t); if (!cat) { vector<E> f; for (auto x : e) if (x.first < n) f.push_back(x); e = f; } insert_leaf(t, i, n + i - 2, e[g() % e.size()]); }
        Vi p(n); for (int i = 0; i < n; i++) p[i] = i; shuffle(p.begin(), p.end(), g); return relabel(t, p); };
      Tree T = rnd(), S = T; int kind = g() % 3;
      if (!kind) S = rnd(); else for (int m = 1 + g() % 4; m--;) { int l = g() % n, in = remove_leaf(S, l); auto e = edges(S); insert_leaf(S, l, in, e[g() % e.size()]); }
      vector<u8> t, s; K[n]->run(T, t); K[n]->run(S, s); long d[20] = {}; Side(t, J).D(s, d); bool zero = true; for (long x : d) zero &= !x; if (zero) continue; pairs++;
      vector<Vi> rem; for (int i = 0; i < n; i++) if (q == 1) rem.push_back({i}); else for (int j = i + 1; j < n; j++) if (T.g[i][0] == T.g[j][0]) rem.push_back({i, j});
      for (auto& r : rem) { Tree A = T, B = S; for (int i : r) { remove_leaf(A, i); remove_leaf(B, i); } K[n]->run(A, t); K[n]->run(B, s); long e[20] = {}; Side(t, J).D(s, e); put(n, q, d, e, J); } }
    fprintf(stderr, "random n = %d..%d q = %d: %ld pairs\n", n1, n2, q, pairs);
  }
  for (auto& k : found) { cases += k.second; printf("%ld |", k.second); for (long x : k.first) printf(" %ld", x); puts(""); }
  fprintf(stderr, "%ld cases, %zu different polynomials\n", cases, found.size());
}
