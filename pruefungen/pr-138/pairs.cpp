// Independent recount for the review of pull request 138. No code from that pull request.
// Lengths in T: breadth-first search in F_2^n/<1> with the 2n-3 edge splits of T as generators.
// Lengths in S: Sankoff costs. Characters: leaf n-1 has state 0, so 2^(n-1) characters.
//   pairs all n              every shape of T against every S; prints  r_0 r_1 ... | T | S | A2 A3 B3   (distinct r)
//   pairs random n1 n2 count seed    random pairs (independent, or S = T after a few moves), same output
// A2 = sum W^2, A3 = sum W^3, Q = sum (s+t) W^2 over the 2^(n-1) characters; B3 = sum |W|^3. The identity
//   4 (3R'(1) - (n-8) R(1)) = 3Q - (2n-7) A2 - A3      is checked for every pair; the program aborts if it fails.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
typedef unsigned char u8;
typedef vector<int> Vi;
struct Tree { int n; vector<Vi> g; };  // vertices 0..n-1 leaves, then inner ones; adjacency lists
static void link(Tree& t, int a, int b) { t.g[a].push_back(b); t.g[b].push_back(a); }
static void cut(Tree& t, int a, int b) {
  auto del = [&](int x, int y) { t.g[x].erase(find(t.g[x].begin(), t.g[x].end(), y)); };
  del(a, b); del(b, a);
}
static vector<pair<int, int>> edges(const Tree& t) {
  vector<pair<int, int>> e;
  for (int a = 0; a < (int)t.g.size(); a++) for (int b : t.g[a]) if (a < b) e.push_back({a, b});
  return e;
}
static void insert_leaf(Tree& t, int leaf, int inner, pair<int, int> e) {
  cut(t, e.first, e.second); link(t, e.first, inner); link(t, e.second, inner); link(t, leaf, inner);
}
static void remove_leaf(Tree& t, int leaf) {
  int v = t.g[leaf][0]; cut(t, leaf, v);
  int a = t.g[v][0], b = t.g[v][1]; cut(t, v, a); cut(t, v, b); link(t, a, b);
}
static Tree start(int n) {
  Tree t; t.n = n; t.g.assign(2 * n - 2, Vi());
  for (int i = 0; i < 3; i++) link(t, i, n);
  return t;
}
static string code(const Tree& t, int v, int p, bool names) {
  if (v < t.n) return names ? to_string(v) : "o";
  vector<string> s; for (int w : t.g[v]) if (w != p) s.push_back(code(t, w, v, names));
  if (!names) sort(s.begin(), s.end());
  string r = "("; for (size_t i = 0; i < s.size(); i++) r += (i ? "," : "") + s[i]; return r + ")";
}
static string shape(const Tree& t) {
  string best;
  for (auto e : edges(t)) { string a = code(t, e.first, e.second, 0), b = code(t, e.second, e.first, 0);
    string s = min(a, b) + max(a, b); if (best.empty() || s < best) best = s; }
  return best;
}
static string text(const Tree& t) { int l = t.n - 1, v = t.g[l][0]; return "(" + to_string(l) + "," + code(t, v, l, 1) + ")"; }
static vector<u8> cayley(const Tree& t) {
  int n = t.n, N = 1 << (n - 1); vector<int> gen;
  function<int(int, int)> below = [&](int v, int p) { if (v < n) return 1 << v; int m = 0; for (int w : t.g[v]) if (w != p) m |= below(w, v); return m; };
  for (auto e : edges(t)) { int m = below(e.first, e.second); if (m >> (n - 1) & 1) m ^= (1 << n) - 1; gen.push_back(m); }
  vector<u8> d(N, 255); vector<int> q{0}; d[0] = 0;
  for (size_t i = 0; i < q.size(); i++) for (int m : gen) { int y = q[i] ^ m; if (d[y] == 255) { d[y] = d[q[i]] + 1; q.push_back(y); } }
  return d;
}
struct Sankoff {
  int n, N; vector<vector<u8>> c0, c1;
  Sankoff(int n) : n(n), N(1 << (n - 1)), c0(2 * n, vector<u8>(N)), c1(c0) {
    for (int i = 0; i < n; i++) for (int x = 0; x < N; x++) { int b = i < n - 1 ? x >> i & 1 : 0; c0[i][x] = b ? 100 : 0; c1[i][x] = b ? 0 : 100; }
  }
  void go(const Tree& t, int v, int p) {
    if (v < n) return;
    int k[2], i = 0; for (int w : t.g[v]) if (w != p) { go(t, w, v); k[i++] = w; }
    u8 *a0 = c0[k[0]].data(), *a1 = c1[k[0]].data(), *b0 = c0[k[1]].data(), *b1 = c1[k[1]].data(), *r0 = c0[v].data(), *r1 = c1[v].data();
#pragma GCC ivdep
    for (int x = 0; x < N; x++) {
      u8 p0 = a0[x] < a1[x] + 1 ? a0[x] : a1[x] + 1, p1 = a1[x] < a0[x] + 1 ? a1[x] : a0[x] + 1;
      u8 q0 = b0[x] < b1[x] + 1 ? b0[x] : b1[x] + 1, q1 = b1[x] < b0[x] + 1 ? b1[x] : b0[x] + 1;
      r0[x] = p0 + q0; r1[x] = p1 + q1;
    }
  }
  void run(const Tree& t, vector<u8>& s) {
    int l = n - 1, v = t.g[l][0]; go(t, v, l); s.resize(N);
    u8 *a = c0[v].data(), *b = c1[v].data(), *o = s.data();
    for (int x = 0; x < N; x++) o[x] = a[x] < b[x] + 1 ? a[x] : b[x] + 1;
  }
};
struct Res { vector<long> r; long A2, A3, B3; };
static Res compare(int n, const vector<u8>& t, const vector<u8>& s) {
  int N = 1 << (n - 1), J = n / 2; long cnt[12][25] = {};  // joint counts of (t, s - t + 12)
  for (int x = 0; x < N; x++) cnt[t[x]][s[x] - t[x] + 12]++;
  Res R; R.A2 = R.A3 = R.B3 = 0; long Q = 0, a = 0;
  for (int k = 0; k <= J; k++) {
    for (int d = -12; d <= 12; d++) { long c = cnt[k][d + 12]; a += c * d; R.A2 += c * d * d; R.A3 += c * d * d * d; R.B3 += c * abs(d * d * d); Q += c * (2 * k + d) * d * d; }
    if (k) R.r.push_back(a); else if (a) abort();
  }
  if (a) { puts("r does not end in 0"); abort(); }
  long M = 0; for (int j = 0; j < (int)R.r.size(); j++) { if (R.r[j] < 0) { puts("negative r"); abort(); } M += (3 * j + 8 - n) * R.r[j]; }
  if (4 * M != 3 * Q - (2 * n - 7) * R.A2 - R.A3) { puts("symmetric form fails"); abort(); }
  return R;
}
int main(int c, char** v) {
  if (c < 3) return 1;
  map<vector<long>, string> seen; long pairs = 0, abs_fail = 0;
  auto note = [&](int n, const Tree& T, const Tree& S, const Res& R) {
    bool z = true; for (long x : R.r) z &= !x; if (z) return;
    pairs++;
    vector<long> key = R.r; key.push_back(n); 
    long M = 0; for (int j = 0; j < (int)R.r.size(); j++) M += (3 * j + 8 - n) * R.r[j];
    abs_fail += 4 * M + R.A3 <= R.B3;  // decoupled form with sum |W|^3 fails
    if (!seen.count(key)) seen[key] = text(T) + " | " + text(S);
  };
  if (!strcmp(v[1], "all")) {
    int n = atoi(v[2]); vector<pair<Tree, vector<u8>>> Ts; set<string> sh;
    Tree t = start(n);
    function<void(int, function<void()>)> rec = [&](int i, function<void()> f) {
      if (i == n) { f(); return; }
      for (auto e : edges(t)) { Tree old = t; insert_leaf(t, i, n + i - 2, e); rec(i + 1, f); t = old; }
    };
    // shapes: grow only one tree per shape
    vector<Tree> layer{start(n)};
    for (int i = 3; i < n; i++) { vector<Tree> next; set<string> s;
      for (auto& a : layer) for (auto e : edges(a)) { Tree b = a; insert_leaf(b, i, n + i - 2, e);
        // canonical form of the partial tree: unused leaves have no neighbours and do not matter
        if (s.insert(shape(b)).second) next.push_back(b); }
      layer = next; }
    for (auto& a : layer) Ts.push_back({a, cayley(a)});
    fprintf(stderr, "n = %d: %zu shapes\n", n, Ts.size());
    Sankoff K(n); vector<u8> s; long trees = 0;
    { auto s2 = cayley(layer[0]); K.run(layer[0], s); if (s != s2) { puts("two length programs differ"); abort(); } }
    t = start(n);
    rec(3, [&] { trees++; K.run(t, s); for (auto& T : Ts) note(n, T.first, t, compare(n, T.second, s)); });
    fprintf(stderr, "n = %d: %ld trees S, %ld pairs T != S, |W|^3 form fails for %ld\n", n, trees, pairs, abs_fail);
  } else {
    int n1 = atoi(v[2]), n2 = atoi(v[3]), count = atoi(v[4]); mt19937 g(atoi(v[5]));
    vector<Sankoff*> K(32, nullptr);
    for (int z = 0; z < count; z++) {
      int n = n1 + g() % (n2 - n1 + 1); if (!K[n]) K[n] = new Sankoff(n);
      auto rnd = [&] { Tree t = start(n); int cat = g() % 3; for (int i = 3; i < n; i++) { auto e = edges(t);
          if (!cat) { vector<pair<int,int>> f; for (auto x : e) if (x.first < n) f.push_back(x); e = f; }
          insert_leaf(t, i, n + i - 2, e[g() % e.size()]); }
        Vi p(n); for (int i = 0; i < n; i++) p[i] = i; shuffle(p.begin(), p.end(), g); Tree u = t; 
        for (auto& l : u.g) l.clear(); for (auto e : edges(t)) link(u, e.first < n ? p[e.first] : e.first, e.second < n ? p[e.second] : e.second); return u; };
      Tree T = rnd(), S = T;
      if (g() % 2) S = rnd(); else for (int m = 1 + g() % 4; m--;) { int l = g() % n, in = S.g[l][0]; remove_leaf(S, l); vector<pair<int,int>> e = edges(S); insert_leaf(S, l, in, e[g() % e.size()]); }
      vector<u8> s; K[n]->run(S, s); if (z % 50 == 0 && s != cayley(S)) { puts("two length programs differ"); abort(); }
      note(n, T, S, compare(n, cayley(T), s));
    }
    fprintf(stderr, "random n = %d..%d: %ld pairs T != S\n", n1, n2, pairs);
  }
  for (auto& k : seen) { printf("%ld ", k.first.back()); for (size_t i = 0; i + 1 < k.first.size(); i++) printf("%ld ", k.first[i]); printf("| %s\n", k.second.c_str()); }
}
