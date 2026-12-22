// Random descent against candidates of ../versuche/kirschen-induktion.md.  Only "mean" has survived so far.
// usage: candidates MODE n k seconds seed        g++ -O3 -march=native candidates.cpp
//   subtree   T on n leaves, tau any rooted tree on any c < n of them: sum over A_k(T) of 2*cost(tau) - [tau sends *]  minus its value for tau inside T (falls at 15 4)
//   raw       the same with cost(tau) only (falls at 9 2)
//   mean      T = T1.T2, S = S1.S2 on the same split: 2 G(S1.S2) - G(T1.S2) - G(S1.T2),  G(X) = sum over A_k(T) of l(x, X)
//   side      G(S1.S2) - G(T1.S2) (falls at 12 3)
// All 2^(n-1) characters with leaf 0 coloured a are handled in parallel as bits, so counts are half of those over all characters.
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <algorithm>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<uint64_t> Bits;
struct Node { int l, r, leaf; };
struct Tree { vector<Node> v; int root; };
struct Val { Bits a, b; vector<Bits> conflicts; };
static size_t W; static mt19937_64 rng; static vector<Bits> colour;

static Tree random_tree(const vector<int>& ls) {
  Tree t; t.v.push_back({-1, -1, ls[0]}); t.root = 0;
  for (size_t i = 1; i < ls.size(); i++) {
    int e = rng() % t.v.size(), lf = t.v.size(); t.v.push_back({-1, -1, ls[i]}); int nn = t.v.size();
    for (auto& x : t.v) { if (x.l == e) x.l = nn; if (x.r == e) x.r = nn; }
    t.v.push_back({e, lf, -1}); if (e == t.root) t.root = nn;
  }
  return t;
}
static int copy_without(const Tree& t, int u, int skip, Tree& o) {
  if (u == skip) return -1;
  if (t.v[u].leaf >= 0) { o.v.push_back(t.v[u]); return o.v.size() - 1; }
  int a = copy_without(t, t.v[u].l, skip, o), b = copy_without(t, t.v[u].r, skip, o);
  if (a < 0) return b;
  if (b < 0) return a;
  o.v.push_back({a, b, -1}); return o.v.size() - 1;
}
static Tree mutate(const Tree& t) {               // swap two leaves, or prune and regraft a subtree
  if (t.v.size() < 4) return t;
  if (rng() % 3 == 0) {
    Tree o = t; vector<int> ls; for (size_t i = 0; i < o.v.size(); i++) if (o.v[i].leaf >= 0) ls.push_back(i);
    swap(o.v[ls[rng() % ls.size()]].leaf, o.v[ls[rng() % ls.size()]].leaf); return o;
  }
  int s; do s = rng() % t.v.size(); while (s == t.root);
  Tree o; o.root = copy_without(t, t.root, s, o); int m = o.v.size(), e = rng() % m, sub = copy_without(t, s, -9, o), nn = o.v.size();
  for (int q = 0; q < m; q++) { if (o.v[q].l == e) o.v[q].l = nn; if (o.v[q].r == e) o.v[q].r = nn; }
  o.v.push_back({e, sub, -1}); if (e == o.root) o.root = nn;
  return o;
}
static void join(const Bits& a1, const Bits& b1, const Bits& a2, const Bits& b2, Val& o, Bits& a, Bits& b) {
  Bits z(W); a.resize(W); b.resize(W);
  for (size_t i = 0; i < W; i++) { uint64_t A = a1[i] | a2[i], B = b1[i] | b2[i]; z[i] = (a1[i] & b2[i]) | (b1[i] & a2[i]); a[i] = A & ~B; b[i] = B & ~A; }
  o.conflicts.push_back(z);
}
static void rec(const Tree& t, int u, Val& o, Bits& a, Bits& b) {
  if (t.v[u].leaf >= 0) { a = b = colour[t.v[u].leaf]; for (auto& x : b) x = ~x; return; }
  Bits a1, b1, a2, b2; rec(t, t.v[u].l, o, a1, b1); rec(t, t.v[u].r, o, a2, b2); join(a1, b1, a2, b2, o, a, b);
}
static Val eval(const Tree& t) { Val o; rec(t, t.root, o, o.a, o.b); return o; }
static Val glue(const Val& x, const Val& y) {
  Val o; o.conflicts = x.conflicts; o.conflicts.insert(o.conflicts.end(), y.conflicts.begin(), y.conflicts.end()); join(x.a, x.b, y.a, y.b, o, o.a, o.b); return o;
}
static Bits level(const Val& t, int k) {
  vector<Bits> p(5, Bits(W, 0));
  for (auto& c : t.conflicts) for (size_t i = 0; i < W; i++) { uint64_t z = c[i]; for (int j = 0; j < 5 && z; j++) { uint64_t g = p[j][i] & z; p[j][i] ^= z; z = g; } }
  Bits r(W, ~0ull); for (int j = 0; j < 5; j++) for (size_t i = 0; i < W; i++) r[i] &= k >> j & 1 ? p[j][i] : ~p[j][i];
  return r;
}
static long total(const Bits& A, const Val& s) { long q = 0; for (auto& c : s.conflicts) for (size_t i = 0; i < W; i++) q += __builtin_popcountll(A[i] & c[i]); return q; }
static long neutral(const Bits& A, const Val& s) { long q = 0; for (size_t i = 0; i < W; i++) q += __builtin_popcountll(A[i] & ~(s.a[i] | s.b[i])); return q; }
static string show(const Tree& t, int u) { return t.v[u].leaf >= 0 ? to_string(t.v[u].leaf) : "(" + show(t, t.v[u].l) + "," + show(t, t.v[u].r) + ")"; }

int main(int, char** av) {
  string mode = av[1]; int n = atoi(av[2]), k = atoi(av[3]); double secs = atof(av[4]); rng.seed(atoi(av[5]));
  W = (1ull << (n - 1)) / 64; colour.assign(n, Bits(W, 0)); colour[0].assign(W, ~0ull);
  for (int l = 1; l < n; l++) for (size_t x = 0; x < W * 64; x++) if (x >> (l - 1) & 1) colour[l][x / 64] |= 1ull << (x % 64);
  bool split = mode == "mean" || mode == "side"; int half = mode == "raw" ? 0 : 1;
  vector<int> all(n); iota(all.begin(), all.end(), 0);
  auto measure = [&](const Bits& A, const Val& s) { return 2 * total(A, s) - half * neutral(A, s); };
  vector<long> base(n + 1, 0);
  if (!split) for (int c = 2; c < n; c++) {       // tau inside T: any tree with such a subtree
    Tree in = random_tree(vector<int>(all.begin(), all.begin() + c)), out = random_tree(vector<int>(all.begin() + c, all.end()));
    Val i = eval(in); base[c] = measure(level(glue(i, eval(out)), k), i);
  }
  auto t0 = chrono::steady_clock::now(); auto late = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count() > secs; };
  long best = LONG_MAX, tested = 0;
  while (!late()) {
    int c = split ? 3 + rng() % (n - 5) : 2 + rng() % (n - 2); shuffle(all.begin(), all.end(), rng);
    vector<int> C(all.begin(), all.begin() + c), D(all.begin() + c, all.end());
    vector<Tree> t = split ? vector<Tree>{random_tree(C), random_tree(C), random_tree(D), random_tree(D)} : vector<Tree>{random_tree(all), random_tree(C)};
    auto value = [&](const vector<Tree>& t) -> long {
      tested++;
      if (!split) return measure(level(eval(t[0]), k), eval(t[1])) - base[c];
      Val T1 = eval(t[0]), S1 = eval(t[1]), T2 = eval(t[2]), S2 = eval(t[3]);
      if (T1.a == S1.a || T2.a == S2.a) return LONG_MAX;
      Bits A = level(glue(T1, T2), k); long g = total(A, glue(S1, S2)), x = total(A, glue(T1, S2));
      return mode == "side" ? g - x : 2 * g - x - total(A, glue(S1, T2));
    };
    long cur = value(t);
    for (int stall = 0; stall < 300 && !late(); stall++) {
      auto u = t; int q = rng() % t.size(); u[q] = mutate(u[q]); long s = value(u);
      if (s <= cur) { if (s < cur) stall = 0; cur = s; t = u; }
      if (cur < best) { best = cur; printf("%ld:", best); for (auto& x : t) printf(" %s", show(x, x.root).c_str()); puts(""); fflush(stdout); }
    }
  }
  printf("%s n=%d k=%d seed %s: %ld comparisons, smallest value %ld\n", mode.c_str(), n, k, av[5], tested, best);
}
