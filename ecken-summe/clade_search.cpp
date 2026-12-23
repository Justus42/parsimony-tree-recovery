// Annealing search for the clade rule: tau is a rooted tree on m of the n leaves.
//   D0 = changes inside tau over A_k(T)  minus the same number for a clade of T with m leaves
//   Dz = ties sent by tau over A_k(T)    minus the same number for a clade of T with m leaves
//   clade_search n k m seconds seed mode     mode 0: tau may share splits with T, mode 1: it may not
// Prints the smallest D0 and the constants c for which D0 >= c*Dz held at every tree visited.
// A split of tau is shared if tau, completed to a tree on all n leaves in any way, has a split of T inside tau.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;

mt19937_64 rng;
int n, K;
int pick(int m) { return rng() % m; }

struct Tree {                          // nodes 0..n-1 are leaves, inner nodes follow; only nodes in `used` count
  vector<array<int, 2>> child;
  vector<int> parent, used;
  int root;
  Tree() : child(2 * n, {-1, -1}), parent(2 * n, -1), root(-1) {}
  void replace(int above, int old, int now) {  // put `now` where `old` hangs
    parent[now] = above;
    if (above < 0) root = now;
    else (child[above][0] == old ? child[above][0] : child[above][1]) = now;
  }
  int sibling(int x) const { auto& c = child[parent[x]]; return c[0] == x ? c[1] : c[0]; }
  bool above(int a, int x) const { for (; x >= 0; x = parent[x]) if (x == a) return true; return false; }
  void hang(int joint, int x, int y) { // joint becomes the parent of y and x, at the place of y
    replace(parent[y], y, joint);
    child[joint] = {y, x};
    parent[x] = parent[y] = joint;
  }
  void remove(int leaf) {
    int p = parent[leaf], s = sibling(leaf);
    replace(parent[p], p, s);
    used.erase(std::remove_if(used.begin(), used.end(), [&](int v) { return v == leaf || v == p; }), used.end());
  }
  void move_branch() {
    for (int tries = 0; tries < 50; tries++) {
      int x = used[pick(used.size())], y = used[pick(used.size())];
      if (x == root || above(x, y) || y == parent[x]) continue;
      int p = parent[x];
      replace(parent[p], p, sibling(x));
      hang(p, x, y);
      return;
    }
  }
  string text(int v) const {
    return v < n ? to_string(v) : "(" + text(child[v][0]) + "," + text(child[v][1]) + ")";
  }
  string text() const { return text(root); }
  void order(int v, vector<int>& leaves) const {
    if (v < n) leaves.push_back(v);
    else { order(child[v][0], leaves); order(child[v][1], leaves); }
  }
};

Tree random_tree(vector<int> leaves, bool caterpillar) {
  shuffle(leaves.begin(), leaves.end(), rng);
  Tree t;
  t.root = leaves[0];
  t.used = {leaves[0]};
  for (size_t i = 1; i < leaves.size(); i++) {
    int joint = n + i - 1;
    t.hang(joint, leaves[i], caterpillar ? t.root : t.used[pick(t.used.size())]);
    t.used.push_back(leaves[i]);
    t.used.push_back(joint);
  }
  return t;
}

struct Characters { int words; vector<vector<u64>> minus; vector<u64> used; long count; };

Characters level(const Tree& t) {      // all characters with leaf n-1 = + and exactly K changes on t
  static const u64 low[6] = {0xaaaaaaaaaaaaaaaaull, 0xccccccccccccccccull, 0xf0f0f0f0f0f0f0f0ull,
                             0xff00ff00ff00ff00ull, 0xffff0000ffff0000ull, 0xffffffff00000000ull};
  long blocks = 1L << (n - 7);
  vector<vector<u64>> P(2 * n, vector<u64>(blocks)), N(P), count(4, vector<u64>(blocks));
  function<void(int)> run = [&](int v) {
    if (v < n) {
      for (long w = 0; w < blocks; w++) {
        N[v][w] = v == n - 1 ? 0 : v < 6 ? low[v] : (w >> (v - 6) & 1) ? ~0ull : 0;
        P[v][w] = ~N[v][w];
      }
      return;
    }
    int a = t.child[v][0], b = t.child[v][1];
    run(a); run(b);
    for (long w = 0; w < blocks; w++) {
      u64 p1 = P[a][w], n1 = N[a][w], p2 = P[b][w], n2 = N[b][w], carry = (p1 & n2) | (n1 & p2);
      P[v][w] = (p1 & ~n2) | (p2 & ~n1);
      N[v][w] = (n1 & ~p2) | (n2 & ~p1);
      for (auto& digit : count) { u64 next = digit[w] & carry; digit[w] ^= carry; carry = next; }
    }
  };
  run(t.root);
  vector<long> xs;
  for (long w = 0; w < blocks; w++) {
    u64 hit = ~0ull;
    for (int d = 0; d < 4; d++) hit &= K >> d & 1 ? count[d][w] : ~count[d][w];
    for (; hit; hit &= hit - 1) xs.push_back(64 * w + __builtin_ctzll(hit));
  }
  Characters c;
  c.count = xs.size();
  c.words = (c.count + 63) / 64;
  c.used.assign(c.words, 0);
  c.minus.assign(n, c.used);
  for (long i = 0; i < c.count; i++) {
    c.used[i / 64] |= 1ull << (i % 64);
    for (int l = 0; l < n; l++) if (xs[i] >> l & 1) c.minus[l][i / 64] |= 1ull << (i % 64);
  }
  return c;
}

struct Value { long changes, ties; };

Value measure(const Tree& t, int top, const Characters& c) {
  static vector<vector<u64>> P, N;
  P.resize(2 * n); N.resize(2 * n);
  Value r{0, 0};
  function<void(int)> run = [&](int v) {
    P[v].resize(c.words); N[v].resize(c.words);
    if (v < n) {
      for (int w = 0; w < c.words; w++) { N[v][w] = c.minus[v][w]; P[v][w] = c.used[w] & ~N[v][w]; }
      return;
    }
    int a = t.child[v][0], b = t.child[v][1];
    run(a); run(b);
    for (int w = 0; w < c.words; w++) {
      u64 p1 = P[a][w], n1 = N[a][w], p2 = P[b][w], n2 = N[b][w];
      P[v][w] = (p1 & ~n2) | (p2 & ~n1);
      N[v][w] = (n1 & ~p2) | (n2 & ~p1);
      r.changes += __builtin_popcountll((p1 & n2) | (n1 & p2));
    }
  };
  run(top);
  for (int w = 0; w < c.words; w++) r.ties += __builtin_popcountll(c.used[w] & ~(P[top][w] | N[top][w]));
  return r;
}

set<u64> splits(const Tree& t) {       // as leaf sets without leaf 0; includes the whole leaf set of t if proper
  set<u64> out;
  u64 full = (1ull << n) - 1;
  function<u64(int)> run = [&](int v) -> u64 {
    if (v < n) return 1ull << v;
    u64 m = run(t.child[v][0]) | run(t.child[v][1]), s = m & 1 ? full ^ m : m;
    int size = __builtin_popcountll(s);
    if (size > 1 && size < n - 1) out.insert(s);
    return m;
  };
  run(t.root);
  return out;
}

int main(int argc, char** argv) {
  if (argc != 7) { fprintf(stderr, "usage: clade_search n k m seconds seed mode   (8 <= n, k < 16)\n"); return 1; }
  n = atoi(argv[1]); K = atoi(argv[2]);
  int m = atoi(argv[3]);
  double limit = atof(argv[4]);
  rng.seed(atoi(argv[5]));
  bool apart = atoi(argv[6]);
  if (n < 8 || m < 3 || m > n) return 1;
  auto start = chrono::steady_clock::now();
  auto running = [&] { return chrono::duration<double>(chrono::steady_clock::now() - start).count() < limit; };
  vector<int> leaves(n);
  iota(leaves.begin(), leaves.end(), 0);
  Tree reference = random_tree(leaves, true);  // caterpillar: the inner node n+m-2 carries a clade with m leaves
  Value own = measure(reference, n + m - 2, level(reference));
  double lo = -1e18, hi = 1e18;
  long none = 0, least = 1L << 40, visited = 0, count = 0;
  string low, high, smallest;
  while (running()) {
    double c = pick(1001) / 1000., weight = apart ? .002 * (1 + pick(20)) : 0, heat = .002 * (1 + pick(10));
    Tree T = random_tree(leaves, pick(3) == 0);
    vector<int> chosen;
    T.order(T.root, chosen);
    if (pick(2)) shuffle(chosen.begin(), chosen.end(), rng);
    else rotate(chosen.begin(), chosen.begin() + pick(n), chosen.end());
    vector<int> dropped(chosen.begin() + m, chosen.end());
    chosen.resize(m);
    Tree tau = random_tree(chosen, pick(3) == 0);
    if (pick(4)) { tau = T; for (int l : dropped) tau.remove(l); }   // start from T restricted to the chosen leaves
    Characters chars = level(T);
    count = chars.count;
    set<u64> st = splits(T);
    auto shared = [&](const Tree& t) { int q = 0; for (u64 s : splits(t)) q += st.count(s); return q; };
    double now = 1e9;
    for (int step = 0, stall = 0; step < 2500 && stall < 400 && running(); step++) {
      Tree next = tau;
      if (step) { next.move_branch(); if (pick(4) == 0) next.move_branch(); }
      Value v = measure(next, next.root, chars);
      long d0 = v.changes - own.changes, dz = v.ties - own.ties;
      int common = apart ? shared(next) : 0;
      if (!common) {
        visited++;
        auto name = [&] { return "D0=" + to_string(d0) + " Dz=" + to_string(dz) + " T=" + T.text() + " tau=" + next.text(); };
        if (d0 < least) { least = d0; smallest = name(); }
        if (dz > 0 && double(d0) / dz < hi) { hi = double(d0) / dz; high = name(); }
        if (dz < 0 && double(d0) / dz > lo) { lo = double(d0) / dz; low = name(); }
        if (dz == 0 && d0 < 0) none++;
      }
      double score = (d0 - c * dz) / chars.count + weight * common;
      if (score < now - 1e-12) stall = 0; else stall++;
      if (score < now || exp((now - score) / heat) > pick(1000000) / 1e6) { tau = next; now = score; }
      heat = max(.0002, heat * .997);
    }
  }
  printf("n=%d k=%d m=%d %s: |A_k|/2=%ld, trees tau %ld, smallest D0 %ld, c in [%.4f, %.4f]%s\n", n, K, m,
         apart ? "no shared split" : "any tau", count, visited, least, lo < -1e17 ? -INFINITY : lo + 0.0, hi, none || lo > hi ? " EMPTY" : "");
  printf("  smallest %s\n  low  %s\n  high %s\n", smallest.c_str(), low.c_str(), high.c_str());
}
