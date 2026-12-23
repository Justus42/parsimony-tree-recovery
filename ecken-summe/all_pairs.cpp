// Exhaustive test of vertex rules for the parsimony sum over A_k(T).
//   all_pairs n k      T: one labelled tree per unrooted shape, S: every labelled tree, S != T.
// Trees are rooted at leaf 0 (colour fixed to +), so there are 2^(n-1) characters.  Messages are 1, -1, 0 (tie).
// Vertex contribution = sum over A_k(T) of (product of the two messages coming from the side away from the root).
// "Own" value: the same number in T itself; it depends only on the sizes of the branches (checked on every shape).
// All counts are exact integers; characters are handled 64 at a time.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef uint64_t u64;
typedef vector<u64> Bits;

int n, K, M, W;                       // leaves, level, nodes per tree (without leaf 0), words per bit vector
struct Node { int a, b, leaf; };      // leaf >= 1 or -1; children stand before their parent, last node = top
typedef vector<Node> Tree;
vector<Tree> trees;

void grow(int leaf, const Tree& t) {  // insert the next leaf on every edge
  if (leaf == n) { trees.push_back(t); return; }
  for (size_t e = 0; e < t.size(); e++) {
    Tree r;
    vector<int> to(t.size());
    for (size_t i = 0; i < t.size(); i++) {
      Node x = t[i];
      if (x.leaf < 0) { x.a = to[x.a]; x.b = to[x.b]; }
      r.push_back(x);
      to[i] = r.size() - 1;
      if (i == e) {
        r.push_back({-1, -1, leaf});
        r.push_back({to[i], (int)r.size() - 1, -1});
        to[i] = r.size() - 1;
      }
    }
    grow(leaf + 1, r);
  }
}

string text(const Tree& t, int i) {
  return t[i].leaf >= 0 ? to_string(t[i].leaf) : "(" + text(t, t[i].a) + "," + text(t, t[i].b) + ")";
}
string text(const Tree& t) { return "(0," + text(t, M - 1) + ")"; }

string shape(const Tree& t) {         // canonical string of the unrooted tree
  vector<vector<int>> nb(M + 1);
  auto join = [&](int x, int y) { nb[x].push_back(y); nb[y].push_back(x); };
  for (int i = 0; i < M; i++) if (t[i].leaf < 0) { join(i, t[i].a); join(i, t[i].b); }
  join(M, M - 1);
  function<string(int, int)> code = [&](int x, int from) {
    vector<string> c;
    for (int y : nb[x]) if (y != from) c.push_back(code(y, x));
    if (c.empty()) return string("o");
    sort(c.begin(), c.end());
    return "(" + c[0] + c[1] + ")";
  };
  string best;
  for (int x = 0; x <= M; x++) if (nb[x].size() == 1) {
    string c = code(nb[x][0], x);
    if (best.empty() || c < best) best = c;
  }
  return best;
}

vector<int> clusters(const Tree& t) {
  vector<int> m(M);
  for (int i = 0; i < M; i++) m[i] = t[i].leaf >= 0 ? 1 << t[i].leaf : m[t[i].a] | m[t[i].b];
  return m;
}

struct Characters { vector<Bits> minus; Bits used; long count; };   // minus[l]: leaf l has colour -1

Characters level(const Tree& t) {
  vector<int> xs, u(M);
  for (int x = 0; x < 1 << n; x += 2) {
    int changes = 0;
    for (int i = 0; i < M; i++) {
      if (t[i].leaf >= 0) { u[i] = x >> t[i].leaf & 1 ? -1 : 1; continue; }
      int p = u[t[i].a], q = u[t[i].b];
      if (p * q == -1) { u[i] = 0; changes++; } else u[i] = p == q ? p : p + q;
    }
    if (u[M - 1] == -1) changes++;
    if (changes == K) xs.push_back(x);
  }
  Characters c;
  c.count = xs.size();
  W = (xs.size() + 63) / 64;
  c.used.assign(W, 0);
  c.minus.assign(n, Bits(W, 0));
  for (size_t i = 0; i < xs.size(); i++) {
    c.used[i / 64] |= 1ull << (i % 64);
    for (int l = 0; l < n; l++) if (xs[i] >> l & 1) c.minus[l][i / 64] |= 1ull << (i % 64);
  }
  return c;
}

struct Numbers {
  vector<array<long, 3>> product;     // per inner vertex: children a*b, a*above, b*above
  vector<long> leafEdge;              // per leaf node: +1 agree, 0 tie, -2 conflict with the rest (index M: leaf 0)
  vector<long> down, tieDown;         // per node: changes inside its clade, ties sent by the clade
  vector<long> up, tieUp;             // the same for the complement of the clade
};

long ones(u64 x) { return __builtin_popcountll(x); }

Numbers measure(const Tree& t, const Characters& c) {
  static vector<Bits> P, N, AP, AN;   // message of the clade / message arriving from above is 1, -1
  P.assign(M, Bits(W)); N = P; AP = P; AN = P;
  Numbers r;
  r.product.assign(M, {0, 0, 0});
  r.leafEdge.assign(M + 1, 0);
  r.down.assign(M, 0); r.tieDown = r.up = r.tieUp = r.down;
  vector<long> edge(M, 0);
  auto meet = [](u64 p1, u64 n1, u64 p2, u64 n2, u64& p, u64& q) {
    p = (p1 & ~n2) | (p2 & ~n1);
    q = (n1 & ~p2) | (n2 & ~p1);
  };
  for (int i = 0; i < M; i++) {
    int a = t[i].a, b = t[i].b;
    for (int w = 0; w < W; w++) {
      if (t[i].leaf >= 0) { N[i][w] = c.minus[t[i].leaf][w]; P[i][w] = c.used[w] & ~N[i][w]; }
      else {
        meet(P[a][w], N[a][w], P[b][w], N[b][w], P[i][w], N[i][w]);
        r.down[i] += ones((P[a][w] & N[b][w]) | (N[a][w] & P[b][w]));
      }
      r.tieDown[i] += ones(c.used[w] & ~(P[i][w] | N[i][w]));
    }
    if (t[i].leaf < 0) r.down[i] += r.down[a] + r.down[b];
  }
  for (int w = 0; w < W; w++) { AP[M - 1][w] = c.used[w]; AN[M - 1][w] = 0; }
  for (int i = M - 1; i >= 0; i--) {
    int a = t[i].a, b = t[i].b;
    for (int w = 0; w < W; w++) {
      u64 p3 = AP[i][w], n3 = AN[i][w], p = P[i][w], q = N[i][w];
      edge[i] += ones((p & n3) | (q & p3));
      r.tieUp[i] += ones(c.used[w] & ~(p3 | n3));
      long g = ones((p & p3) | (q & n3)) - 2 * ones((p & n3) | (q & p3));
      if (t[i].leaf >= 0) r.leafEdge[i] += g;
      if (i == M - 1) r.leafEdge[M] += g;
      if (t[i].leaf >= 0) continue;
      u64 p1 = P[a][w], n1 = N[a][w], p2 = P[b][w], n2 = N[b][w];
      meet(p3, n3, p2, n2, AP[a][w], AN[a][w]);
      meet(p3, n3, p1, n1, AP[b][w], AN[b][w]);
      r.product[i][0] += ones((p1 & p2) | (n1 & n2)) - ones((p1 & n2) | (n1 & p2));
      r.product[i][1] += ones((p1 & p3) | (n1 & n3)) - ones((p1 & n3) | (n1 & p3));
      r.product[i][2] += ones((p2 & p3) | (n2 & n3)) - ones((p2 & n3) | (n2 & p3));
    }
  }
  long total = r.down[M - 1] + edge[M - 1];
  for (int i = 0; i < M; i++) r.up[i] = total - r.down[i] - edge[i];
  return r;
}

// contributions of the n-1 vertices when the tree is rooted at leaf r; own values (by branch sizes) alongside
void contributions(const Tree& t, const vector<int>& cl, const Numbers& s, int r, vector<long>& out,
                   vector<array<int, 2>>& sizes) {
  out.clear(); sizes.clear();
  for (int i = 0; i < M; i++) {
    if (t[i].leaf >= 0) {
      if (t[i].leaf == r) { out.push_back(s.leafEdge[i]); sizes.push_back({0, 0}); }
      continue;
    }
    int x = __builtin_popcount(cl[t[i].a]), y = __builtin_popcount(cl[t[i].b]), z = n - x - y;
    int which = cl[t[i].a] >> r & 1 ? 2 : cl[t[i].b] >> r & 1 ? 1 : 0;
    int p = which == 2 ? y : x, q = which == 0 ? y : z;
    out.push_back(s.product[i][which]);
    sizes.push_back({min(p, q), max(p, q)});
  }
  if (r == 0) { out.push_back(s.leafEdge[M]); sizes.push_back({0, 0}); }
}

struct Example { long count = 0; string first; void hit(const string& s) { if (!count++) first = s; } };

struct Interval {                     // constants c with D0 - c*Dz >= 0 for every clade seen so far
  double lo = -1e18, hi = 1e18;
  long none = 0, minimum = 1 << 30, clades = 0;
  void add(long d0, long dz) {
    clades++;
    minimum = min(minimum, d0);
    if (dz > 0) hi = min(hi, double(d0) / dz);
    else if (dz < 0) lo = max(lo, double(d0) / dz);
    else if (d0 < 0) none++;
  }
  void print(const char* name) {
    printf("  clades, %s: %ld, smallest D0 %ld, admissible c in [%.4f, %.4f]%s\n", name, clades, minimum, lo + 0.0, hi,
           none || lo > hi ? " EMPTY" : "");
  }
};

int main(int argc, char** argv) {
  if (argc != 3) { fprintf(stderr, "usage: all_pairs n k\n"); return 1; }
  n = atoi(argv[1]); K = atoi(argv[2]);
  M = 2 * (n - 1) - 1;
  grow(2, Tree{{-1, -1, 1}});
  vector<vector<int>> cl, splits;
  vector<int> reps;
  set<string> seen;
  for (size_t i = 0; i < trees.size(); i++) {
    cl.push_back(clusters(trees[i]));
    vector<int> s;
    for (int m : cl[i]) if (__builtin_popcount(m) > 1 && __builtin_popcount(m) < n - 1) s.push_back(m);
    sort(s.begin(), s.end());
    splits.push_back(s);
    if (seen.insert(shape(trees[i])).second) reps.push_back(i);
  }
  map<array<int, 2>, long> own;
  map<int, long> ownChanges, ownTies;
  vector<long> value;
  vector<array<int, 2>> sizes;
  auto fix = [](auto& table, auto key, long v) {
    auto it = table.emplace(key, v).first;
    if (it->second != v) { printf("own value depends on more than sizes\n"); exit(1); }
  };
  for (int i : reps) {
    Numbers s = measure(trees[i], level(trees[i]));
    for (int r = 0; r < n; r++) {
      contributions(trees[i], cl[i], s, r, value, sizes);
      for (size_t j = 0; j < value.size(); j++) fix(own, sizes[j], value[j]);
    }
    for (int j = 0; j < M; j++) {
      int z = __builtin_popcount(cl[i][j]);
      fix(ownChanges, z, s.down[j]); fix(ownTies, z, s.tieDown[j]);
      fix(ownChanges, n - z, s.up[j]); fix(ownTies, n - z, s.tieUp[j]);
    }
  }
  long pairs = 0, disjoint = 0, lost = 0;
  Example someRoot, noRoot, sortedSome, sortedAll;
  Interval all, apart;
  for (int i : reps) {
    Characters c = level(trees[i]);
    Numbers st = measure(trees[i], c);
    vector<vector<long>> base(n);
    for (int r = 0; r < n; r++) {
      contributions(trees[i], cl[i], st, r, base[r], sizes);
      sort(base[r].begin(), base[r].end());
    }
    for (size_t j = 0; j < trees.size(); j++) {
      if ((int)j == i) continue;
      pairs++;
      vector<int> common;
      set_intersection(splits[i].begin(), splits[i].end(), splits[j].begin(), splits[j].end(), back_inserter(common));
      Numbers s = measure(trees[j], c);
      bool free = common.empty();
      for (int q = 0; q < M; q++) {
        int z = __builtin_popcount(cl[j][q]);
        if (z > 1) { long d = s.down[q] - ownChanges[z], e = s.tieDown[q] - ownTies[z]; all.add(d, e); if (free) apart.add(d, e); }
        if (n - z > 1) { long d = s.up[q] - ownChanges[n - z], e = s.tieUp[q] - ownTies[n - z]; all.add(d, e); if (free) apart.add(d, e); }
      }
      if (!free) continue;
      disjoint++;
      string name = "T=" + text(trees[i]) + " S=" + text(trees[j]);
      int goodSigns = 0, goodSorted = 0;
      long gain = 0;
      for (int r = 0; r < n; r++) {
        contributions(trees[j], cl[j], s, r, value, sizes);
        bool ok = true;
        long sum = 0;
        for (size_t v = 0; v < value.size(); v++) { long d = own[sizes[v]] - value[v]; sum += d; ok &= d >= 0; }
        if (r && sum != gain) { printf("vertex sum depends on the root\n"); return 1; }
        gain = sum;
        goodSigns += ok;
        sort(value.begin(), value.end());
        ok = true;
        for (size_t v = 0; v < value.size(); v++) ok &= value[v] <= base[r][v];
        goodSorted += ok;
      }
      if (gain <= 0) lost++;
      if (goodSigns < n) someRoot.hit(name);
      if (!goodSigns) noRoot.hit(name);
      if (goodSorted < n) sortedSome.hit(name);
      if (!goodSorted) sortedAll.hit(name);
    }
  }
  printf("n=%d k=%d: %zu shapes of T, %ld pairs, %ld without common split, T does not win %ld\n", n, K, reps.size(), pairs,
         disjoint, lost);
  auto show = [](const char* name, const Example& e) {
    printf("  %s: %ld%s%s\n", name, e.count, e.count ? "  first " : "", e.first.c_str());
  };
  show("some vertex has the wrong sign for at least one root leaf", someRoot);
  show("some vertex has the wrong sign for every root leaf", noRoot);
  show("sorted comparison fails for at least one root leaf", sortedSome);
  show("sorted comparison fails for every root leaf", sortedAll);
  apart.print("pairs without common split");
  all.print("all pairs");
}
