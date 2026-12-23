// For every shape of T (n leaves) and all trees S: distinct vectors r_0..r_{n/2-1}, r_j = half the sum of s-t over
// characters with t <= j+1. Usage: ./enumerate n > R<n>.txt   (n = 6..10). Output: r | example T | example S (leaf n
// sits at the root edge).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef vector<u64> V;
int n, W;
vector<V> leafbit;
struct Nd {
  int l, r;
};
// tree: arrays; leaves 0..n-2, root attaches leaf n-1 (state 1)
struct Tr {
  vector<int> L, R, P;
  int root;
};
static void lens(const Tr& t, vector<V>& A, vector<V>& B, V c[4]) {  // A: may be 1, B: may be 0 ; sets {1},{0},{0,1}
  int m = t.L.size();
  for (int i = 0; i < 4; i++) fill(c[i].begin(), c[i].end(), 0);
  function<void(int)> go = [&](int v) {
    if (v < n - 1) return;
    int l = t.L[v], r = t.R[v];
    go(l);
    go(r);
    for (int w = 0; w < W; w++) {
      u64 a = A[l][w] & A[r][w], b = B[l][w] & B[r][w];
      u64 e = ~(a | b);
      A[v][w] = a | (e & (A[l][w] | A[r][w]));
      B[v][w] = b | (e & (B[l][w] | B[r][w]));
      u64 x = e;
      for (int i = 0; i < 4; i++) {
        u64 y = c[i][w] & x;
        c[i][w] ^= x;
        x = y;
      }
    }
  };
  go(t.root);
  for (int w = 0; w < W; w++) {
    u64 x = ~A[t.root][w];
    for (int i = 0; i < 4; i++) {
      u64 y = c[i][w] & x;
      c[i][w] ^= x;
      x = y;
    }
  }
}
string newick(const Tr& t, int v) {
  if (v < n - 1) return to_string(v + 1);
  string a = newick(t, t.L[v]), b = newick(t, t.R[v]);
  return "(" + a + "," + b + ")";
}
string shape(const Tr& t) {  // unrooted canonical
  int m = t.L.size();
  vector<vector<int>> g(m + 1);
  function<void(int)> go = [&](int v) {
    if (v < n - 1) return;
    for (int c : {t.L[v], t.R[v]}) {
      g[v].push_back(c);
      g[c].push_back(v);
      go(c);
    }
  };
  go(t.root);
  g[m].push_back(t.root);
  g[t.root].push_back(m);
  function<string(int, int)> c = [&](int v, int p) -> string {
    vector<string> s;
    for (int w : g[v])
      if (w != p) s.push_back(c(w, v));
    if (s.empty()) return "o";
    sort(s.begin(), s.end());
    string r = "(";
    for (auto& x : s) r += x;
    return r + ")";
  };
  string best;
  for (int v = 0; v < m; v++)
    for (int w : g[v])
      if (w > v || 1) {
        string a = c(v, w), b = c(w, v);
        string s = a < b ? a + b : b + a;
        if (best.empty() || s < best) best = s;
      }
  return best;
}
int main(int ac, char** av) {
  n = atoi(av[1]);
  int N = n - 1;
  W = max(1, (1 << N) / 64);
  u64 full = N >= 6 ? ~0ull : ((1ull << (1 << N)) - 1);
  int m = 2 * N - 1;
  vector<V> A(m, V(W)), B(m, V(W));
  for (int i = 0; i < N; i++)
    for (int f = 0; f < (1 << N); f++)
      if (f >> i & 1)
        A[i][f / 64] |= 1ull << (f % 64);
      else
        B[i][f / 64] |= 1ull << (f % 64);
  Tr t;
  t.L.assign(m, -1);
  t.R = t.P = t.L;
  map<string, Tr> shapes;
  auto enumT = [&](function<void()> cb) {
    function<void(int)> add = [&](int i) {
      if (i == N) {
        cb();
        return;
      }
      int v = N + i - 1;  // internal node id
      vector<int> ed;
      function<void(int)> col = [&](int x) {
        ed.push_back(x);
        if (x >= N) {
          col(t.L[x]);
          col(t.R[x]);
        }
      };
      col(t.root);
      for (int x : ed) {
        int p = t.P[x];
        t.L[v] = x;
        t.R[v] = i;
        t.P[v] = p;
        t.P[x] = v;
        t.P[i] = v;
        if (p < 0)
          t.root = v;
        else if (t.L[p] == x)
          t.L[p] = v;
        else
          t.R[p] = v;
        add(i + 1);
        t.P[x] = p;
        if (p < 0)
          t.root = x;
        else if (t.L[p] == v)
          t.L[p] = x;
        else
          t.R[p] = x;
      }
    };
    t.root = 0;
    t.P[0] = -1;
    add(1);
  };
  // shapes: only need reps; collect
  int cnt = 0;
  if (n <= 9)
    enumT([&] {
      string s = shape(t);
      if (!shapes.count(s)) shapes[s] = t;
    });
  else {
    mt19937 g(1);
    int miss = 0;  // random addition to get shapes
    while (miss < 20000) {
      t.root = 0;
      t.P[0] = -1;
      for (int i = 1; i < N; i++) {
        vector<int> ed;
        function<void(int)> col = [&](int x) {
          ed.push_back(x);
          if (x >= N) {
            col(t.L[x]);
            col(t.R[x]);
          }
        };
        col(t.root);
        int x = ed[g() % ed.size()], p = t.P[x], v = N + i - 1;
        t.L[v] = x;
        t.R[v] = i;
        t.P[v] = p;
        t.P[x] = v;
        t.P[i] = v;
        if (p < 0)
          t.root = v;
        else if (t.L[p] == x)
          t.L[p] = v;
        else
          t.R[p] = v;
      }
      string s = shape(t);
      if (shapes.count(s))
        miss++;
      else {
        shapes[s] = t;
        miss = 0;
      }
    }
  }
  struct Q {
    Tr t;
    vector<V> cum;
    vector<long long> base;
  };
  vector<Q> qs;
  V c[4];
  for (auto& x : c) x.assign(W, 0);
  int K = n / 2;
  for (auto& kv : shapes) {
    Q q;
    q.t = kv.second;
    lens(q.t, A, B, c);
    q.cum.assign(K + 1, V(W));
    q.base.assign(K + 1, 0);
    for (int k = 0; k <= K; k++)
      for (int f = 0; f < (1 << N); f++) {
        int l = 0;
        for (int i = 0; i < 4; i++) l |= (c[i][f / 64] >> (f % 64) & 1) << i;
        if (l <= k) {
          q.cum[k][f / 64] |= 1ull << (f % 64);
          q.base[k] += l;
        }
      }
    qs.push_back(q);
  }
  fprintf(stderr, "shapes %zu\n", qs.size());
  vector<map<vector<long long>, string>> seen(qs.size());
  t.root = 0;
  enumT([&] {
    lens(t, A, B, c);
    for (size_t j = 0; j < qs.size(); j++) {
      vector<long long> r(K);
      for (int k = 1; k <= K; k++) {
        long long s = 0;
        for (int i = 0; i < 4; i++) {
          long long p = 0;
          for (int w = 0; w < W; w++) p += __builtin_popcountll(c[i][w] & qs[j].cum[k][w] & (full));
          s += p << i;
        }
        r[k - 1] = s - qs[j].base[k];
      }
      if (!seen[j].count(r)) seen[j][r] = newick(t, t.root);
    }
  });
  for (size_t j = 0; j < qs.size(); j++)
    for (auto& kv : seen[j]) {
      for (auto x : kv.first) printf("%lld ", x);
      printf("| %s | %s\n", newick(qs[j].t, qs[j].t.root).c_str(), kv.second.c_str());
    }
}
