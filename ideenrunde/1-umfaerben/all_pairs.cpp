// All leaf labelled S against one T per unrooted shape, n leaves, colourings modulo global flip.
// Checks for level k: D (conjecture), diag, cell, tail as in test2.py. Usage: all_pairs n k
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned char u8;
int n; int N;
struct Tr { int l[24], r[24], m; };            // nodes 0..n-2 leaves, n-1.. internal; root = last
static vector<array<short,2>> cur;
// tree as parent-insertion code: insert leaf i above node code[i]
static void build(const vector<int>& code, vector<array<int,2>>& ch, int& root) {
  int nn = n - 1; ch.assign(2 * nn, {-1, -1}); vector<int> par(2 * nn, -1); root = 0; int next = nn;
  vector<int> nodes = {0};
  for (int i = 1; i < nn; i++) {
    int v = nodes[code[i]], w = next++;
    int p = par[v]; ch[w] = {v, i}; par[v] = w; par[i] = w; par[w] = p;
    if (p < 0) root = w; else (ch[p][0] == v ? ch[p][0] : ch[p][1]) = w;
    nodes.push_back(i); nodes.push_back(w);
  }
}
static void eval(const vector<array<int,2>>& ch, int root, u8* len) {
  static thread_local vector<vector<u8>> buf; if (buf.empty()) buf.assign(48, vector<u8>(N));
  memset(len, 0, N);
  function<void(int)> go = [&](int v) {
    u8* o = buf[v].data();
    if (ch[v][0] < 0) { for (int x = 0; x < N; x++) o[x] = 1 + ((x >> v) & 1); return; }
    go(ch[v][0]); go(ch[v][1]); const u8 *a = buf[ch[v][0]].data(), *b = buf[ch[v][1]].data();
    for (int x = 0; x < N; x++) { u8 i = a[x] & b[x], z = (i == 0); o[x] = i | (u8)(3 * z); len[x] += z; }
  };
  go(root); u8* a = buf[root].data(); for (int x = 0; x < N; x++) len[x] += !(a[x] & 1);  // leaf n-1 has colour 0
}
static string ushape(const vector<array<int,2>>& ch, int root) {   // unrooted shape: min over leaf rootings
  vector<vector<int>> g(2 * n); auto add = [&](int a, int b) { g[a].push_back(b); g[b].push_back(a); };
  function<void(int)> go = [&](int v) { if (ch[v][0] >= 0) for (int c : ch[v]) { add(v, c); go(c); } };
  go(root); int L = 2 * n - 1; add(root, L); string best;
  function<string(int,int)> f = [&](int v, int p) { vector<string> s; for (int c : g[v]) if (c != p) s.push_back(f(c, v));
    sort(s.begin(), s.end()); string o = "("; for (auto& q : s) o += q; return o + ")"; };
  for (int v = 0; v < 2 * n; v++) if (g[v].size() == 1) { string q = f(g[v][0], v); if (best.empty() || q < best) best = q; }
  return best;
}
int main(int c, char** a) {
  n = atoi(a[1]); int k = atoi(a[2]); N = 1 << (n - 1);
  long tot = 1; for (int i = 1; i < n - 1; i++) tot *= 2 * i - 1;
  auto decode = [&](long id) { vector<int> code(n - 1); for (int i = 1; i < n - 1; i++) { code[i] = id % (2 * i - 1); id /= 2 * i - 1; } return code; };
  map<string, long> reps; vector<array<int,2>> ch; int root;
  for (long id = 0; id < tot; id += max(1L, tot / 400000)) { build(decode(id), ch, root); reps.emplace(ushape(ch, root), id); }
  vector<vector<u8>> T; vector<long> ids; for (auto& p : reps) { build(decode(p.second), ch, root); T.emplace_back(N); eval(ch, root, T.back().data()); ids.push_back(p.second); }
  vector<vector<int>> lev(T.size()); for (size_t i = 0; i < T.size(); i++) for (int x = 0; x < N; x++) if (T[i][x] <= k) lev[i].push_back(x);
  long mn[4] = {1 << 30, 1 << 30, 1 << 30, 1 << 30}, bad[4] = {}, pairs = 0;
  #pragma omp parallel for schedule(dynamic, 4096) reduction(min: mn[:4]) reduction(+: bad[:4], pairs)
  for (long id = 0; id < tot; id++) {
    static thread_local vector<u8> s; s.resize(N); vector<array<int,2>> h; int r; build(decode(id), h, r); eval(h, r, s.data());
    for (size_t i = 0; i < T.size(); i++) {
      if (id == ids[i]) continue; int M[16][16] = {}; for (int x : lev[i]) M[T[i][x]][s[x]]++;
      bool same = true; for (int j = 0; j < 16; j++) if (j != 1 && M[1][j]) same = false; if (same) continue;
      long v[4] = {0, 1 << 30, 1 << 30, 1 << 30}; for (int j = 0; j < 16; j++) v[0] += (long)(j - k) * M[k][j];
      for (int d = 1; d <= k; d++) { long hi = M[k][k + d]; v[1] = min(v[1], hi - M[k - d][k]); v[2] = min(v[2], hi - M[k][k - d]);
        long up = 0, lo = 0; for (int j = k + d; j < 16; j++) up += M[k][j]; for (int j = 0; j <= k - d; j++) lo += M[k][j]; v[3] = min(v[3], up - lo); }
      pairs++; for (int q = 0; q < 4; q++) { mn[q] = min(mn[q], v[q]); bad[q] += v[q] < 0; }
    }
  }
  printf("n=%d k=%d shapes=%zu pairs=%ld  min D/diag/cell/tail: %ld %ld %ld %ld  violations: %ld %ld %ld %ld\n", n, k, T.size(), pairs, mn[0], mn[1], mn[2], mn[3], bad[0], bad[1], bad[2], bad[3]);
}
