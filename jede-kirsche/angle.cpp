// Sign of the angle form Im F(phi) for all pairs with n leaves, phi = 0.5, 1, ..., 59.5 degrees.
//   sum_k D_k cos^k(phi) [cos((3k-n+2)phi) + 2cos((3k-n+4)phi)]      usage: angle n [part parts]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
typedef vector<U> V;
int n, W;
vector<V> leafp;
struct Tr {
  int m;
  vector<array<int, 2>> ch;
  vector<int> par;
};  // nodes 0..n-1 leaves, rooted at leaf 0's neighbour edge
mt19937_64 rng(1);
// tree: arrays L[],R[] for internal n..2n-3, root index
struct T2 {
  int L[40], R[40], root, cnt;
};
void planes(const T2& t, int v, U* p, U* m, vector<U>& conf, int& ci) {  // recursive
  if (v < n) {
    memcpy(p, leafp[v].data(), 8 * W);
    for (int i = 0; i < W; i++) m[i] = ~p[i];
    return;
  }
  U p1[64], m1[64], p2[64], m2[64];
  planes(t, t.L[v], p1, m1, conf, ci);
  planes(t, t.R[v], p2, m2, conf, ci);
  U* c = &conf[ci * W];
  ci++;
  for (int i = 0; i < W; i++) {
    c[i] = (p1[i] & m2[i]) | (m1[i] & p2[i]);
    p[i] = (p1[i] | p2[i]) & ~c[i];
    m[i] = (m1[i] | m2[i]) & ~c[i];
  }
}
void confs(const T2& t, vector<U>& conf) {
  int ci = 0;
  conf.assign((n - 1) * W, 0);
  U p[64], m[64];
  planes(t, t.root, p, m, conf, ci);
  U* c = &conf[ci * W];
  for (int i = 0; i < W; i++) c[i] = (p[i] & ~leafp[0][i]) | (m[i] & leafp[0][i]);
}
string str(const T2& t, int v) { return v < n ? to_string(v) : "(" + str(t, t.L[v]) + "," + str(t, t.R[v]) + ")"; }
string canon(const T2& t, int v, int par, vector<vector<int>>& adj) {
  vector<string> s;
  for (int w : adj[v])
    if (w != par) s.push_back(canon(t, w, v, adj));
  if (s.empty()) return "x";
  sort(s.begin(), s.end());
  string r = "(";
  for (auto& a : s) r += a;
  return r + ")";
}
string ucanon(const T2& t) {
  vector<vector<int>> adj(2 * n);
  for (int v = n; v < t.cnt; v++)
    for (int c : {t.L[v], t.R[v]}) {
      adj[v].push_back(c);
      adj[c].push_back(v);
    }
  adj[0].push_back(t.root);
  adj[t.root].push_back(0);
  string b;
  for (int v = n; v < t.cnt; v++) {
    string s = canon(t, v, -1, adj);
    if (b.empty() || s < b) b = s;
  }
  return b;
}
template <class Fn>
void en(T2& t, int next, Fn f) {
  if (next == n) {
    f(t);
    return;
  }
  int c = t.cnt;  // insert leaf 'next' on each edge: above each node v (non leaf0)
  vector<int> nodes;
  for (int v = 1; v < next; v++) nodes.push_back(v);
  for (int v = n; v < c; v++) nodes.push_back(v);
  for (int v : nodes) {
    T2 s = t;
    int k = s.cnt++;
    s.L[k] = v;
    s.R[k] = next;
    if (s.root == v)
      s.root = k;
    else
      for (int w = n; w < c; w++) {
        if (s.L[w] == v) {
          s.L[w] = k;
          break;
        }
        if (s.R[w] == v) {
          s.R[w] = k;
          break;
        }
      }
    en(s, next + 1, f);
  }
}
int main(int a, char** b) {
  n = atoi(b[1]);
  int part = a > 2 ? atoi(b[2]) : 0, parts = a > 3 ? atoi(b[3]) : 1;
  W = max(1, (1 << (n - 1)) / 64);
  U tail = (n - 1 < 6) ? ((1ull << (1 << (n - 1))) - 1) : ~0ull;
  leafp.assign(n, V(W, 0));
  for (int x = 0; x < (1 << (n - 1)); x++)
    for (int v = 0; v < n; v++)
      if (v == 0 || !((x >> (v - 1)) & 1)) leafp[v][x / 64] |= 1ull << (x % 64);
  map<string, T2> shapes;
  T2 t0;
  t0.cnt = n;
  t0.root = 1;
  en(t0, 2, [&](T2& t) {
    if (n > 8 && shapes.size() >= (n == 9 ? 6u : n == 10 ? 11u : 18u)) return;
    string c = ucanon(t);
    if (!shapes.count(c)) shapes[c] = t;
  });
  fprintf(stderr, "shapes %zu\n", shapes.size());
  const int G = 119;
  int K = n / 2;
  vector<vector<double>> om(G, vector<double>(K + 1));
  for (int g = 0; g < G; g++) {
    double f = (g + 1) * 0.5 * M_PI / 180;
    for (int k = 0; k <= K; k++)
      om[g][k] = pow(cos(f), k) * (cos((3 * k - n + 2) * f) + 2 * cos((3 * k - n + 4) * f)) / (sin(f) * cos(f)) / (sin(f));
  }
  vector<double> mn(G, 1e300);
  vector<long> neg(G, 0);
  vector<string> who(G);
  long tot = 0;
  int first = G;
  string fw;
  int si = 0;
  for (auto& kv : shapes) {
    if (si++ % parts != part) continue;
    vector<U> ct;
    confs(kv.second, ct);
    vector<int> t(1 << (n - 1), 0);
    for (int x = 0; x < (1 << (n - 1)); x++)
      for (int v = 0; v < n - 1; v++) t[x] += (ct[v * W + x / 64] >> (x % 64)) & 1;
    vector<V> mask(K + 1, V(W, 0));
    vector<long> a0(K + 1, 0);
    for (int x = 0; x < (1 << (n - 1)); x++) {
      mask[t[x]][x / 64] |= 1ull << (x % 64);
      a0[t[x]] += t[x];
    }
    vector<U> cs;
    T2 t1;
    t1.cnt = n;
    t1.root = 1;
    string ts = str(kv.second, kv.second.root);
    en(t1, 2, [&](T2& s) {
      confs(s, cs);
      long D[20];
      bool z = true;
      for (int k = 1; k <= K; k++) {
        long c = 0;
        for (int v = 0; v < n - 1; v++)
          for (int i = 0; i < W; i++) c += __builtin_popcountll(cs[v * W + i] & mask[k][i] & tail);
        D[k] = c - a0[k];
        if (D[k]) z = false;
      }
      if (z) return;
      tot++;
      for (int g = 0; g < G; g++) {
        double p = 0;
        for (int k = 1; k <= K; k++) p += D[k] * om[g][k];
        if (p < -1e-7) {
          neg[g]++;
          if (g < first) {
            first = g;
            fw = ts + " | " + str(s, s.root);
          }
        }
        if (p < mn[g]) {
          mn[g] = p;
          who[g] = ts + " | " + str(s, s.root);
        }
      }
    });
  }
  printf("n=%d pairs %ld first negative at phi=%.1f deg %s\n", n, tot, (first + 1) * 0.5, fw.c_str());
  for (int g = 1; g < G; g += 8) printf("phi %.1f min %.5g neg %ld  %s\n", (g + 1) * 0.5, mn[g], neg[g], who[g].c_str());
}
