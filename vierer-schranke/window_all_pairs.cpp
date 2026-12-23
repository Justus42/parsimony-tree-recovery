// distinct R(T,S) over all S for each shape of T, n<=10. R=Delta/(2z(1-z))
#include <bits/stdc++.h>
using namespace std;
typedef vector<array<int, 2>> Tree;  // nodes: leaves 0..n-1, internal; rooted at leaf 0
int n;
struct T {
  vector<int> L, R;
  int root;
};                                                           // rooted at leaf 0: child tree root
static void lens(const T& t, int n, vector<uint8_t>& out) {  // colors: leaf0=0
  int N = 1 << (n - 1);
  out.assign(N, 0);
  static vector<vector<uint8_t>> st;
  st.assign(t.L.size(), {});
  function<void(int)> f = [&](int v) {
    auto& s = st[v];
    s.resize(N);
    if (v < n) {
      for (int x = 0; x < N; x++) s[x] = (x >> (v - 1) & 1) ? 2 : 1;
      return;
    }
    f(t.L[v]);
    f(t.R[v]);
    auto& a = st[t.L[v]];
    auto& b = st[t.R[v]];
    for (int x = 0; x < N; x++) {
      int i = a[x] & b[x];
      out[x] += !i;
      s[x] = i ? i : (a[x] | b[x]);
    }
  };
  f(t.root);
  for (int x = 0; x < N; x++) out[x] += !(st[t.root][x] & 1);
}
string shape(const T& t, int n) {  // canonical unrooted: root at each leaf min string
  int m = t.L.size();
  vector<vector<int>> adj(m);
  function<void(int)> g = [&](int v) {
    if (v < n) return;
    for (int c : {t.L[v], t.R[v]}) {
      adj[v].push_back(c);
      adj[c].push_back(v);
      g(c);
    }
  };
  g(t.root);
  adj[0].push_back(t.root);
  adj[t.root].push_back(0);
  function<string(int, int)> h = [&](int v, int p) -> string {
    vector<string> c;
    for (int w : adj[v])
      if (w != p) c.push_back(h(w, v));
    if (c.empty()) return "x";
    sort(c.begin(), c.end());
    return "(" + c[0] + c[1] + ")";
  };
  string b;
  for (int l = 0; l < n; l++) {
    string s = h(adj[l][0], l);
    if (b.empty() || s < b) b = s;
  }
  return b;
}
string nw(const T& t, int v, int n) {
  return v < n ? to_string(v) : "(" + nw(t, t.L[v], n) + "," + nw(t, t.R[v], n) + ")";
}
int main(int c, char** v) {
  n = atoi(v[1]);
  vector<T> all;
  // enumerate by inserting leaf k on each edge
  function<void(T, int, function<void(const T&)>)> rec = [&](T t, int k, function<void(const T&)> cb) {
    if (k == n) {
      cb(t);
      return;
    }
    int id = n + k - 2;
    vector<int> nodes;
    function<void(int)> g = [&](int x) {
      nodes.push_back(x);
      if (x >= n) {
        g(t.L[x]);
        g(t.R[x]);
      }
    };
    g(t.root);
    for (int x : nodes) {
      T u = t;
      u.L[id] = x;
      u.R[id] = k;
      if (x == u.root)
        u.root = id;
      else
        for (int y = n; y < id; y++) {
          if (u.L[y] == x)
            u.L[y] = id;
          else if (u.R[y] == x)
            u.R[y] = id;
        }
      rec(u, k + 1, cb);
    }
  };
  T t0;
  t0.L.assign(2 * n - 2, -1);
  t0.R = t0.L;
  t0.root = 1;
  map<string, T> reps;
  {  // shapes: enumerate incrementally may be large; do random+full
    rec(t0, 2, [&](const T& t) {
      static long cnt = 0;
      if (n >= 10 && (cnt++ % 97)) return;
      reps.emplace(shape(t, n), t);
    });
  }
  fprintf(stderr, "shapes %zu\n", reps.size());
  int N = 1 << (n - 1), K = n / 2;
  vector<vector<uint8_t>> tl;
  vector<T> rt;
  for (auto& p : reps) {
    vector<uint8_t> o;
    lens(p.second, n, o);
    tl.push_back(o);
    rt.push_back(p.second);
  }
  map<vector<int>, array<string, 2>> seen;
  vector<uint8_t> s;
  rec(t0, 2, [&](const T& S) {
    lens(S, n, s);
    for (size_t a = 0; a < tl.size(); a++) {
      int D[16] = {0};
      for (int x = 0; x < N; x++) D[tl[a][x]] += s[x];
      int C[16] = {0};
      for (int x = 0; x < N; x++) C[tl[a][x]]++;
      vector<int> h;
      int acc = 0;
      bool nz = false;
      for (int k = 1; k <= K; k++) {
        acc += D[k] - k * C[k];
        h.push_back(acc);
        nz |= acc != 0;
      }  // Delta over half cube = z(1-z)R
      if (!nz) continue;
      h.pop_back();  // last is 0
      if (!seen.count(h)) seen[h] = {nw(rt[a], rt[a].root, n), nw(S, S.root, n)};
    }
  });
  for (auto& p : seen) {
    for (int q : p.first) printf("%d ", q);
    printf("| %s %s\n", p.second[0].c_str(), p.second[1].c_str());
  }
}
