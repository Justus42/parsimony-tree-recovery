// beta(T;k,a)= min_S A(T,S;k,a) / sum_e A(NNI_e;k,a) * P_e[S|abcd != T|abcd], leaf distribution mode: 0 uniform, 1
// harmonic (1/2 per branching) exhaustive over S (n<=10) or sampled
#include <bits/stdc++.h>
using namespace std;
int n, N;
mt19937_64 rg(7);
struct T {
  vector<array<int, 2>> c;
  int root;
};
string nw(const T& t, int v) { return v < n ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
vector<vector<uint8_t>> st;
void f(const T& t, int v, vector<uint8_t>& o) {
  auto& s = st[v];
  s.resize(N);
  if (v < n) {
    for (int x = 0; x < N; x++) s[x] = (x >> (v - 1) & 1) ? 2 : 1;
    return;
  }
  f(t, t.c[v][0], o);
  f(t, t.c[v][1], o);
  auto* a = st[t.c[v][0]].data();
  auto* b = st[t.c[v][1]].data();
  auto* r = o.data();
  auto* q = s.data();
  for (int x = 0; x < N; x++) {
    uint8_t i = a[x] & b[x], z = i == 0;
    r[x] += z;
    q[x] = i | ((a[x] | b[x]) & (uint8_t)-z);
  }
}
void len(const T& t, vector<uint8_t>& o) {
  o.assign(N, 0);
  f(t, t.root, o);
  auto* q = st[t.root].data();
  for (int x = 0; x < N; x++) o[x] += !(q[x] & 1);
}
int cl(const T& t, int v, vector<int>& m) { return m[v] = v < n ? 1 << v : cl(t, t.c[v][0], m) | cl(t, t.c[v][1], m); }
// quartet topology index 0: ab|cd,1: ac|bd,2: ad|bc for leaves by clades
struct Q4 {
  int a, b, c, d;
  double w;
};  // T topology ab|cd
string shape(const T& t) {
  vector<vector<int>> adj(2 * n);
  function<void(int)> g = [&](int v) {
    if (v < n) return;
    for (int c : t.c[v]) {
      adj[v].push_back(c);
      adj[c].push_back(v);
      g(c);
    }
  };
  g(t.root);
  adj[0].push_back(t.root);
  adj[t.root].push_back(0);
  function<string(int, int)> h = [&](int v, int p) {
    vector<string> c;
    for (int w : adj[v])
      if (w != p) c.push_back(h(w, v));
    if (c.empty()) return string("x");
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
void rec(const T& t, int k, const function<void(const T&)>& cb) {
  if (k == n) {
    cb(t);
    return;
  }
  int id = n + k - 2;
  vector<int> nd;
  function<void(int)> g = [&](int x) {
    nd.push_back(x);
    if (x >= n) {
      g(t.c[x][0]);
      g(t.c[x][1]);
    }
  };
  g(t.root);
  for (int x : nd) {
    T u = t;
    u.c[id] = {x, k};
    if (x == u.root)
      u.root = id;
    else
      for (int y = n; y < id; y++)
        for (int& z : u.c[y])
          if (z == x) {
            z = id;
            goto d;
          }
  d:
    rec(u, k + 1, cb);
  }
}
T rnd() {
  T t;
  t.c.assign(2 * n - 1, {-1, -1});
  t.root = 1;
  vector<int> nd = {1};
  for (int k = 2; k < n; k++) {
    int id = n + k - 2;
    int x = nd[rg() % nd.size()];
    t.c[id] = {x, k};
    if (x == t.root)
      t.root = id;
    else
      for (int y = n; y < id; y++)
        for (int& z : t.c[y])
          if (z == x) {
            z = id;
            goto d;
          }
  d:
    nd.push_back(id);
    nd.push_back(k);
  }
  return t;
}
int main(int c, char** v) {
  n = atoi(v[1]);
  int mode = atoi(v[2]);
  double pr = atof(v[3]);
  int part = atoi(v[4]), parts = atoi(v[5]);
  N = 1 << (n - 1);
  st.resize(2 * n);
  map<string, T> reps;
  T t0;
  t0.c.assign(2 * n - 1, {-1, -1});
  t0.root = 1;
  for (int i = 0; i < (n < 11 ? 20000 : 4000); i++) {
    T t = rnd();
    reps.emplace(shape(t), t);
  }
  vector<T> ts;
  for (auto& p : reps) ts.push_back(p.second);
  int nt = ts.size();
  const int KM = 6;
  vector<int> as(KM + 1);
  for (int k = 1; k <= KM; k++) as[k] = max(0, (3 * k + 3 - n + 1) >> 1);  // ceil
  auto wt = [&](int k, int t) -> double {
    int e = k - t, a = as[k];
    if (e < 0 || e > a) return 0;
    double r = 1;
    for (int i = 0; i < e; i++) r = r * (a - i) / (i + 1) * 2;
    return r;
  };
  struct Info {
    vector<uint8_t> t;
    vector<vector<Q4>> q;
    vector<array<double, 7>> ne;
  };
  vector<Info> inf(nt);
  for (int i = 0; i < nt; i++) {
    auto& I = inf[i];
    const T& t = ts[i];
    len(t, I.t);
    // each internal edge: node v>=n, v!=root ; also root itself has edge to leaf 0 (pendant). children A,B ; sibling C
    // ; rest D (parent side)
    vector<vector<pair<int, double>>> dn(2 * n), up(2 * n);
    function<void(int)> g = [&](int x) {
      if (x < n) {
        dn[x] = {{x, 1.}};
        return;
      }
      for (int k : t.c[x]) {
        g(k);
        for (auto p : dn[k]) dn[x].push_back({p.first, p.second / 2});
      }
    };
    g(t.root);
    up[t.root] = {{0, 1.}};
    function<void(int)> h = [&](int x) {
      if (x < n) return;
      for (int k = 0; k < 2; k++) {
        int y = t.c[x][k], s = t.c[x][1 - k];
        for (auto p : up[x]) up[y].push_back({p.first, p.second / 2});
        for (auto p : dn[s]) up[y].push_back({p.first, p.second / 2});
        h(y);
      }
    };
    h(t.root);
    auto nrm = [&](vector<pair<int, double>> u) {
      if (mode == 0)
        for (auto& p : u) p.second = 1. / u.size();
      return u;
    };
    for (int x = n; x < 2 * n - 2; x++) {
      int y = x;
      for (int k = 0; k < 2; k++) {
        int e = t.c[y][k], sb = t.c[y][1 - k];
        if (e < n) continue;
        auto A = nrm(dn[t.c[e][0]]), B = nrm(dn[t.c[e][1]]), C = nrm(dn[sb]), D = nrm(up[y]);
        vector<Q4> q;
        for (auto& a : A)
          for (auto& b : B)
            for (auto& c : C)
              for (auto& d : D)
                q.push_back({a.first, b.first, c.first, d.first, a.second * b.second * c.second * d.second});
        T s = t;
        s.c[y][1 - k] = t.c[e][0];
        s.c[e][0] = sb;
        vector<uint8_t> o;
        len(s, o);
        array<double, 7> w{};
        for (int z = 0; z < N; z++)
          for (int kk = 1; kk <= KM; kk++) w[kk] += wt(kk, I.t[z]) * ((int)o[z] - I.t[z]);
        I.q.push_back(q);
        I.ne.push_back(w);
      }
    }
  }
  vector<array<double, 7>> best(nt);
  vector<array<string, 7>> arg(nt);
  for (auto& b : best) b.fill(1e9);
  long cnt = 0;
  vector<uint8_t> s;
  vector<int> m(2 * n);
  rec(t0, 2, [&](const T& S) {
    cnt++;
    if (cnt % parts != part) return;
    if (pr < 1 && (rg() >> 11) * 0x1p-53 > pr) return;
    len(S, s);
    cl(S, S.root, m);
    // pair lca clade sizes for quartet resolution: use clade masks
    static int lca[16][16];
    for (int x = n; x < 2 * n - 2; x++) {
      int A = m[S.c[x][0]], B = m[S.c[x][1]];
      for (int i = A; i; i &= i - 1)
        for (int j = B; j; j &= j - 1) {
          int a = __builtin_ctz(i), b = __builtin_ctz(j);
          lca[a][b] = lca[b][a] = __builtin_popcount(m[x]);
        }
    }
    for (int i = 0; i < n; i++) lca[0][i] = lca[i][0] = 99;
    for (int i = 0; i < nt; i++) {
      auto& I = inf[i];
      int D[20][24] = {};
      long dd[16] = {};
      for (int x = 0; x < N; x++) dd[I.t[x]] += (int)s[x] - I.t[x];
      vector<double> pe(I.q.size());
      bool any = 0;
      for (size_t e = 0; e < I.q.size(); e++) {
        double p = 0;
        for (auto& q : I.q[e]) {
          int x1 = min(lca[q.a][q.b], lca[q.c][q.d]);
          int y1 = min(min(lca[q.a][q.c], lca[q.b][q.d]), min(lca[q.a][q.d], lca[q.b][q.c]));
          if (!(x1 < y1)) p += q.w;
        }
        pe[e] = p;
        any |= p > 0;
      }
      if (!any) continue;
      for (int k = 1; k <= KM; k++) {
        double num = 0, den = 0;
        for (int t = 1; t <= k && t <= n / 2; t++) num += wt(k, t) * dd[t];
        for (size_t e = 0; e < pe.size(); e++) den += I.ne[e][k] * pe[e];
        if (den <= 1e-9) continue;
        double r = num / den;
        if (r < best[i][k] - 1e-12) {
          best[i][k] = r;
          arg[i][k] = nw(S, S.root);
        }
      }
    }
  });
  for (int i = 0; i < nt; i++) {
    printf("%s", nw(ts[i], ts[i].root).c_str());
    for (int k = 1; k <= KM; k++) printf(" k%da%d:%.4f", k, as[k], best[i][k]);
    printf(" | %s\n", arg[i][3].c_str());
  }
}
