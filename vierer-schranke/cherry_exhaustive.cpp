// L = Delta(T,S) - 1/2[Delta(T-i,S-i)+Delta(T-j,S-j)] - 2z Delta(T-ij,S-ij) for cherry ij of T; report sign of
// [z^k](1+2z)^a L by rho=n+2a-3k
#include <bits/stdc++.h>
using namespace std;
int n, N;
mt19937_64 rg(5);
struct T {
  vector<array<int, 2>> c;
  int root;
};
string nw(const T& t, int v) { return v < n ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
vector<vector<uint8_t>> st;
void f(const T& t, int v, uint8_t* r) {
  auto& s = st[v];
  if (v < n) return;
  f(t, t.c[v][0], r);
  f(t, t.c[v][1], r);
  auto* a = st[t.c[v][0]].data();
  auto* b = st[t.c[v][1]].data();
  auto* q = s.data();
  for (int x = 0; x < N; x++) {
    uint8_t i = a[x] & b[x], z = i == 0;
    r[x] += z;
    q[x] = i | ((a[x] | b[x]) & (uint8_t)-z);
  }
}
void len(const T& t, vector<uint8_t>& o) {
  o.assign(N, 0);
  f(t, t.root, o.data());
  auto* q = st[t.root].data();
  for (int x = 0; x < N; x++) o[x] += !(q[x] & 1);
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
int main(int c, char** v) {
  n = atoi(v[1]);
  double pr = atof(v[2]);
  N = 1 << (n - 1);
  st.assign(2 * n, vector<uint8_t>(N));
  for (int l = 0; l < n; l++)
    for (int x = 0; x < N; x++) st[l][x] = l == 0 ? 1 : (x >> (l - 1) & 1) ? 2 : 1;
  map<string, T> reps;
  T t0;
  t0.c.assign(2 * n - 1, {-1, -1});
  t0.root = 1;
  for (int i = 0; i < 20000; i++) {
    T t = rnd();
    reps.emplace(shape(t), t);
  }
  map<int, array<long, 3>> stat;
  map<int, array<long, 3>> statany;
  map<int, string> ex;
  vector<uint8_t> a, b;
  struct R {
    T t;
    vector<uint8_t> l;
    vector<array<int, 2>> ch;
  };
  vector<R> rs;
  for (auto& p : reps) {
    R r;
    r.t = p.second;
    len(r.t, r.l);
    for (int x = n; x < 2 * n - 2; x++) {
      int i = r.t.c[x][0], j = r.t.c[x][1];
      if (i < n && j < n) r.ch.push_back({i, j});
    }
    rs.push_back(r);
  }
  rec(t0, 2, [&](const T& S) {
    if (pr < 1 && (rg() >> 11) * 0x1p-53 > pr) return;
    len(S, b);
    for (auto& r : rs) {
      auto& t = r.l;
      long D[16] = {};
      bool nz = 0;
      for (int x = 0; x < N; x++) {
        int d = (int)b[x] - t[x];
        D[t[x]] += d;
        nz |= d != 0;
      }
      if (!nz) continue;
      map<int, int> okany;
      for (auto& ch : r.ch) {
        int I = 1 << (ch[0] - 1), J = 1 << (ch[1] - 1);
        long L[17] = {};
        for (int k = 0; k < 16; k++) L[k] = 4 * D[k];
        for (int x = 0; x < N; x++) {
          if (!(x & I)) {
            int m = min(t[x], t[x | I]);
            L[m] -= 2 * (min(b[x], b[x | I]) - m);
          }
          if (!(x & J)) {
            int m = min(t[x], t[x | J]);
            L[m] -= 2 * (min(b[x], b[x | J]) - m);
          }
          if (!(x & I) && !(x & J)) {
            int m = min(min(t[x], t[x | I]), min(t[x | J], t[x | I | J]));
            int s = min(min(b[x], b[x | I]), min(b[x | J], b[x | I | J]));
            L[m + 1] -= 8 * (s - m);
          }
        }
        for (int aa = 0; aa <= 12; aa++) {
          double A = 1;
          vector<double> co(17);
          for (int e = 0; e <= aa; e++) {
            co[e] = A;
            A = A * (aa - e) / (e + 1) * 2;
          }
          for (int k = 1; k <= 8; k++) {
            double w = 0;
            for (int e = 0; e <= aa && e <= k; e++) w += co[e] * L[k - e];
            int rho = n + 2 * aa - 3 * k;
            if (rho < -2 || rho > 8) continue;
            stat[rho][w < -1e-6 ? 0 : w > 1e-6 ? 2 : 1]++;
            if (w < -1e-6 && !ex.count(rho))
              ex[rho] = nw(r.t, r.t.root) + " " + nw(S, S.root) + " cherry " + to_string(ch[0]) + "," +
                        to_string(ch[1]) + " k" + to_string(k) + " L=" + to_string(w / 4);
          }
        }
      }
    }
  });
  for (auto& p : stat)
    printf("n%d rho %d: neg %ld zero %ld pos %ld  %s\n", n, p.first, p.second[0], p.second[1], p.second[2],
           ex[p.first].c_str());
}
