#pragma once
// Shared helpers: unrooted binary trees with leaves 0..n-1 (n <= 21), rooted at leaf 0; bit-sliced Fitch pass over all
// 2^(n-1) colourings with a fixed colour at leaf 0; Eng::D(T,S)[k] = D_k = sum over all colourings with l(x,T)=k of
// l(x,S)-k.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
typedef complex<double> C;
const int MX = 22;
struct Tree {  // unrooted via root at leaf 0 edge; leaves labelled 0..n-1, internal n..
  int n;
  int L[2 * MX], R[2 * MX], root;
};
typedef vector<U> V;
struct Eng {
  int n, W;
  vector<V> lp;
  vector<V> P, M, Cc;
  void init(int n_) {
    n = n_;
    W = max(1, (1 << (n - 1)) / 64);
    lp.assign(n, V(W, 0));
    static const U pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                             0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
    for (int v = 0; v < n; v++)
      for (int i = 0; i < W; i++) lp[v][i] = v == 0 ? ~0ull : v <= 6 ? pat[v - 1] : ((i >> (v - 7)) & 1 ? ~0ull : 0);
    P.assign(2 * n, V(W));
    M = P;
    Cc = P;
  }
  // counts bit-sliced
  void run(const Tree& t, vector<const U*>& conf) {
    conf.clear();
    rec(t, t.root, conf);
    U* p = P[t.root].data();
    (void)p;
    const U *pp, *mm;
    get(t, t.root, pp, mm);
    U* c = Cc[0].data();
    for (int i = 0; i < W; i++) c[i] = (pp[i] & ~lp[0][i]) | (mm[i] & lp[0][i]);
    conf.push_back(c);
  }
  V nt[MX];
  void get(const Tree& t, int v, const U*& p, const U*& m) {
    if (v < n) {
      if (nt[v].size() != (size_t)W) {
        nt[v].resize(W);
        for (int i = 0; i < W; i++) nt[v][i] = ~lp[v][i];
      }
      p = lp[v].data();
      m = nt[v].data();
    } else {
      p = P[v].data();
      m = M[v].data();
    }
  }
  void rec(const Tree& t, int v, vector<const U*>& conf) {
    if (v < n) return;
    rec(t, t.L[v], conf);
    rec(t, t.R[v], conf);
    const U *p1, *m1, *p2, *m2;
    get(t, t.L[v], p1, m1);
    get(t, t.R[v], p2, m2);
    U *c = Cc[v].data(), *p = P[v].data(), *m = M[v].data();
    for (int i = 0; i < W; i++) {
      c[i] = (p1[i] & m2[i]) | (m1[i] & p2[i]);
      p[i] = (p1[i] | p2[i]) & ~c[i];
      m[i] = (m1[i] | m2[i]) & ~c[i];
    }
    conf.push_back(c);
  }
  // D_k : sum_{t=k}(s-t)
  vector<V> pl;
  void D(const Tree& T, const Tree& S, vector<double>& d) {
    if ((int)lp.size() != n) init(n);
    U tail = n - 1 < 6 ? ((1ull << (1 << (n - 1))) - 1) : ~0ull;
    vector<const U*> cf;
    run(T, cf);
    int B = 0;
    while ((1 << B) <= n / 2) B++;
    pl.assign(B, V(W, 0));
    for (auto c : cf)
      for (int i = 0; i < W; i++) {
        U a = c[i];
        for (int b = 0; b < B && a; b++) {
          U x = pl[b][i] & a;
          pl[b][i] ^= a;
          a = x;
        }
      }
    int K = n / 2;
    d.assign(K + 1, 0);
    vector<double> cnt(K + 1, 0);
    vector<V> mk(K + 1, V(W));
    for (int k = 0; k <= K; k++)
      for (int i = 0; i < W; i++) {
        U a = tail;
        for (int b = 0; b < B; b++) a &= (k >> b) & 1 ? pl[b][i] : ~pl[b][i];
        mk[k][i] = a;
        cnt[k] += __builtin_popcountll(a);
      }
    run(S, cf);
    for (int k = 0; k <= K; k++) {
      double s = 0;
      for (auto c : cf) {
        long q = 0;
        for (int i = 0; i < W; i++) q += __builtin_popcountll(c[i] & mk[k][i]);
        s += q;
      }
      d[k] = 2 * (s - k * cnt[k]);
    }
  }
};
struct Ev {
  map<int, Eng> e;
  vector<double> D(const Tree& T, const Tree& S) {
    auto& x = e[T.n];
    x.n = T.n;
    vector<double> d;
    if (T.n < 4) return vector<double>(T.n / 2 + 1, 0.);
    x.D(T, S, d);
    return d;
  }
};
inline C uphi(double f) { return sqrt(1 + 2 * cos(2 * f)) * C(cos(f), sin(f)); }
inline C Fphi(const vector<double>& D, int n, double f) {
  C u = uphi(f), z = (u * u - 1.) / 2., s = 0, p = 1;
  for (size_t k = 1; k < D.size(); k++) {
    s += D[k] * p;
    p *= z;
  }
  return s / (2. * (1. - z)) * pow(u, 8 - n);
}
inline double wphi(double f) { return cos(f) * pow(1 + 2 * cos(2 * f), -1.5); }
// adjacency form
struct G {
  int n;
  vector<vector<int>> a;
};
inline Tree fromstr(const string& s, int n) {  // "(..,..)" with leaves incl. 0 anywhere -> reroot at 0
  G g;
  g.n = n;
  g.a.resize(2 * n + 2);
  int nx = n;
  size_t p = 0;
  function<int()> rd = [&]() -> int {
    if (s[p] == '(') {
      p++;
      int l = rd();
      p++;
      int r = rd();
      p++;
      int v = nx++;
      g.a[v].push_back(l);
      g.a[l].push_back(v);
      g.a[v].push_back(r);
      g.a[r].push_back(v);
      return v;
    }
    int x = 0;
    while (p < s.size() && isdigit(s[p])) x = 10 * x + s[p++] - '0';
    return x;
  };
  int r = rd();
  // suppress root r
  if (g.a[r].size() == 2) {
    int x = g.a[r][0], y = g.a[r][1];
    for (int& k : g.a[x])
      if (k == r) k = y;
    for (int& k : g.a[y])
      if (k == r) k = x;
    g.a[r].clear();
  }
  Tree t;
  t.n = n;
  int c = n;
  function<int(int, int)> bl = [&](int v, int par) -> int {
    if (v < n && v != 0) return v;
    vector<int> ch;
    for (int w : g.a[v])
      if (w != par) ch.push_back(bl(w, v));
    int k = c++;
    t.L[k] = ch[0];
    t.R[k] = ch[1];
    return k;
  };
  t.root = bl(g.a[0][0], 0);
  return t;
}
inline string str(const Tree& t, int v) {
  return v < t.n ? to_string(v) : "(" + str(t, t.L[v]) + "," + str(t, t.R[v]) + ")";
}
inline string str(const Tree& t) { return "(0," + str(t, t.root) + ")"; }
// remove leaf set
inline Tree removeL(const Tree& t, const vector<int>& X) {
  vector<int> mp(t.n, -1);
  int c = 0;
  for (int v = 0; v < t.n; v++)
    if (find(X.begin(), X.end(), v) == X.end()) mp[v] = c++;
  function<string(int)> f = [&](int v) -> string {
    if (v < t.n) return mp[v] < 0 ? "" : to_string(mp[v]);
    string a = f(t.L[v]), b = f(t.R[v]);
    if (a.empty()) return b;
    if (b.empty()) return a;
    return "(" + a + "," + b + ")";
  };
  string r = f(t.root);
  if (mp[0] >= 0) r = "(" + to_string(mp[0]) + "," + r + ")";
  return fromstr(r, c);
}
struct End {
  int i, j, l;
};  // l=-1 if cherry is no end
inline vector<End> cherries(const Tree& t) {
  int n = t.n;
  vector<vector<int>> a(3 * n);
  for (int v = n; v < 2 * n - 2; v++) {
    for (int c : {t.L[v], t.R[v]}) {
      a[v].push_back(c);
      a[c].push_back(v);
    }
  }
  a[0].push_back(t.root);
  a[t.root].push_back(0);
  vector<End> r;
  for (int v = n; v < 2 * n - 2; v++) {
    vector<int> lf;
    int o = -1;
    for (int w : a[v])
      if (w < n)
        lf.push_back(w);
      else
        o = w;
    if (lf.size() == 2) {
      End e{min(lf[0], lf[1]), max(lf[0], lf[1]), -1};
      int b = 1e9;
      for (int w : a[o])
        if (w != v) {
          if (w < n)
            b = min(b, w);
          else {
            int q = 0, mi = 1e9;
            for (int y : a[w])
              if (y < n) {
                q++;
                mi = min(mi, y);
              }
            if (q >= 2) b = min(b, mi + 1000);
          }
        }
      if (b < 1e9) e.l = b % 1000;
      r.push_back(e);
    }
  }
  return r;
}
inline string norm(const Tree& t) {
  function<pair<int, string>(int)> f = [&](int v) -> pair<int, string> {
    if (v < t.n) return {v, to_string(v)};
    auto a = f(t.L[v]), b = f(t.R[v]);
    if (b.first < a.first) swap(a, b);
    return {a.first, "(" + a.second + "," + b.second + ")"};
  };
  return f(t.root).second;
}
inline Tree randtree(int n, mt19937& g) {
  Tree t;
  t.n = n;
  t.root = 1;
  int c = n;
  vector<int> nd = {1};
  for (int l = 2; l < n; l++) {
    int v = nd[g() % nd.size()];
    int k = c++;
    t.L[k] = v;
    t.R[k] = l;
    if (t.root == v)
      t.root = k;
    else
      for (int w = n; w < k; w++) {
        if (t.L[w] == v) {
          t.L[w] = k;
          break;
        }
        if (t.R[w] == v) {
          t.R[w] = k;
          break;
        }
      }
    nd.push_back(k);
    nd.push_back(l);
  }
  return t;
}
inline Tree spr(const Tree& t0, mt19937& g) {  // random subtree prune (rooted side) & regraft
  for (;;) {
    Tree t = t0;
    int n = t.n;
    int v = n + g() % (n - 2);
    bool side = g() & 1;
    int s = side ? t.L[v] : t.R[v], o = side ? t.R[v] : t.L[v];  // prune s, node v free
    if (t.root == v)
      t.root = o;
    else
      for (int w = n; w < 2 * n - 2; w++) {
        if (w == v) continue;
        if (t.L[w] == v) {
          t.L[w] = o;
          break;
        }
        if (t.R[w] == v) {
          t.R[w] = o;
          break;
        }
      }
    vector<int> st = {t.root}, nd;
    while (!st.empty()) {
      int x = st.back();
      st.pop_back();
      nd.push_back(x);
      if (x >= n) {
        st.push_back(t.L[x]);
        st.push_back(t.R[x]);
      }
    }
    int x = nd[g() % nd.size()];
    t.L[v] = x;
    t.R[v] = s;
    if (t.root == x)
      t.root = v;
    else
      for (int w = n; w < 2 * n - 2; w++) {
        if (w == v) continue;
        if (t.L[w] == x) {
          t.L[w] = v;
          break;
        }
        if (t.R[w] == x) {
          t.R[w] = v;
          break;
        }
      }
    return t;
  }
}
inline void dirsub(const Tree& t, set<string>& out, vector<array<string, 2>>* nb = nullptr, vector<End>* ends = nullptr) {
  int n = t.n;
  vector<vector<int>> a(3 * n);
  for (int v = n; v < 2 * n - 2; v++)
    for (int c : {t.L[v], t.R[v]}) {
      a[v].push_back(c);
      a[c].push_back(v);
    }
  a[0].push_back(t.root);
  a[t.root].push_back(0);
  map<pair<int, int>, pair<int, string>> mm;
  function<pair<int, string>(int, int)> f = [&](int v, int par) -> pair<int, string> {
    if (v < n) return {v, to_string(v)};
    auto it = mm.find({v, par});
    if (it != mm.end()) return it->second;
    vector<pair<int, string>> c;
    for (int w : a[v])
      if (w != par) c.push_back(f(w, v));
    sort(c.begin(), c.end());
    pair<int, string> r{c[0].first, "(" + c[0].second + "," + c[1].second + ")"};
    mm[{v, par}] = r;
    return r;
  };
  for (int v = n; v < 2 * n - 2; v++)
    for (int w : a[v]) out.insert(f(v, w).second);
  if (ends) {
    for (int v = n; v < 2 * n - 2; v++) {
      vector<int> lf;
      int o = -1;
      for (int w : a[v])
        if (w < n)
          lf.push_back(w);
        else
          o = w;
      if (lf.size() != 2) continue;
      ends->push_back({min(lf[0], lf[1]), max(lf[0], lf[1]), -1});
      array<string, 2> s;
      int q = 0;
      for (int w : a[o])
        if (w != v) s[q++] = f(o, w).second;
      nb->push_back(s);
    }
  }
}
// cherries of T not contained in a common rooted block with >=3 leaves
inline vector<End> freech(const Tree& T, const Tree& S) {
  set<string> a, b;
  vector<array<string, 2>> nb;
  vector<End> e, r;
  dirsub(T, a, &nb, &e);
  dirsub(S, b);
  for (size_t i = 0; i < e.size(); i++)
    if (!b.count(nb[i][0]) && !b.count(nb[i][1])) r.push_back(e[i]);
  return r;
}
