// J* for one n: every shape of T, all S, every cherry (also inside common blocks), exact integers, k <= kmax, smallest a.
// usage: exhaustive n part parts kmax [c]     range n + 2a >= 3k + c, default c = 3; c < 3 is the control outside the range
#include "trees.h"
#include <unordered_map>
typedef long long ll;
typedef __int128 LL;
int n, K;
int main(int ac, char** av) {
  n = atoi(av[1]);
  int part = atoi(av[2]), parts = atoi(av[3]);
  int kmax = atoi(av[4]);
  int shift = ac > 5 ? atoi(av[5]) : 3;
  // enumerate S by insertion; need Delta for T'',S'' : table keyed by norm string of S'' for each cherry of T
  vector<Tree> shapes;
  {
    map<string, int> seen;
    mt19937 g(5);
    size_t want = n == 7 ? 2 : n == 8 ? 4 : n == 9 ? 6 : n == 10 ? 11 : n == 11 ? 18 : 37;
    while (shapes.size() < want) {
      Tree t = randtree(n, g);
      vector<vector<int>> a(3 * n);
      for (int v = n; v < 2 * n - 2; v++)
        for (int c : {t.L[v], t.R[v]}) {
          a[v].push_back(c);
          a[c].push_back(v);
        }
      a[0].push_back(t.root);
      a[t.root].push_back(0);
      function<string(int, int)> f = [&](int v, int p) {
        vector<string> s;
        for (int w : a[v])
          if (w != p) s.push_back(f(w, v));
        if (s.empty()) return string("x");
        sort(s.begin(), s.end());
        string r = "(";
        for (auto& x : s) r += x;
        return r + ")";
      };
      string b;
      for (int v = n; v < 2 * n - 2; v++) {
        string s = f(v, -1);
        if (b.empty() || s < b) b = s;
      }
      if (!seen[b]++) shapes.push_back(t);
    }
  }
  function<void(int, int, function<void(const Tree&)>)> en = [&](int m, int, function<void(const Tree&)> fn) {
    function<void(Tree&, int, int)> rec = [&](Tree& t, int l, int c) {
      if (l == m) {
        fn(t);
        return;
      }
      vector<int> nd;
      for (int v = 1; v < l; v++) nd.push_back(v);
      for (int v = m; v < c; v++) nd.push_back(v);
      for (int v : nd) {
        Tree s = t;
        int k = c;
        s.L[k] = v;
        s.R[k] = l;
        if (s.root == v)
          s.root = k;
        else
          for (int w = m; w < c; w++) {
            if (s.L[w] == v) {
              s.L[w] = k;
              break;
            }
            if (s.R[w] == v) {
              s.R[w] = k;
              break;
            }
          }
        rec(s, l + 1, c + 1);
      }
    };
    Tree t;
    t.n = m;
    t.root = 1;
    rec(t, 2, m);
  };
  ll tot = 0, viol = 0, eq = 0, neq = 0;
  vector<double> mr(kmax + 1, 1e300);
  string w;
  for (size_t si = 0; si < shapes.size(); si++) {
    if ((int)si % parts != part) continue;
    Tree T = shapes[si];
    auto ch = cherries(T);
    struct Tab {
      int i, j;
      unordered_map<string, vector<ll>> m;
      Tree T2;
    };
    vector<Tab> tb;
    Eng e2;
    // one representative cherry per pair, all cherries
    for (auto& c : ch) {
      Tab b{c.i, c.j, {}, removeL(T, {c.i, c.j})};
      int m = n - 2;
      en(m, 0, [&](const Tree& S) {
        vector<double> d;
        if (m < 4)
          d.assign(m / 2 + 1, 0);
        else {
          e2.n = m;
          e2.D(b.T2, S, d);
        }
        b.m[norm(S)] = vector<ll>(d.begin(), d.end());
      });
      tb.push_back(move(b));
    }
    Eng e1;
    string ts = norm(T);
    en(n, 0, [&](const Tree& S) {
      if (norm(S) == ts) return;
      tot++;
      vector<double> d;
      e1.n = n;
      e1.D(T, S, d);
      for (auto& b : tb) {
        auto& d2 = b.m.at(norm(removeL(S, {b.i, b.j})));
        bool z = true;
        for (ll x : d2)
          if (x) z = false;
        vector<ll> G(max(d.size(), d2.size() + 1) + 1, 0);
        for (size_t k = 0; k < d.size(); k++) G[k] += (ll)d[k];
        for (size_t k = 0; k < d2.size(); k++) {
          G[k] -= d2[k];
          G[k + 1] -= 2 * d2[k];
        }
        neq++;
        for (int k = 1; k <= kmax; k++) {
          int a = max(0, (3 * k + shift - n + 1) / 2);
          LL s = 0, c = 1;
          for (int i = 0; i <= k; i++) {
            if (k - i < (int)G.size()) s += c * G[k - i];
            c = c * 2 * (a - i) / (i + 1);
          }
          if (s < 0) {
            viol++;
            if (viol < 5)
              printf("VIOL k=%d a=%d T=%s S=%s cherry %d %d val %lld\n", k, a, ts.c_str(), norm(S).c_str(), b.i, b.j, (ll)s);
          }
          if (s == 0 && !z) eq++;
        }
      }
    });
  }
  printf("n=%d part %d pairs %lld pair-cherries %lld kmax %d range n+2a>=3k+%d violations %lld zeros %lld\n", n, part, tot,
         neq, kmax, shift, viol, eq);
}
