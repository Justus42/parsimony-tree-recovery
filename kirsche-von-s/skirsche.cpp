// Idea Q: cherry step with a cherry of S (not of T). Exact integers.
// For every shape of T, all S != T, every cherry {i,j} of S:
//   G = Delta(T,S) - (1+2z) Delta(T-ij, S-ij);  check [z^k](1+2z)^a G >= 0 for n+2a >= 3k+c, a = amin..amin+extra
// usage: skirsche n kmax [c] [extra] [onlyNotInT]
#include "../jede-kirsche/trees.h"
typedef long long ll;
typedef __int128 LL;
int main(int ac, char** av) {
  int n = atoi(av[1]), kmax = atoi(av[2]);
  int shift = ac > 3 ? atoi(av[3]) : 3, extra = ac > 4 ? atoi(av[4]) : 3, onlyNot = ac > 5 ? atoi(av[5]) : 1, useT = ac > 6 ? atoi(av[6]) : 0;  // useT: cherries of T (not in S) instead, for comparison
  vector<Tree> shapes;
  {
    map<string, int> seen;
    mt19937 g(5);
    size_t want = n == 5 ? 1 : n == 6 ? 2 : n == 7 ? 2 : n == 8 ? 4 : n == 9 ? 6 : n == 10 ? 11 : n == 11 ? 18 : 37;
    while (shapes.size() < want) {
      Tree t = randtree(n, g);
      vector<vector<int>> a(3 * n);
      for (int v = n; v < 2 * n - 2; v++)
        for (int c : {t.L[v], t.R[v]}) { a[v].push_back(c); a[c].push_back(v); }
      a[0].push_back(t.root); a[t.root].push_back(0);
      function<string(int, int)> f = [&](int v, int p) {
        vector<string> s;
        for (int w : a[v]) if (w != p) s.push_back(f(w, v));
        if (s.empty()) return string("x");
        sort(s.begin(), s.end());
        string r = "(";
        for (auto& x : s) r += x;
        return r + ")";
      };
      string b;
      for (int v = n; v < 2 * n - 2; v++) { string s = f(v, -1); if (b.empty() || s < b) b = s; }
      if (!seen[b]++) shapes.push_back(t);
    }
  }
  function<void(int, function<void(const Tree&)>)> en = [&](int m, function<void(const Tree&)> fn) {
    function<void(Tree&, int, int)> rec = [&](Tree& t, int l, int c) {
      if (l == m) { fn(t); return; }
      vector<int> nd;
      for (int v = 1; v < l; v++) nd.push_back(v);
      for (int v = m; v < c; v++) nd.push_back(v);
      for (int v : nd) {
        Tree s = t; int k = c; s.L[k] = v; s.R[k] = l;
        if (s.root == v) s.root = k;
        else for (int w = m; w < c; w++) { if (s.L[w] == v) { s.L[w] = k; break; } if (s.R[w] == v) { s.R[w] = k; break; } }
        rec(s, l + 1, c + 1);
      }
    };
    Tree t; t.n = m; t.root = 1; rec(t, 2, m);
  };
  ll tot = 0, viol = 0, checked = 0, nocand = 0;
  Eng e1, e2;
  map<int, ll> violk;
  for (auto& T : shapes) {
    string ts = norm(T);
    set<pair<int,int>> tch;
    for (auto& c : cherries(T)) tch.insert({c.i, c.j});
    set<pair<int,int>> sch0;
    en(n, [&](const Tree& S) {
      if (norm(S) == ts) return;
      tot++;
      vector<double> d;
      e1.n = n; e1.D(T, S, d);
      bool any = false;
      set<pair<int,int>> sch; for (auto& c : cherries(S)) sch.insert({c.i, c.j});
      for (auto& c : cherries(useT ? T : S)) {
        if (onlyNot && (useT ? sch : tch).count({c.i, c.j})) continue;
        Tree T2 = removeL(T, {c.i, c.j}), S2 = removeL(S, {c.i, c.j});
        vector<double> d2;
        if (n - 2 < 4) d2.assign((n - 2) / 2 + 1, 0);
        else { e2.n = n - 2; e2.D(T2, S2, d2); }
        vector<ll> G(max(d.size(), d2.size() + 1) + 1, 0);
        for (size_t k = 0; k < d.size(); k++) G[k] += (ll)d[k];
        for (size_t k = 0; k < d2.size(); k++) { G[k] -= (ll)d2[k]; G[k + 1] -= 2 * (ll)d2[k]; }
        checked++;
        bool ok = true;
        for (int k = 1; k <= kmax; k++) {
          int a0 = max(0, (3 * k + shift - n + 1) / 2);
          for (int a = a0; a <= a0 + extra; a++) {
            LL s = 0, cc = 1;
            for (int i = 0; i <= k; i++) {
              if (k - i < (int)G.size()) s += cc * G[k - i];
              cc = cc * 2 * (a - i) / (i + 1);
            }
            if (s < 0) {
              ok = false; viol++; violk[k]++;
              if (viol < 6) printf("VIOL k=%d a=%d T=%s S=%s Scherry %d %d val %lld\n", k, a, ts.c_str(), norm(S).c_str(), c.i, c.j, (ll)s);
            }
          }
        }
        if (ok) any = true;
      }
      if (!any) nocand++;
    });
  }
  printf("n=%d pairs %lld pair-cherries %lld violations %lld pairs-without-good-S-cherry %lld (c=%d, extra=%d, onlyNotInT=%d)\n", n, tot, checked, viol, nocand, shift, extra, onlyNot);
  for (auto& p : violk) printf("  k=%d: %lld\n", p.first, p.second);
}
