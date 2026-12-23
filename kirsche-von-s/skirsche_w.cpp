// J_S for all orders in w (no range): [w^j] (F(T,S) - F(T-ij,S-ij)) >= 0, j = 0..JM, exact (__int128, times j!).
// F = R u^(8-n), Delta = 2z(1-z)R, z = w u^3, [w^m]u^e = (e/m!) prod_{l=1}^{m-1} (3m+e-2l).
// usage: skirsche_w n JM [unused] [unused] [onlyNotInT]
// Idea Q: cherry step with a cherry of S (not of T). Exact integers.
// For every shape of T, all S != T, every cherry {i,j} of S:
//   G = Delta(T,S) - (1+2z) Delta(T-ij, S-ij);  check [z^k](1+2z)^a G >= 0 for n+2a >= 3k+c, a = amin..amin+extra
// usage: skirsche n kmax [c] [extra] [onlyNotInT]
#include "../jede-kirsche/trees.h"
typedef long long ll;
typedef __int128 LL;
int main(int ac, char** av) {
  int n = atoi(av[1]), kmax = atoi(av[2]);
  int shift = ac > 3 ? atoi(av[3]) : 3, extra = ac > 4 ? atoi(av[4]) : 3, onlyNot = ac > 5 ? atoi(av[5]) : 1;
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
    en(n, [&](const Tree& S) {
      if (norm(S) == ts) return;
      tot++;
      vector<double> d;
      e1.n = n; e1.D(T, S, d);
      bool any = false;
      for (auto& c : cherries(S)) {
        if (onlyNot && tch.count({c.i, c.j})) continue;
        Tree T2 = removeL(T, {c.i, c.j}), S2 = removeL(S, {c.i, c.j});
        vector<double> d2;
        if (n - 2 < 4) d2.assign((n - 2) / 2 + 1, 0);
        else { e2.n = n - 2; e2.D(T2, S2, d2); }
        auto Rof = [&](const vector<double>& D) { vector<LL> R; LL a = 0; for (size_t k = 1; k < D.size(); k++) { a += (ll)D[k]; R.push_back(a / 2); } return R; };
        auto R1 = Rof(d), R2 = Rof(d2);
        auto uc = [&](int e, int m) -> LL { if (m == 0) return 1; LL p = e; for (int l = 1; l < m; l++) p *= (3 * m + e - 2 * l); return p; };  // m! [w^m] u^e
        checked++;
        bool ok = true;
        for (int j = 0; j <= kmax; j++) {
          LL fj = 1; for (int q = 2; q <= j; q++) fj *= q;
          LL s1 = 0;
          for (int i = 0; i <= j; i++) {
            LL f = 1; for (int q = j - i + 1; q <= j; q++) f *= q;  // j!/(j-i)!
            if (i < (int)R1.size()) s1 += R1[i] * uc(3 * i + 8 - n, j - i) * f;
            if (i < (int)R2.size()) s1 -= R2[i] * uc(3 * i + 8 - (n - 2), j - i) * f;
          }
          if (s1 < 0) {
            ok = false; viol++; violk[j]++;
            if (viol < 6) printf("VIOL j=%d T=%s S=%s Scherry %d %d\n", j, ts.c_str(), norm(S).c_str(), c.i, c.j);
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
