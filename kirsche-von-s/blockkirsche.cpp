// Block version of J_S*: B1, B2 maximal common blocks of T and S (rooted subtrees both trees have, single leaves included)
// that form a cherry of S's block tree. Remove all d = |B1|+|B2| leaves from both trees and check, exactly,
//   [w^j] (F(T,S) - F(T-B, S-B)) u^e >= 0   for j = 0..JM, e = max(0, n-3j-6) .. +3   (F = R u^(8-n), half-integer a allowed)
// By maximality such a block cherry is never a common cherry. Also counts pairs without any block cherry of S with T-B != S-B.
// usage: blockkirsche n JM [c] [useT]   (c < 3: control outside the range)
#include "../jede-kirsche/trees.h"
typedef long long ll;
typedef __int128 LL;
int main(int ac, char** av) {
  int n = atoi(av[1]), JM = atoi(av[2]); int c = ac > 3 ? atoi(av[3]) : 3; int useT = ac > 4 ? atoi(av[4]) : 0;  // useT = 1: block cherries of T instead of S  // range n+2a >= 3k+c: e >= max(c-3, n-3j-6)
  vector<Tree> shapes;
  {
    map<string, int> seen; mt19937 g(5);
    size_t want = n == 6 ? 2 : n == 7 ? 2 : n == 8 ? 4 : n == 9 ? 6 : n == 10 ? 11 : 18;
    while (shapes.size() < want) {
      Tree t = randtree(n, g);
      vector<vector<int>> a(3 * n);
      for (int v = n; v < 2 * n - 2; v++) for (int c : {t.L[v], t.R[v]}) { a[v].push_back(c); a[c].push_back(v); }
      a[0].push_back(t.root); a[t.root].push_back(0);
      function<string(int, int)> f = [&](int v, int p) { vector<string> s; for (int w : a[v]) if (w != p) s.push_back(f(w, v)); if (s.empty()) return string("x"); sort(s.begin(), s.end()); string r = "("; for (auto& x : s) r += x; return r + ")"; };
      string b; for (int v = n; v < 2 * n - 2; v++) { string s = f(v, -1); if (b.empty() || s < b) b = s; }
      if (!seen[b]++) shapes.push_back(t);
    }
  }
  function<void(int, function<void(const Tree&)>)> en = [&](int m, function<void(const Tree&)> fn) {
    function<void(Tree&, int, int)> rec = [&](Tree& t, int l, int c) {
      if (l == m) { fn(t); return; }
      vector<int> nd; for (int v = 1; v < l; v++) nd.push_back(v); for (int v = m; v < c; v++) nd.push_back(v);
      for (int v : nd) { Tree s = t; int k = c; s.L[k] = v; s.R[k] = l;
        if (s.root == v) s.root = k; else for (int w = m; w < c; w++) { if (s.L[w] == v) { s.L[w] = k; break; } if (s.R[w] == v) { s.R[w] = k; break; } }
        rec(s, l + 1, c + 1); }
    };
    Tree t; t.n = m; t.root = 1; rec(t, 2, m);
  };
  auto leafmask = [](const string& s) { unsigned m = 0; for (size_t i = 0; i < s.size();) { if (isdigit(s[i])) { int v = 0; while (i < s.size() && isdigit(s[i])) v = v * 10 + s[i++] - '0'; m |= 1u << v; } else i++; } return m; };
  // directed subtrees of S at every internal node: for node v, its three neighbour-side leaf masks
  auto sides = [&](const Tree& t) {
    vector<vector<int>> a(3 * n);
    for (int v = n; v < 2 * n - 2; v++) for (int c : {t.L[v], t.R[v]}) { a[v].push_back(c); a[c].push_back(v); }
    a[0].push_back(t.root); a[t.root].push_back(0);
    function<unsigned(int, int)> m = [&](int v, int p) -> unsigned { if (v < n) return 1u << v; unsigned r = 0; for (int w : a[v]) if (w != p) r |= m(w, v); return r; };
    vector<array<unsigned, 3>> out;
    for (int v = n; v < 2 * n - 2; v++) { array<unsigned, 3> s; int q = 0; for (int w : a[v]) s[q++] = m(w, v); out.push_back(s); }
    return out;
  };
  auto uc = [&](int e, int m) -> LL { if (m == 0) return 1; LL p = e; for (int l = 1; l < m; l++) p *= (3 * m + e - 2 * l); return p; };
  auto Rof = [&](const vector<double>& D) { vector<LL> R; LL a = 0; for (size_t k = 1; k < D.size(); k++) { a += (ll)D[k]; R.push_back(a / 2); } return R; };
  // [w^j] R u^(8-nn+e) times j!
  auto coef = [&](const vector<LL>& R, int nn, int j, int e) { LL s = 0; for (int i = 0; i <= j && i < (int)R.size(); i++) { LL f = 1; for (int q = j - i + 1; q <= j; q++) f *= q; s += R[i] * uc(3 * i + 8 - nn + e, j - i) * f; } return s; };
  ll tot = 0, checked = 0, viol = 0, none = 0; map<int, ll> bysize, violsize;
  map<string, vector<LL>> memo;
  Eng e1; map<int, Eng> e2;
  for (auto& T : shapes) {
    string ts = norm(T);
    set<string> tsub; dirsub(T, tsub);
    set<unsigned> tm; for (auto& s : tsub) tm.insert(leafmask(s));
    en(n, [&](const Tree& S) {
      if (norm(S) == ts) return;
      tot++;
      set<string> ssub; dirsub(S, ssub);
      vector<unsigned> common; for (auto& s : ssub) if (tsub.count(s)) common.push_back(leafmask(s));
      for (int i = 0; i < n; i++) common.push_back(1u << i);
      auto maximal = [&](unsigned m) { for (unsigned c : common) if (c != m && (c & m) == m) return false; return true; };
      vector<double> d; e1.n = n; e1.D(T, S, d);
      auto R1 = Rof(d);
      bool good = false;
      set<unsigned> done;
      for (auto& sd : sides(useT ? T : S)) for (int p = 0; p < 3; p++) for (int q = p + 1; q < 3; q++) {
        unsigned A = sd[p], B = sd[q];
        bool cA = false, cB = false; for (unsigned c : common) { if (c == A) cA = true; if (c == B) cB = true; }
        if (!cA || !cB || !maximal(A) || !maximal(B)) continue;
        unsigned AB = A | B; if (done.count(AB)) continue; done.insert(AB);
        int dd = __builtin_popcount(AB); if (n - dd < 3) continue;
        vector<int> X; for (int i = 0; i < n; i++) if (AB >> i & 1) X.push_back(i);
        Tree T2 = removeL(T, X), S2 = removeL(S, X);
        vector<LL> R2;
        bool eq = norm(T2) == norm(S2);
        if (!eq) { auto& E = e2[n - dd]; E.n = n - dd; vector<double> d2; E.D(T2, S2, d2); R2 = Rof(d2); }
        checked++; bysize[dd]++;
        bool ok = true;
        for (int j = 0; j <= JM; j++) for (int e = max(c - 3, n - 3 * j - 6); e <= max(c - 3, n - 3 * j - 6) + 3; e++) {
          LL v = coef(R1, n, j, e) - (eq ? 0 : coef(R2, n - dd, j, e));
          if (v < 0) { if (ok) violsize[dd]++; ok = false; viol++; if (viol < 6) printf("VIOL j=%d e=%d T=%s S=%s blocks %x %x\n", j, e, ts.c_str(), norm(S).c_str(), A, B); }
        }
        if (ok && !eq) good = true;
      }
      if (!good) none++;
    });
  }
  printf("n=%d pairs %lld block-cherries of S checked %lld violations %lld pairs-without-usable-block-cherry %lld  (JM=%d)\n", n, tot, checked, viol, none, JM);
  for (auto& p : bysize) printf("  removed %d leaves: %lld, with a violation: %lld\n", p.first, p.second, violsize[p.first]);
}
