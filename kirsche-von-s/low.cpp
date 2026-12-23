// Low orders in w for large n, exact (characters with t <= K enumerated by cutting <= K edges of T).
// Compares the cherry step for cherries of S (J_S, new) and of T (J, known to fail in order 1 at n = 15, 18, 22).
// Own code, independent of ../jede-kirsche and ../kirsche-gegensuche.
// usage: low K check  < file with lines "T | S"          prints orders 0..K-1 of F and of F(T,S)-F(T-ij,S-ij) per cherry
//        low K search n seconds seed mode               (search mode written but not used for the report)
//          mode 0: cherries of S not in T, mode 1: cherries of T not in S, mode 2: cherries of S (incl. common)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
typedef long double LD;
struct Tr {  // unrooted binary tree, leaves 0..n-1, internal n..2n-3
  int n;
  vector<vector<int>> a;
};
Tr parse(const string& s) {
  Tr t; int mx = -1;
  for (size_t i = 0; i < s.size();) { if (isdigit(s[i])) { int v = 0; while (isdigit(s[i])) v = v * 10 + s[i++] - '0'; mx = max(mx, v); } else i++; }
  t.n = mx + 1; t.a.assign(2 * t.n, {});
  int c = t.n; size_t p = 0;
  function<int()> rec = [&]() -> int {
    while (s[p] == ' ') p++;
    if (s[p] == '(') {
      p++; vector<int> ch;
      while (true) { ch.push_back(rec()); while (s[p] == ' ') p++; if (s[p] == ',') { p++; continue; } if (s[p] == ')') { p++; break; } }
      int v = c++;
      for (int x : ch) { t.a[v].push_back(x); t.a[x].push_back(v); }
      return v;
    }
    int v = 0; while (isdigit(s[p])) v = v * 10 + s[p++] - '0'; return v;
  };
  int r = rec();
  // suppress degree-2 root
  if (t.a[r].size() == 2) { int x = t.a[r][0], y = t.a[r][1];
    replace(t.a[x].begin(), t.a[x].end(), r, y); replace(t.a[y].begin(), t.a[y].end(), r, x); t.a[r].clear(); }
  // compact internal ids
  vector<int> id(t.a.size(), -1); int k = t.n;
  for (int v = 0; v < (int)t.a.size(); v++) if (v < t.n) id[v] = v; else if (!t.a[v].empty()) id[v] = k++;
  Tr u; u.n = t.n; u.a.assign(2 * t.n - 2, {});
  for (int v = 0; v < (int)t.a.size(); v++) if (id[v] >= 0) for (int w : t.a[v]) u.a[id[v]].push_back(id[w]);
  return u;
}
string str(const Tr& t, int v, int p) {
  if (v < t.n) return to_string(v);
  vector<string> c; for (int w : t.a[v]) if (w != p) c.push_back(str(t, w, v));
  string r = "("; for (size_t i = 0; i < c.size(); i++) r += (i ? "," : "") + c[i]; return r + ")";
}
string str(const Tr& t) { return "(0," + str(t, t.a[0][0], 0) + ")"; }
// Fitch length of character x (bit i = colour of leaf i)
int fitch(const Tr& t, U x) {
  int cost = 0;
  function<int(int, int)> rec = [&](int v, int p) -> int {
    if (v < t.n) return 1 << ((x >> v) & 1);
    int st = -1;
    for (int w : t.a[v]) if (w != p) { int s = rec(w, v); if (st < 0) st = s; else { int i = st & s; if (i) st = i; else { st |= s; cost++; } } }
    return st;
  };
  int s = rec(t.a[0][0], 0);
  if (!(s & (1 << (x & 1)))) cost++;
  return cost;
}
vector<pair<int, int>> edges(const Tr& t) { vector<pair<int, int>> e; for (int v = 0; v < (int)t.a.size(); v++) for (int w : t.a[v]) if (v < w) e.push_back({v, w}); return e; }
// D_k = sum over all characters with t = k of (s - k), k = 0..K  (full count over 2^n characters)
vector<LD> Dlow(const Tr& T, const Tr& S, int K) {
  auto E = edges(T); int m = E.size(), N = T.a.size();
  unordered_set<U> seen; vector<LD> D(K + 1, 0);
  vector<int> cut;
  function<void(int)> go = [&](int start) {
    // components after cutting 'cut'
    vector<int> comp(N, -1); int nc = 0;
    set<pair<int, int>> cs; for (int e : cut) cs.insert(E[e]);
    for (int v = 0; v < N; v++) if (comp[v] < 0) {
      vector<int> st = {v}; comp[v] = nc;
      while (!st.empty()) { int x = st.back(); st.pop_back(); for (int y : T.a[x]) if (comp[y] < 0 && !cs.count({min(x, y), max(x, y)})) { comp[y] = nc; st.push_back(y); } }
      nc++;
    }
    vector<U> cm(nc, 0); for (int i = 0; i < T.n; i++) cm[comp[i]] |= 1ull << i;
    for (int c = 0; c < (1 << nc); c++) {
      U x = 0; for (int q = 0; q < nc; q++) if (c >> q & 1) x |= cm[q];
      if (!seen.insert(x).second) continue;
      int t = fitch(T, x);
      if (t <= K) D[t] += fitch(S, x) - t;
    }
    if ((int)cut.size() == K) return;
    for (int e = start; e < m; e++) { cut.push_back(e); go(e + 1); cut.pop_back(); }
  };
  go(0);
  return D;
}
Tr removeTwo(const Tr& t, int i, int j) {  // remove leaves i, j, suppress degree-2 nodes, relabel leaves keeping order
  string s = str(t);
  // rebuild via string: drop leaves then reparse with relabel
  function<string(int, int)> rec = [&](int v, int p) -> string {
    if (v < t.n) return (v == i || v == j) ? "" : to_string(v - (v > i) - (v > j));
    vector<string> c; for (int w : t.a[v]) if (w != p) { string r = rec(w, v); if (!r.empty()) c.push_back(r); }
    if (c.empty()) return ""; if (c.size() == 1) return c[0];
    string r = "("; for (size_t q = 0; q < c.size(); q++) r += (q ? "," : "") + c[q]; return r + ")";
  };
  int r = -1; for (int v = 0; v < t.n; v++) if (v != i && v != j) { r = v; break; }
  // root at leaf r's neighbour
  string body = rec(t.a[r][0], r);
  string top = "(" + to_string(r - (r > i) - (r > j)) + "," + body + ")";
  return parse(top);
}
set<pair<int, int>> cherries(const Tr& t) {
  set<pair<int, int>> c;
  for (int v = t.n; v < (int)t.a.size(); v++) { vector<int> l; for (int w : t.a[v]) if (w < t.n) l.push_back(w); if (l.size() >= 2) c.insert({min(l[0], l[1]), max(l[0], l[1])}); }
  return c;
}
set<U> splitset(const Tr& t) {
  set<U> r; U full = t.n == 64 ? ~0ull : (1ull << t.n) - 1;
  function<U(int, int)> rec = [&](int v, int p) -> U { if (v < t.n) return 1ull << v; U m = 0; for (int w : t.a[v]) if (w != p) m |= rec(w, v); return m; };
  for (auto [x, y] : edges(t)) { U m = rec(y, x); if (m & 1) m = full ^ m; r.insert(m); }
  return r;
}
LD ucoef(int e, int k) { if (k == 0) return 1; LD p = e; for (int l = 1; l < k; l++) p *= (3 * k + e - 2 * l); for (int l = 1; l <= k; l++) p /= l; return p; }
vector<LD> Fw(const vector<LD>& D, int n, int K) {  // orders 0..K-1 of F = R u^{8-n}
  vector<LD> R; LD a = 0; for (int k = 1; k <= K; k++) { a += D[k]; R.push_back(a / 2); }
  vector<LD> F(K, 0);
  for (int j = 0; j < K; j++) for (int i = 0; i <= j; i++) F[j] += R[i] * ucoef(3 * i + 8 - n, j - i);
  return F;
}
int K;
struct Res { vector<LD> F; vector<pair<pair<int, int>, vector<LD>>> g; };
Res eval(const Tr& T, const Tr& S, int mode) {
  Res r; int n = T.n;
  r.F = Fw(Dlow(T, S, K), n, K);
  auto cT = cherries(T), cS = cherries(S);
  set<pair<int, int>> use;
  if (mode == 0) { for (auto c : cS) if (!cT.count(c)) use.insert(c); }
  else if (mode == 1) { for (auto c : cT) if (!cS.count(c)) use.insert(c); }
  else use = cS;
  for (auto [i, j] : use) {
    Tr A = removeTwo(T, i, j), B = removeTwo(S, i, j);
    vector<LD> F2(K, 0);
    if (splitset(A) != splitset(B)) F2 = Fw(Dlow(A, B, K), n - 2, K);
    vector<LD> g(K); for (int q = 0; q < K; q++) g[q] = r.F[q] - F2[q];
    r.g.push_back({{i, j}, g});
  }
  return r;
}
Tr randtree(int n, mt19937& g) {
  string s = "(0,(1,2))"; Tr t = parse(s);
  for (int l = 3; l < n; l++) {
    auto E = edges(t); auto [x, y] = E[g() % E.size()];
    int v = t.a.size(); t.a.push_back({}); t.a.push_back({});
    // new leaf l must have id l: rebuild via string afterwards
    replace(t.a[x].begin(), t.a[x].end(), y, v); replace(t.a[y].begin(), t.a[y].end(), x, v);
    t.a[v] = {x, y, v + 1}; t.a[v + 1] = {v};
    // write string with v+1 printed as l
    function<string(int, int)> rec = [&](int a, int p) -> string {
      if (a == v + 1) return to_string(l);
      if (a < t.n) return to_string(a);
      vector<string> c; for (int w : t.a[a]) if (w != p) c.push_back(rec(w, a));
      string r = "("; for (size_t q = 0; q < c.size(); q++) r += (q ? "," : "") + c[q]; return r + ")";
    };
    t = parse("(0," + rec(t.a[0][0], 0) + ")");
  }
  return t;
}
Tr spr(const Tr& t, mt19937& g) {  // prune a random subtree (side of a random edge not containing leaf 0), regraft elsewhere
  for (;;) {
    auto E = edges(t); auto [x, y] = E[g() % E.size()];
    // side: subtree rooted at y away from x, or vice versa; choose side not containing 0
    function<bool(int, int)> has0 = [&](int v, int p) -> bool { if (v == 0) return true; if (v < t.n) return false; for (int w : t.a[v]) if (w != p && has0(w, v)) return true; return false; };
    int r = y, p = x; if (has0(y, x)) { r = x; p = y; }
    if (p < t.n) continue;  // p must be internal (it is removed)
    // string of subtree at r (away from p)
    function<string(int, int)> sub = [&](int v, int q) -> string { if (v < t.n) return to_string(v); vector<string> c; for (int w : t.a[v]) if (w != q) c.push_back(sub(w, v)); return "(" + c[0] + "," + c[1] + ")"; };
    string st = sub(r, p);
    // simpler: pick a random node z of the rest (not in subtree, not p), regraft on edge (z, parent-towards-0)
    vector<int> cand;
    function<void(int, int)> coll = [&](int v, int q) { if (v == r) return; if (v != p && v != 0) cand.push_back(v); for (int w : t.a[v]) if (w != q) coll(w, v); };
    coll(t.a[0][0], 0); if (t.a[0][0] == p) {}
    if (cand.empty()) continue;
    int z = cand[g() % cand.size()];
    function<string(int, int)> out = [&](int v, int q) -> string {
      string base;
      if (v < t.n) base = to_string(v);
      else {
        vector<string> c; for (int w : t.a[v]) if (w != q && w != r) c.push_back(out(w, v));
        if (c.size() == 1) base = c[0]; else base = "(" + c[0] + "," + c[1] + ")";
      }
      if (v == z) return "(" + base + "," + st + ")";
      return base;
    };
    Tr u = parse("(0," + out(t.a[0][0], 0) + ")");
    if (u.n != t.n) continue;
    return u;
  }
}
int main(int ac, char** av) {
  K = atoi(av[1]); string cmd = av[2];
  if (cmd == "check") {
    string l;
    while (getline(cin, l)) {
      size_t q = l.find('|'); if (q == string::npos) continue;
      Tr T = parse(l.substr(0, q)), S = parse(l.substr(q + 1));
      for (int mode : {0, 1}) {
        auto r = eval(T, S, mode);
        printf("n=%d mode %d F:", T.n, mode); for (auto x : r.F) printf(" %.6Lg", x); puts("");
        for (auto& [c, g] : r.g) { printf("  cherry %d,%d gain:", c.first, c.second); for (auto x : g) printf(" %.6Lg", x); puts(""); }
      }
    }
    return 0;
  }
  int n = atoi(av[3]); double secs = atof(av[4]); mt19937 g(atoi(av[5])); int mode = atoi(av[6]);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  LD best = 1e30; string who; long cnt = 0; long negs = 0;
  auto score = [&](const Tr& T, const Tr& S) -> LD {
    if (splitset(T) == splitset(S)) return 1e30;
    auto r = eval(T, S, mode); cnt++;
    LD m = 1e30;
    for (auto& [c, gg] : r.g) for (int j = 1; j < K; j++) {
      LD q = gg[j] / max(r.F[j], (LD)1e-9);
      if (gg[j] < 0) { negs++; if (negs < 4) printf("NEG j=%d cherry %d,%d gain %.6Lg  %s | %s\n", j, c.first, c.second, gg[j], str(T).c_str(), str(S).c_str()); }
      if (q < m) m = q;
      if (q < best) { best = q; who = "j=" + to_string(j) + " ch " + to_string(c.first) + "," + to_string(c.second) + " " + str(T) + " | " + str(S); }
    }
    return m;
  };
  uniform_real_distribution<double> ud(0, 1);
  while (el() < secs) {
    Tr T = randtree(n, g), S = T; int mm = 1 + g() % 4; for (int i = 0; i < mm; i++) S = spr(S, g);
    LD cur = score(T, S); int stale = 0; double temp = 0.03;
    while (stale < 40 && el() < secs) {
      Tr T2 = T, S2 = S; if (g() % 3 == 0) T2 = spr(T, g); else S2 = spr(S, g);
      LD v = score(T2, S2); if (v > 1e29) { stale++; continue; }
      if (v < cur || ud(g) < exp((double)(cur - v) / temp)) { if (v < cur - 1e-12) stale = 0; else stale++; cur = v; T = T2; S = S2; } else stale++;
      temp *= 0.97;
    }
  }
  printf("n=%d K=%d mode %d evals %ld negatives %ld min gain_j/F_j (j>=1) %.5Lf %s\n", n, K, mode, cnt, negs, best, who.c_str());
}
