// M* (remove one leaf) and the failed step "move leaf j next to leaf i in S" (regraft) for random pairs, exact, k <= 30.
// usage: leaf n seconds seed
#include "trees.h"
typedef long long ll;
typedef __int128 LL;
int n, kmax = 30;
LL val(const vector<ll>& G, int k, int a) {
  LL s = 0, c = 1;
  for (int i = 0; i <= k; i++) {
    if (k - i < (int)G.size()) s += c * G[k - i];
    c = c * 2 * (a - i) / (i + 1);
  }
  return s;
}
Tree graft(const Tree& S, int i, int j) {  // move j next to i
  function<string(int)> f = [&](int v) -> string {
    if (v < S.n) return v == j ? "" : v == i ? "(" + to_string(i) + "," + to_string(j) + ")" : to_string(v);
    string a = f(S.L[v]), b = f(S.R[v]);
    if (a.empty()) return b;
    if (b.empty()) return a;
    return "(" + a + "," + b + ")";
  };
  string r = f(S.root);
  string z = j == 0 ? "" : i == 0 ? "(0," + to_string(j) + ")" : "0";
  return fromstr(z.empty() ? r : "(" + z + "," + r + ")", S.n);
}
int main(int ac, char** av) {
  n = atoi(av[1]);
  double secs = atof(av[2]);
  mt19937 g(atoi(av[3]));
  Ev ev;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  ll cnt = 0, mv = 0, mt = 0, rv = 0, rt = 0, ra = 0, rb = 0;
  string mw, rw, aw, bw;
  auto I = [&](const vector<double>& d) { return vector<ll>(d.begin(), d.end()); };
  while (el() < secs) {
    Tree T = randtree(n, g), S = T;
    int m = 1 + g() % 5;
    if (g() % 3 == 0)
      S = randtree(n, g);
    else
      for (int i = 0; i < m; i++) S = spr(S, g);
    if (norm(S) == norm(T)) continue;
    cnt++;
    auto d = I(ev.D(T, S));
    for (int i = 0; i < n; i++) {
      mt++;
      auto d1 = I(ev.D(removeL(T, {i}), removeL(S, {i})));
      auto G = d;
      for (size_t k = 0; k < d1.size(); k++) G[k] -= d1[k];
      for (int k = 1; k <= kmax; k++) {
        int a = max(0, (3 * k + 2 - n + 1) / 2);
        if (val(G, k, a) < 0) {
          mv++;
          if (mw.empty()) mw = "k=" + to_string(k) + " leaf " + to_string(i) + " " + str(T) + " | " + str(S);
          break;
        }
      }
    }
    for (auto& c : cherries(T)) {
      auto d1 = I(ev.D(T, graft(S, c.i, c.j))), d2 = I(ev.D(T, graft(S, c.j, c.i)));
      bool b1 = 0, b2 = 0, b3 = 0, b4 = 0;
      rt++;
      for (int k = 1; k <= kmax; k++) {
        int a = max(0, (3 * k + 3 - n + 1) / 2);
        LL v = val(d, k, a), x = v - val(d1, k, a), y = v - val(d2, k, a);
        b1 |= x < 0;
        b2 |= y < 0;
        b3 |= (x < 0 && y < 0);
        b4 |= x + y < 0;
      }
      rv += b1 + b2;
      ra += b4;
      rb += b3;
      if (b4 && aw.empty()) aw = to_string(c.i) + "," + to_string(c.j) + " " + str(T) + " | " + str(S);
    }
  }
  printf("n=%d pairs %lld mono viol %lld/%lld %s\n regraft viol %lld / %lld both neg same k %lld sum neg %lld %s\n", n, cnt,
         mv, mt, mw.c_str(), rv, 2 * rt, rb, ra, aw.c_str());
}
