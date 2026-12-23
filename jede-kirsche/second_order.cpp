// Is the gain itself monotone? G(T,S;ij) = Delta(T,S) - (1+2z)Delta(T-ij,S-ij). For random pairs and every cherry ij of T:
// compare with a second cherry removed (factor 1+2z) or one further leaf removed, k <= 20, n+2a >= 3k+3, exact.
// usage: second_order n seconds seed
#include "trees.h"
typedef long long ll;
typedef __int128 LL;
LL val(const vector<ll>& G, int k, int a) {
  LL s = 0, c = 1;
  for (int i = 0; i <= k; i++) {
    if (k - i < (int)G.size()) s += c * G[k - i];
    c = c * 2 * (a - i) / (i + 1);
  }
  return s;
}
int main(int ac, char** av) {
  int n = atoi(av[1]);
  double secs = atof(av[2]);
  mt19937 g(atoi(av[3]));
  int kmax = 20;
  Ev ev;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  auto I = [&](const Tree& T, const Tree& S) {
    auto d = ev.D(T, S);
    return vector<ll>(d.begin(), d.end());
  };
  auto sub = [&](vector<ll> A, const vector<ll>& B, bool sq) {
    A.resize(max(A.size(), B.size() + 1), 0);
    for (size_t i = 0; i < B.size(); i++) {
      A[i] -= B[i];
      if (sq) A[i + 1] -= 2 * B[i];
    }
    return A;
  };
  ll t = 0, cv = 0, ct = 0, cnone = 0, lv = 0, lt = 0, lnone = 0, both = 0;
  string wc, wl, wb;
  while (el() < secs) {
    Tree T = randtree(n, g), S = T;
    int m = 1 + g() % 5;
    if (g() % 3 == 0)
      S = randtree(n, g);
    else
      for (int i = 0; i < m; i++) S = spr(S, g);
    if (norm(S) == norm(T)) continue;
    auto D = I(T, S);
    auto ch = cherries(T);
    auto gain = [&](vector<int> X, int i, int j) {
      auto Y = X;
      Y.push_back(i);
      Y.push_back(j);
      return sub(X.empty() ? D : I(removeL(T, X), removeL(S, X)), I(removeL(T, Y), removeL(S, Y)), true);
    };
    for (auto& c : ch) {
      t++;
      auto G = gain({}, c.i, c.j);
      bool anyc = 0, anyl = 0;
      for (auto& d : ch)
        if (d.i != c.i) {
          ct++;
          auto H = sub(G, gain({d.i, d.j}, c.i, c.j), true);
          bool ok = 1;
          for (int k = 1; k <= kmax; k++)
            if (val(H, k, max(0, (3 * k + 4 - n) / 2)) < 0) {
              ok = 0;
              break;
            }
          cv += !ok;
          anyc |= ok;
        }
      for (int l = 0; l < n; l++)
        if (l != c.i && l != c.j) {
          lt++;
          auto H = sub(G, gain({l}, c.i, c.j), false);
          bool ok = 1;
          for (int k = 1; k <= kmax; k++)
            if (val(H, k, max(0, (3 * k + 4 - n) / 2)) < 0) {
              ok = 0;
              break;
            }
          lv += !ok;
          anyl |= ok;
        }
      cnone += !anyc;
      lnone += !anyl;
      both += !anyc && !anyl;
      if (!anyc && wc.empty()) wc = to_string(c.i) + "," + to_string(c.j) + " " + str(T) + " | " + str(S);
      if (!anyl && wl.empty()) wl = to_string(c.i) + "," + to_string(c.j) + " " + str(T) + " | " + str(S);
    }
  }
  printf(
      "n=%d (pair,cherry) %lld | second cherry: %lld of %lld fail, none works %lld %s | extra leaf: %lld of %lld fail, none "
      "works %lld %s | neither %lld\n",
      n, t, cv, ct, cnone, wc.c_str(), lv, lt, lnone, wl.c_str(), both);
}
