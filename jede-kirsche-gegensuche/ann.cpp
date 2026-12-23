// Annealing on the relative gain of J* (mode J) or M* (mode M) for one chosen k (or a k-window), n single leaves.
// usage: ann mode n k seconds seed [c]    c = range constant (default 3 for J, 2 for M); k=0: min over all k in 2..KM
// The cherry is {0,1} (mode J) or the leaf 0 (mode M). gain ratio = [z^k](1+2z)^a(Delta - (1+2z)Delta') / [z^k](1+2z)^a Delta
#include "eng.h"
int main(int ac, char** av) {
  bool J = av[1][0] == 'J';
  int n = atoi(av[2]), kk = atoi(av[3]);
  double secs = atof(av[4]);
  Rng g(atoi(av[5]));
  int c = ac > 6 ? atoi(av[6]) : J ? 3 : 2;
  int two = ac > 7 ? atoi(av[7]) : 0;  // 1: S keeps the cherry
  int absn = ac > 8 ? atoi(av[8]) : 0;  // gain divided by the value of a fixed pair of caterpillars: 1: one neighbour swap, 2: two far leaves swapped
  Engine E1, E2;
  Coef C;
  vector<double> v1, v2, best(KM + 1, 1e9);
  vector<string> who(KM + 1);
  long cnt = 0;
  bool nc = getenv("NOCOMMON");  // only pairs without a common inner edge
  vector<double> ref;
  {
    Tr A;
    A.n = n;
    int v = 0;
    for (int l = 1; l < n - 1; l++) {
      A.c[n + l - 1][0] = v;
      A.c[n + l - 1][1] = l;
      v = n + l - 1;
    }
    A.root = v;
    Tr B = A;
    swl(B, 1, absn == 2 ? n - 2 : 2);
    Prof p;
    E1.prof(A, B, p);
    C.eval(p, n, c, 0, ref);
  }
  auto eval = [&](const Tr& T, const Tr& S) -> double {
    if (same(T, S) || inblock(T, S, J ? 3 : 1)) return 1e9;
    if (nc) {
      auto a = splits(T), b = splits(S);
      U all = (1ull << (n - 1)) - 1;
      for (U x : a)
        if (x != all && b.count(x)) return 1e9;
    }
    Tr A = drop(T, J ? vector<int>{0, 1} : vector<int>{0}), B = drop(S, J ? vector<int>{0, 1} : vector<int>{0});
    if (same(A, B)) return 1e9;
    Prof p, q;
    E1.prof(T, S, p);
    E2.prof(A, B, q);
    cnt++;
    C.eval(p, n, c, 0, v1);
    C.eval(q, n, c, J ? 1 : 0, v2);
    double r = 1e9;
    for (int k = 2; k <= KM; k++) {
      double x = absn ? (v1[k] - v2[k]) / ref[k] : v1[k] > 0 ? (v1[k] - v2[k]) / v1[k] : -1e3;
      if (x < best[k]) best[k] = x, who[k] = str(T) + " | " + str(S);
      if (kk == 0 || k == kk) r = min(r, x);
    }
    return r;
  };
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  uniform_real_distribution<double> ud(0, 1);
  // build: T = T' with the cherry; T always keeps {0,1} together: we move the pair as a unit
  auto cherT = [&](Tr& T) {
    for (int v = n; v < 2 * n - 2; v++)
      if ((T.c[v][0] == 0 && T.c[v][1] == 1) || (T.c[v][0] == 1 && T.c[v][1] == 0)) return true;
    return false;
  };
  auto fix = [&](Tr& T) {
    if (!cherT(T)) spr(T, 0, 1);
  };
  int per = n <= 13 ? 6000 : n <= 16 ? 4000 : 2500;
  while (el() < secs) {
    Tr T = randtree(n, g), S;
    if (J) fix(T);
    S = T;
    int m = 1 + g() % 6;
    for (int i = 0; i < m; i++) rspr(S, g);
    if (g() % 4 == 0) S = randtree(n, g);
    if (two) fix(S);
    double cur = eval(T, S), temp = 0.06, dec = pow(0.0015 / 0.06, 1.0 / per);
    for (int it = 0; it < per && el() < secs; it++, temp *= dec) {
      Tr A = T, B = S;
      int w = g() % 10;
      if (w < 3)
        rspr(B, g);
      else if (w < 5)
        nni(B, g);
      else if (w < 6)
        rspr(A, g);
      else if (w < 7)
        nni(A, g);
      else if (w < 8) {
        int x = g() % (n - 1), y = g() % (n - 1);
        swl(g() & 1 ? A : B, x, y);
      } else if (w < 9) {
        spr(B, g() % 2, g() % (2 * n - 2) == (U)(n - 1) ? 2 : g() % (n - 1));
      } else {  // same leaf move in both
        int x = g() % (n - 1), y = g() % (n - 1);
        spr(A, x, y);
        spr(B, x, y);
      }
      if (J) fix(A);
      if (two) fix(B);
      double v = eval(A, B);
      if (v > 1e8) continue;
      if (v <= cur || ud(g) < exp((cur - v) / temp)) T = A, S = B, cur = v;
    }
  }
  printf("%s n=%d k=%d c=%d two=%d evals=%ld\n", av[1], n, kk, c, two, cnt);
  for (int k = 2; k <= KM; k++)
    if (k <= 14 || k % 10 == 0 || k == kk || k == KM)
      printf("  k=%d %.5f%s%s\n", k, best[k], k == kk ? "  " : "", k == kk ? who[k].c_str() : "");
}
