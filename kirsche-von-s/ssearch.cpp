#include "../jede-kirsche/trees.h"
int CSH = 3;
int MODE_T = 0;  // 1: cherries of T that S does not have (J* restricted), for comparison; 2: rule, see below
bool fallback = false; long nfb = 0; double bestfb = 1e300; string whofb;
// J_S* (cherry of S, not of T) for random pairs; adapted from ../jede-kirsche/search.cpp
// J* for random pairs, annealing towards a small gain, orders j = k-1 <= 40, floating point.
// usage: search n seconds seed      (seconds 0: read pairs "T | S" from stdin)
// For every free cherry: g_j = [w^j] (F(T,S)-F(T'',S'')) u^e, e = minimal allowed, relative to [w^j]F(T,S)u^e
double ucf(int e, int k) {
  if (k < 0) return 0;
  if (k == 0) return 1;
  double p = e;
  for (int i = 1; i < k; i++) p *= (3. * k + e - 2 * i);
  for (int i = 1; i <= k; i++) p /= i;
  return p;
}
const int JM = 40;
vector<double> cvec(const vector<double>& D, int n, int N) {  // [w^j] F u^e with e from N (big pair size); F=R u^{8-n}
  vector<double> R;
  double a = 0;
  for (size_t k = 1; k < D.size(); k++) {
    a += D[k];
    R.push_back(a / 2);
  }
  static map<array<int, 3>, double> memo;
  vector<double> r(JM + 1);
  for (int j = 0; j <= JM; j++) {
    int x0 = N - 3 * j - 6, lo = CSH - 3; int e = CSH == 99 ? 0 : x0 >= lo ? x0 : (((x0 - lo) & 1) ? lo + 1 : lo);
    double s = 0;
    for (int i = 0; i <= j && i < (int)R.size(); i++) {
      auto key = array<int, 3>{3 * i + 8 - n + e, j - i, 0};
      auto it = memo.find(key);
      double c;
      if (it == memo.end())
        memo[key] = c = ucf(key[0], key[1]);
      else
        c = it->second;
      s += R[i] * c;
    }
    r[j] = s;
  }
  return r;
}
int main(int a, char** b) {
  int n = atoi(b[1]);
  double secs = atof(b[2]);
  mt19937 g(atoi(b[3]));
  int every = a > 4 ? atoi(b[4]) : 1; if (a > 5) CSH = atoi(b[5]); if (a > 6) MODE_T = atoi(b[6]);
  Ev ev;
  auto t0 = chrono::steady_clock::now();
  double best = 1e300;
  string who;
  long cnt = 0;
  vector<double> mj(JM + 1, 1e300);
  uniform_real_distribution<double> ud(0, 1);
  auto eval = [&](const Tree& T, const Tree& S) -> double {
    if (norm(T) == norm(S)) return 1e9;
    cnt++;
    auto c = cvec(ev.D(T, S), n, n);
    double r = 1e9;
    set<pair<int,int>> tch; for (auto& c0 : cherries(MODE_T == 1 ? S : T)) tch.insert({c0.i, c0.j});
    vector<End> cand;
    if (MODE_T == 2) {  // rule: every non-common cherry of T or S with T-ij != S-ij; if there is none, the common cherries outside common blocks with >= 3 leaves (cherries inside such blocks: gain 2wF(d-3), PR 140)
      set<pair<int,int>> sch; for (auto& c0 : cherries(S)) sch.insert({c0.i, c0.j});
      vector<End> com;
      set<pair<int,int>> fr; for (auto& x : freech(T, S)) fr.insert({x.i, x.j});  // not inside a common block with >= 3 leaves
      for (auto& x : cherries(T)) { if (sch.count({x.i, x.j})) { if (fr.count({x.i, x.j}) && norm(removeL(T, {x.i, x.j})) != norm(removeL(S, {x.i, x.j}))) com.push_back(x); continue; }
        if (norm(removeL(T, {x.i, x.j})) != norm(removeL(S, {x.i, x.j}))) cand.push_back(x); }
      for (auto& x : cherries(S)) { if (tch.count({x.i, x.j})) continue;
        if (norm(removeL(T, {x.i, x.j})) != norm(removeL(S, {x.i, x.j}))) cand.push_back(x); }
      fallback = cand.empty();
      if (fallback) cand = com;
    } else for (auto& x : cherries(MODE_T ? T : S)) if (!tch.count({x.i, x.j})) cand.push_back(x);
    for (auto& x : cand) {
      Tree A = removeL(T, {x.i, x.j}), B = removeL(S, {x.i, x.j});
      auto c2 = norm(A) == norm(B) ? vector<double>(JM + 1, 0.) : cvec(ev.D(A, B), n - 2, n);
      for (int j = 0; j <= JM; j++) {
        double q = (c[j] - c2[j]) / max(c[j], 1e-9);
        if (q < mj[j]) mj[j] = q;
        if (q < r) r = q;
        if (fallback && q < bestfb) { bestfb = q; whofb = "j=" + to_string(j) + " ch" + to_string(x.i) + "," + to_string(x.j) + " " + str(T) + " | " + str(S); }
        if (q < best) {
          best = q;
          who = "j=" + to_string(j) + " ch" + to_string(x.i) + "," + to_string(x.j) + " " + str(T) + " | " + str(S);
        }
      }
    }
    return r;
  };
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (secs == 0) {
    string l;
    while (getline(cin, l)) {
      size_t p = l.find('|');
      Tree T = fromstr(l.substr(0, p), n), S = fromstr(l.substr(p + 1), n);
      printf("%g\n", eval(T, S));
    }
  }
  while (el() < secs) {
    Tree T = randtree(n, g), S = T;
    int m = 1 + g() % 4;
    if (g() % 4 == 0)
      S = randtree(n, g);
    else
      for (int i = 0; i < m; i++) S = spr(S, g);
    double cur = eval(T, S);
    int stale = 0;
    double temp = 0.03;
    while (stale < 60 && el() < secs) {
      Tree T2 = T, S2 = S;
      if (g() % 3 == 0)
        T2 = spr(T, g);
      else
        S2 = spr(S, g);
      double v = eval(T2, S2);
      if (v > 1e8) continue;
      if (v < cur || ud(g) < exp((cur - v) / temp)) {
        if (v < cur - 1e-9)
          stale = 0;
        else
          stale++;
        cur = v;
        T = T2;
        S = S2;
      } else
        stale++;
      temp *= 0.98;
    }
  }
  printf("n=%d pairs %ld min gain/F %.5f %s\n  by j:", n, cnt, best, who.c_str());
  for (int j = 0; j <= JM; j += (j < 8 ? 1 : 8)) printf(" %d:%.3f", j, mj[j]);
  puts("");
  if (MODE_T == 2) printf("  pairs that needed a common cherry: min gain/F %.5f %s\n", bestfb, whofb.c_str());
}
