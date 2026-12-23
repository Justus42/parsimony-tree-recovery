// Annealing for J* / M* on large pairs with many changes: a centre of r units (T_c, S_c), two units are the cherry {i,j}
// (or one is the leaf i), the other units are blocks built recursively from
//     leaf | join(X,Y) (same in T and S) | swap(X,Y,Z): T has ((X,Y),Z), S has ((X,Z),Y).
// A block is described by its joint messages (T,S) in {c, c', undecided}^2 with
//     N = sum z^t, W = sum z^t (s-t) over its colourings, scaled by 2^-leaves, at points z on the unit circle.
// The coefficient [z^k] is read off by a discrete Fourier transform (floating point).
// usage: many mode r seconds seed Nmax [obj]
// obj 0: gain / value.  obj 1: gain * N^1.5 (scaled by 2^-N).
// obj 2: gain / (G0 + (F'-F0')/4), index 0 = the same pair with every swap replaced by a join, F' = value without {i,j}.
//        Without interaction between the centre and the swaps this is about 1; it must reach 0 for a counterexample.
#include "eng.h"
typedef complex<double> C;
#ifndef POINTS
#define POINTS 128
#endif
const int LP = POINTS, HP = LP / 2 + 1;  // half circle; needs N/2 + 8 < LP
struct Vec {
  double re[HP], im[HP];
};
static Vec Z[24];
inline void mulv(Vec& r, const Vec& a, const Vec& b) {
  for (int i = 0; i < HP; i++) {
    double x = a.re[i] * b.re[i] - a.im[i] * b.im[i], y = a.re[i] * b.im[i] + a.im[i] * b.re[i];
    r.re[i] = x, r.im[i] = y;
  }
}
inline void mac(Vec& r, const Vec& a, const Vec& b) {
  for (int i = 0; i < HP; i++) {
    r.re[i] += a.re[i] * b.re[i] - a.im[i] * b.im[i];
    r.im[i] += a.re[i] * b.im[i] + a.im[i] * b.re[i];
  }
}
inline void axpy(Vec& r, const Vec& a, double f) {
  for (int i = 0; i < HP; i++) r.re[i] += f * a.re[i], r.im[i] += f * a.im[i];
}
struct State {
  Vec N[9], W[9];
  bool on[9], wn = false;  // wn: W not identically 0
};
struct Ex;
typedef shared_ptr<Ex> P;
struct Ex {
  int kind = 0, n = 1, depth = 0;  // 0 leaf, 2 join, 3 swap
  P x[3];
  State s;
};
inline int jn(int a, int b, int& c) {  // 0,1 colours, 2 undecided
  if (a == 2) return b;
  if (b == 2 || a == b) return a;
  c++;
  return 2;
}
P LEAF;
P mk(vector<P> c) {
  auto e = make_shared<Ex>();
  e->kind = c.size();
  e->n = 0;
  for (size_t i = 0; i < c.size(); i++) e->x[i] = c[i], e->n += c[i]->n, e->depth = max(e->depth, c[i]->depth + 1);
  State& r = e->s;
  static thread_local Vec An[9][3], Aw[9][3], Ad[9][3];
  bool use[9][3] = {};
  auto put = [&](int st, int t, const Vec& N, const Vec* W, int d) {
    if (!use[st][t]) memset(&An[st][t], 0, sizeof(Vec)), memset(&Aw[st][t], 0, sizeof(Vec)), use[st][t] = true;
    axpy(An[st][t], N, 1);
    if (W) axpy(Aw[st][t], *W, 1);
    if (d) axpy(Aw[st][t], N, d);
  };
  Vec n2, w2, n3, w3;
  for (int a = 0; a < 9; a++)
    if (c[0]->s.on[a])
      for (int b = 0; b < 9; b++)
        if (c[1]->s.on[b]) {
          const State &A = c[0]->s, &B = c[1]->s;
          bool w = A.wn || B.wn;
          mulv(n2, A.N[a], B.N[b]);
          if (w) {
            memset(&w2, 0, sizeof w2);
            if (A.wn) mac(w2, A.W[a], B.N[b]);
            if (B.wn) mac(w2, A.N[a], B.W[b]);
          }
          int t = 0, s = 0;
          int mt = jn(a / 3, b / 3, t);
          if (c.size() == 2) {
            int ms = jn(a % 3, b % 3, s);
            put(3 * mt + ms, t, n2, w ? &w2 : nullptr, s - t);
            if (w || s != t) r.wn = true;
            continue;
          }
          const State& D = c[2]->s;
          for (int d = 0; d < 9; d++)
            if (D.on[d]) {
              int t3 = t, s3 = 0;
              int m2 = jn(mt, d / 3, t3);
              int q = jn(a % 3, d % 3, s3);
              q = jn(q, b % 3, s3);
              mulv(n3, n2, D.N[d]);
              bool ww = w || D.wn;
              if (ww) {
                memset(&w3, 0, sizeof w3);
                if (w) mac(w3, w2, D.N[d]);
                if (D.wn) mac(w3, n2, D.W[d]);
              }
              put(3 * m2 + q, t3, n3, ww ? &w3 : nullptr, s3 - t3);
              if (ww || s3 != t3) r.wn = true;
            }
        }
  for (int s = 0; s < 9; s++) {
    r.on[s] = false;
    memset(&r.N[s], 0, sizeof(Vec)), memset(&r.W[s], 0, sizeof(Vec));
    for (int t = 0; t < 3; t++)
      if (use[s][t]) {
        r.on[s] = true;
        mac(r.N[s], An[s][t], Z[t]);
        mac(r.W[s], Aw[s][t], Z[t]);
      }
  }
  return e;
}
string sh(const P& e) {
  if (!e->kind) return "x";
  string s = e->kind == 2 ? "(" : "<";
  for (int i = 0; i < e->kind; i++) s += (i ? "," : "") + sh(e->x[i]);
  return s + (e->kind == 2 ? ")" : ">");
}
// centre: Delta scaled by 2^-N
void centre(const Tr& T, const Tr& S, const vector<P>& u, Vec& out) {
  int r = T.n;
  static thread_local Vec Bk[16];
  bool use[16] = {};
  vector<array<Vec, 2>> st(r + 1);
  int a[64], aT[64], aS[64];
  vector<array<int, 3>> oT, oS;
  auto post = [&](const Tr& t, vector<array<int, 3>>& o) {
    function<void(int)> f = [&](int v) {
      if (v < r) return;
      f(t.c[v][0]), f(t.c[v][1]);
      o.push_back({v, t.c[v][0], t.c[v][1]});
    };
    f(t.root);
  };
  post(T, oT), post(S, oS);
  function<void(int, bool)> go = [&](int i, bool w) {
    if (i == r) {
      int t = 0, s = 0;
      for (int v = 0; v < r; v++) aT[v] = a[v] / 3, aS[v] = a[v] % 3;
      for (auto& o : oT) aT[o[0]] = jn(aT[o[1]], aT[o[2]], t);
      for (auto& o : oS) aS[o[0]] = jn(aS[o[1]], aS[o[2]], s);
      jn(aT[T.root], aT[r - 1], t);
      jn(aS[S.root], aS[r - 1], s);
      if (!w && s == t) return;
      if (!use[t]) memset(&Bk[t], 0, sizeof(Vec)), use[t] = true;
      if (w) axpy(Bk[t], st[i][1], 1);
      if (s != t) axpy(Bk[t], st[i][0], s - t);
      return;
    }
    const State& U = u[i]->s;
    for (int q = 0; q < 9; q++)
      if (U.on[q]) {
        a[i] = q;
        if (i == 0) {
          st[1][0] = U.N[q], st[1][1] = U.W[q];
          go(1, U.wn);
          continue;
        }
        mulv(st[i + 1][0], st[i][0], U.N[q]);
        bool ww = w || U.wn;
        if (ww) {
          memset(&st[i + 1][1], 0, sizeof(Vec));
          if (w) mac(st[i + 1][1], st[i][1], U.N[q]);
          if (U.wn) mac(st[i + 1][1], st[i][0], U.W[q]);
        }
        go(i + 1, ww);
      }
  };
  go(0, false);
  memset(&out, 0, sizeof out);
  for (int t = 0; t < 16; t++)
    if (use[t]) mac(out, Bk[t], Z[t]);
}
int main(int ac, char** av) {
  bool J = av[1][0] == 'J';
  int r = atoi(av[2]);
  double secs = atof(av[3]);
  Rng g(atoi(av[4]));
  int Nmax = atoi(av[5]);
  int ab = ac > 6 ? atoi(av[6]) : 0;
  int lf = ac > 7 ? atoi(av[7]) : 0;  // 1: start with single leaves only, blocks grow later
  vector<C> pt(HP);
  for (int i = 0; i < HP; i++) {
    pt[i] = polar(1.0, 2 * M_PI * i / LP);
    C p = 1;
    for (int t = 0; t < 24; t++) Z[t].re[i] = p.real(), Z[t].im[i] = p.imag(), p *= pt[i];
  }
  LEAF = make_shared<Ex>();
  for (int s = 0; s < 9; s++) {
    LEAF->s.on[s] = s == 0 || s == 4;
    memset(&LEAF->s.N[s], 0, sizeof(Vec)), memset(&LEAF->s.W[s], 0, sizeof(Vec));
    if (LEAF->s.on[s])
      for (int i = 0; i < HP; i++) LEAF->s.N[s].re[i] = 0.5;
  }
  // coefficient [z^k] (1+2z)^a D / 3^a
  auto coef = [&](const Vec& D, int k, int a) {
    double s = 0;
    for (int i = 0; i < HP; i++) {
      C x = C(D.re[i], D.im[i]) * pow((1. + 2. * pt[i]) / 3., a) * polar(1.0, -2 * M_PI * (double)((long)i * k % LP) / LP);
      s += (i == 0 || i == HP - 1 ? 1 : 2) * x.real();
    }
    return s / LP;
  };
  int rm = J ? 2 : 1, c = J ? 3 : 2;
  function<P(int)> rnd = [&](int n) -> P {  // random block with about n leaves
    if (n <= 1) return LEAF;
    if (n == 2) return mk({LEAF, LEAF});
    if (g() % 2) {
      int a = 1 + g() % (n - 1);
      if (g() % 2) a = n / 2;
      return mk({rnd(a), rnd(n - a)});
    }
    int a = 1 + g() % (n - 2), b = 1 + g() % (n - 1 - a);
    if (g() % 2) a = b = max(1, n / 3);
    return mk({rnd(a), rnd(b), rnd(n - a - b)});
  };
  function<P(const P&, const vector<P>&)> mut = [&](const P& e, const vector<P>& lib) -> P {
    if (!e->kind || g() % (2 + e->depth) == 0) {
      int w = g() % 6;
      if (w == 0) return rnd(1 + g() % 7);
      if (w == 1) return mk({e, e});
      if (w == 2) return lib[g() % lib.size()];
      if (w == 3 && e->kind) return e->x[g() % e->kind];
      if (w == 4) return e->kind == 3 ? mk({mk({e->x[0], e->x[1]}), e->x[2]}) : mk({e, rnd(1 + g() % 3), rnd(1 + g() % 3)});
      if (e->kind >= 2) {
        vector<P> v(e->x, e->x + e->kind);
        shuffle(v.begin(), v.end(), g);
        return mk(v);
      }
      return mk({rnd(2), rnd(2), rnd(2)});
    }
    vector<P> v(e->x, e->x + e->kind);
    int i = g() % e->kind;
    P old = v[i], nw = mut(old, lib);
    for (auto& q : v)
      if (q == old && (&q == &v[i] || g() % 2)) q = nw;
    return mk(v);
  };
  map<Ex*, pair<P, P>> flatm;
  function<P(const P&)> flat = [&](const P& e) -> P {
    if (!e->s.wn) return e;
    auto it = flatm.find(e.get());
    if (it != flatm.end()) return it->second.second;
    vector<P> v;
    for (int i = 0; i < e->kind; i++) v.push_back(flat(e->x[i]));
    P r = e->kind == 2 ? mk(v) : mk({mk({v[0], v[1]}), v[2]});
    if (flatm.size() > 20000) flatm.clear();
    flatm[e.get()] = {e, r};
    return r;
  };
  struct Conf {
    Tr T, S;
    vector<P> u;
  };
  auto size = [&](const Conf& x) {
    int n = 0;
    for (auto& p : x.u) n += p->n;
    return n;
  };
  map<int, pair<double, string>> best;  // by size class
  map<int, double> bestk;
  long cnt = 0;
  int kmode = 0;
  auto eval = [&](const Conf& x) -> double {
    int N = size(x);
    if (N > Nmax || N < 9) return 1e9;
    int nj = 0;
    double cost = 1;
    for (auto& p : x.u) {
      int o = 0;
      for (int q = 0; q < 9; q++) o += p->s.on[q];
      cost *= o;
    }
    (void)nj;
    if (cost > 100000) return 1e9;
    if (inblock(x.T, x.S, J ? 3 : 1)) return 1e9;
    vector<int> X = J ? vector<int>{0, 1} : vector<int>{0};
    Vec D, E;
    centre(x.T, x.S, x.u, D);
    centre(drop(x.T, X), drop(x.S, X), vector<P>(x.u.begin() + rm, x.u.end()), E);
    Vec D0, E0;
    bool sw = false;
    for (auto& p : x.u) sw |= p->s.wn;
    if (ab == 2) {
      if (!sw) return 1.0;
      vector<P> f;
      for (auto& p : x.u) f.push_back(flat(p));
      centre(x.T, x.S, f, D0);
      centre(drop(x.T, X), drop(x.S, X), vector<P>(f.begin() + rm, f.end()), E0);
    }
    cnt++;
    double res = 1e9;
    string w;
    int kb = 0;
    // k around the edge, both parities
    int k0 = (N - c) / 3;
    double m = 0;
    for (int i = 0; i < HP; i++) m = max(m, hypot(D.re[i], D.im[i]));
    for (int k = max(2, k0 - 3); k <= k0 + 5; k++) {
      int f = 3 * k + c - N, a = f <= 0 ? 0 : (f + 1) / 2;
      double A = coef(D, k, a), B = coef(E, k, a + rm - 1) * (J ? 0.75 : 0.5);  // (1+2z)/4 = 3/4 * (1+2z)/3
      if (!ab && fabs(A) < 1e-11 * m) continue;
      double ff = rm == 2 ? 0.75 : 0.5;
      if (!J) ff = 0.5;
      double q = ab == 2 ? [&] {
        double A0 = coef(D0, k, a), B0 = coef(E0, k, a + rm - 1) * ff, h = A0 - B0 + (B - B0) / (J ? 3 : 1);
        return h > 1e-10 * m ? (A - B) / h : 1e9;
      }() : ab ? (A - B) / m * N * sqrt(N) : A > 0 ? (A - B) / A : -1e3;
      if (q < res) res = q, kb = k;
    }
    if (res > 1e8) return 1e9;
    int cl = N / 10 * 10;
    auto& b = best[cl];
    if (b.second.empty() || res < b.first) {
      string s;
      for (auto& p : x.u) s += " " + sh(p);
      b = {res, "N=" + to_string(N) + " k=" + to_string(kb) + " " + str(x.T) + " | " + str(x.S) + " units" + s};
    }
    return res;
  };
  auto T0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); };
  uniform_real_distribution<double> ud(0, 1);
  auto fix = [&](Tr& T) {
    if (!J) return;
    for (int v = r; v < 2 * r - 2; v++)
      if (T.c[v][0] + T.c[v][1] == 1) return;
    spr(T, 0, 1);
  };
  (void)kmode;
  while (el() < secs) {
    Conf s;
    double cur = 1e9;
    for (int q = 0; q < 200 && cur > 1e8; q++) {
      s.T = randtree(r, g);
      fix(s.T);
      s.S = randtree(r, g);
      s.u.assign(r, LEAF);
      int tot = Nmax / 3 + g() % (Nmax / 2);
      if (!lf)
        for (int i = rm; i < r; i++) s.u[i] = rnd(1 + g() % max(1, 2 * tot / r));
      cur = eval(s);
    }
    double temp = ab == 1 ? 0.5 : 0.08;
    int per = 2500;
    double dec = pow(0.02, 1.0 / per);
    for (int it = 0; it < per && el() < secs; it++, temp *= dec) {
      Conf x = s;
      int w = g() % 10;
      if (lf && it < per / 3 && w > 4) w = g() % 5;
      if (w < 2)
        rspr(x.S, g);
      else if (w < 3)
        nni(x.S, g);
      else if (w < 4) {
        rspr(x.T, g);
        fix(x.T);
      } else if (w < 5) {
        nni(x.T, g);
        fix(x.T);
      } else {
        int i = rm + g() % (r - rm);
        x.u[i] = mut(x.u[i], vector<P>(x.u.begin() + rm, x.u.end()));
      }
      double v = eval(x);
      if (v > 1e8) continue;
      if (v <= cur || ud(g) < exp((cur - v) / temp)) s = x, cur = v;
    }
  }
  printf("%s r=%d Nmax=%d abs=%d evals=%ld\n", av[1], r, Nmax, ab, cnt);
  for (auto& b : best) printf("  %d.. %.5f %s\n", b.first, b.second.first, b.second.second.c_str());
}
