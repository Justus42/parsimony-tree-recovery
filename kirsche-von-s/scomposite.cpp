// J_S* (cherries of S that are not cherries of T), adapted from ../jede-kirsche/composite.cpp
// J* for pairs that agree outside many small changed sites (3 to 6 leaves each), n up to about nmax, 2 <= k <= n/2 + 4,
// smallest a. Polynomials in double precision, counts scaled by 2^-n. Zeros up to rounding belong to cherries in common
// blocks. usage: composite seconds seed nmax
#include <bits/stdc++.h>
using namespace std;
typedef vector<double> Q;
mt19937 g;
struct Nd {
  int l = -1;
  shared_ptr<Nd> a, b;
};
typedef shared_ptr<Nd> P;
P lf(int l) {
  auto p = make_shared<Nd>();
  p->l = l;
  return p;
}
P mk(P a, P b) {
  auto p = make_shared<Nd>();
  p->a = a;
  p->b = b;
  return p;
}
string str(P t) { return t->l >= 0 ? to_string(t->l) : "(" + str(t->a) + "," + str(t->b) + ")"; }
pair<int, string> nf(P t) {
  if (t->l >= 0) return {t->l, to_string(t->l)};
  auto a = nf(t->a), b = nf(t->b);
  if (b < a) swap(a, b);
  return {a.first, "(" + a.second + "," + b.second + ")"};
}
P rt(vector<int> v) {
  vector<P> c;
  for (int x : v) c.push_back(lf(x));
  while (c.size() > 1) {
    int i = g() % c.size();
    P a = c[i];
    c.erase(c.begin() + i);
    int j = g() % c.size();
    c[j] = mk(c[j], a);
  }
  return c[0];
}
P rm(P t, int M) {
  if (t->l >= 0) return M >> t->l & 1 ? nullptr : t;
  P a = rm(t->a, M), b = rm(t->b, M);
  return !a ? b : !b ? a : mk(a, b);
}
// message in {0,1,2}: 0 undecided, 1 / 2 colours
int msg(P t, int col, int& c) {
  if (t->l >= 0) return 1 + (col >> t->l & 1);
  int a = msg(t->a, col, c), b = msg(t->b, col, c);
  if (!a) return b;
  if (!b || a == b) return a;
  c++;
  return 0;
}
struct St {
  int n = 0;
  array<Q, 9> N, W;
};
void add(Q& a, const Q& b, double f, int sh) {
  if (b.empty()) return;
  if (a.size() < b.size() + sh) a.resize(b.size() + sh, 0);
  for (size_t i = 0; i < b.size(); i++) a[i + sh] += f * b[i];
}
Q mul(const Q& a, const Q& b) {
  if (a.empty() || b.empty()) return {};
  Q r(a.size() + b.size() - 1, 0);
  for (size_t i = 0; i < a.size(); i++)
    for (size_t j = 0; j < b.size(); j++) r[i + j] += a[i] * b[j];
  return r;
}
int jm(int a, int b, int& c) {
  if (!a) return b;
  if (!b || a == b) return a;
  c = 1;
  return 0;
}
// counts are scaled by 2^-n
St join(const St& A, const St& B) {
  St r;
  r.n = A.n + B.n;
  for (int x = 0; x < 9; x++)
    if (!A.N[x].empty())
      for (int y = 0; y < 9; y++)
        if (!B.N[y].empty()) {
          int c = 0, d = 0;
          int a = jm(x / 3, y / 3, c), b = jm(x % 3, y % 3, d);
          int i = 3 * a + b;
          Q nn = mul(A.N[x], B.N[y]);
          add(r.N[i], nn, 1, c);
          add(r.W[i], nn, d - c, c);
          add(r.W[i], mul(A.W[x], B.N[y]), 1, c);
          add(r.W[i], mul(A.N[x], B.W[y]), 1, c);
        }
  return r;
}
Q closeD(const St& A, const St& B) {
  St r = join(A, B);
  Q s;
  for (auto& w : r.W) add(s, w, 1, 0);
  return s;
}
St state(P t, P s, int M) {
  St r;
  vector<int> v;
  function<void(P)> f = [&](P t) {
    if (t->l >= 0)
      v.push_back(t->l);
    else
      f(t->a), f(t->b);
  };
  f(t);
  r.n = v.size();
  for (int c0 = 0; c0 < 1 << v.size(); c0++) {
    int col = 0;
    for (size_t i = 0; i < v.size(); i++)
      if (c0 >> i & 1) col |= 1 << v[i];
    int c = 0, d = 0;
    int a = msg(t, col, c), b = msg(s, col, d);
    int i = 3 * a + b;
    double w = pow(.5, r.n);
    Q q(c + 1, 0);
    q[c] = w;
    add(r.N[i], q, 1, 0);
    add(r.W[i], q, d - c, 0);
  }
  return r;
}
struct Comp {
  P t, s;
  St st;
  vector<St> rem;
  vector<string> nm;
};
int main(int ac, char** av) {
  double secs = atof(av[1]);
  g.seed(atoi(av[2]));
  int nmax = atoi(av[3]);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  vector<Comp> lib;
  while (lib.size() < 150) {
    int q = 3 + g() % 4;
    vector<int> v(q);
    iota(v.begin(), v.end(), 0);
    Comp c;
    c.t = rt(v);
    c.s = rt(v);
    if (nf(c.t) == nf(c.s)) continue;
    c.st = state(c.t, c.s, 0);
    set<int> tcm;
    function<void(P)> ft = [&](P t) {
      if (t->l >= 0) return;
      if (t->a->l >= 0 && t->b->l >= 0) tcm.insert(1 << t->a->l | 1 << t->b->l);
      ft(t->a); ft(t->b);
    };
    ft(c.t);
    function<void(P)> fp = [&](P t) {
      if (t->l >= 0) return;
      if (t->a->l >= 0 && t->b->l >= 0 && q > 2 && !tcm.count(1 << t->a->l | 1 << t->b->l)) {
        int M = 1 << t->a->l | 1 << t->b->l;
        c.rem.push_back(state(rm(c.t, M), rm(c.s, M), 0));
        c.nm.push_back(nf(t).second);
      }
      fp(t->a);
      fp(t->b);
    };
    fp(c.s);
    if (c.rem.empty()) continue;
    lib.push_back(c);
  }
  St L = state(lf(0), lf(0), 0);
  long pairs = 0, tests = 0, viol = 0, fviol = 0;
  map<int, pair<double, string>> best;
  while (el() < secs) {
    string d;
    St R;
    auto tip = [&](string& s) -> St {
      int m = g() % 3;
      if (m) {
        int i = g() % lib.size();
        s = "[" + str(lib[i].t) + "|" + str(lib[i].s) + "]";
        return lib[i].st;
      }
      s = "x";
      St a = L;
      int e = g() % 4;
      for (int i = 0; i < e; i++) a = join(a, L), s += "x";
      return a;
    };
    R = tip(d);
    while (R.n * 2 < nmax && g() % 8) {
      if (g() % 2) {
        R = join(R, R);
        d = "2*" + d;
      } else {
        string s;
        St b = tip(s);
        R = join(R, b);
        d = "(" + d + "+" + s + ")";
      }
    }
    for (int rep = 0; rep < 12; rep++) {
      auto& c = lib[g() % lib.size()];
      int n = c.st.n + R.n;
      if (n < 9) continue;
      Q D = closeD(c.st, R);
      pairs++;
      for (size_t h = 0; h < c.rem.size(); h++) {
        Q E = closeD(c.rem[h], R);
        for (auto& x : E) x /= 4;  // scale 2^-(n-2) -> 2^-n
        Q G(max(D.size(), E.size() + 1), 0);
        for (size_t i = 0; i < D.size(); i++) G[i] += D[i];
        for (size_t i = 0; i < E.size(); i++) {
          G[i] -= E[i];
          G[i + 1] -= 2 * E[i];
        }
        for (int k = 2; k <= n / 2 + 4; k++) {
          int a = max(0, (3 * k + 4 - n) / 2);
          double x = 0, y = 0, b = 1;
          for (int i = 0; i <= k; i++) {
            if (k - i < (int)G.size()) {
              x += b * G[k - i];
              if (k - i < (int)D.size()) y += b * D[k - i];
            }
            b = b * 2 * (a - i) / (i + 1);
            if (b == 0) break;
          }
          tests++;
          if (y <= 0) fviol++;
          double r = x / y;
          if (r < -1e-9) {
            if (viol++ < 3)
              printf("VIOL n=%d k=%d a=%d ratio %g cherry %s in [%s|%s] o %s\n", n, k, a, r, c.nm[h].c_str(),
                     str(c.t).c_str(), str(c.s).c_str(), d.c_str());
          }
          auto it = best.find(n / 16);
          if (it == best.end() || r < it->second.first)
            best[n / 16] = {r, "n=" + to_string(n) + " k=" + to_string(k) + " " + c.nm[h] + " [" + str(c.t) + "|" +
                                   str(c.s) + "] o " + d.substr(0, 120)};
        }
      }
    }
  }
  printf("pairs %ld tests %ld violations %ld nonpositive values %ld\n", pairs, tests, viol, fviol);
  for (auto& b : best) printf(" %d.. %.4f %s\n", b.first * 16, b.second.first, b.second.second.c_str());
}
