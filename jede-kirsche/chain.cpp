// J* (every cherry) and M* (every leaf) for pairs with a common chain of m = 3..40 leaves and q further leaves that may
// sit at different ends in T and S. Exact 128 bit integers, k <= 11, smallest a.     usage: chain seconds seed q
#include <bits/stdc++.h>
using namespace std;
typedef __int128 LL;
typedef long long ll;
mt19937 g;
struct Nd;
typedef shared_ptr<Nd> P;
struct Nd {
  int l;
  P a, b;
};
P lf(int l) { return make_shared<Nd>(Nd{l, nullptr, nullptr}); }
P mk(P a, P b) { return make_shared<Nd>(Nd{-1, a, b}); }
P rt(vector<int> v) {
  vector<P> q;
  for (int x : v) q.push_back(lf(x));
  while (q.size() > 1) {
    int i = g() % q.size();
    P a = q[i];
    q.erase(q.begin() + i);
    int j = g() % q.size();
    P b = q[j];
    q[j] = mk(a, b);
  }
  return q.empty() ? nullptr : q[0];
}
P rm(P t, int m) {
  if (!t) return t;
  if (t->l >= 0) return (m >> t->l & 1) ? nullptr : t;
  P a = rm(t->a, m), b = rm(t->b, m);
  return !a ? b : !b ? a : mk(a, b);
}
string str(P t) { return !t ? "-" : t->l >= 0 ? to_string(t->l) : "(" + str(t->a) + "," + str(t->b) + ")"; }
pair<int, string> nf(P t) {
  if (!t) return {99, "-"};
  if (t->l >= 0) return {t->l, to_string(t->l)};
  auto a = nf(t->a), b = nf(t->b);
  if (b < a) swap(a, b);
  return {a.first, "(" + a.second + "," + b.second + ")"};
}
void lvs(P t, vector<int>& v) {
  if (!t) return;
  if (t->l >= 0)
    v.push_back(t->l);
  else {
    lvs(t->a, v);
    lvs(t->b, v);
  }
}
inline void jn(int a, int b, int& m, int& c) {
  if (a && a == -b) {
    m = 0;
    c = 1;
  } else {
    m = a ? a : b;
    c = 0;
  }
}
void ev(P t, int col, int& m, int& c) {
  if (!t) {
    m = 0;
    c = 0;
    return;
  }
  if (t->l >= 0) {
    m = col >> t->l & 1 ? 1 : -1;
    c = 0;
    return;
  }
  int a, ca, b, cb, x;
  ev(t->a, col, a, ca);
  ev(t->b, col, b, cb);
  jn(a, b, m, x);
  c = ca + cb + x;
}
const int DG = 11;
typedef array<LL, DG + 1> Po;
struct Ce {
  Po N, Q;
};  // N: sum z^t, Q: sum z^t (s-t)
map<int, array<array<Ce, 9>, 9>> cm;
array<array<Ce, 9>, 9>& chain(int m) {
  auto it = cm.find(m);
  if (it != cm.end()) return it->second;
  auto& r = cm[m];
  for (int i = 0; i < 9; i++) {
    array<Ce, 9> c;
    for (auto& x : c) {
      x.N.fill(0);
      x.Q.fill(0);
    }
    c[i].N[0] = 1;
    for (int s = 0; s < m; s++) {
      array<Ce, 9> d;
      for (auto& x : d) {
        x.N.fill(0);
        x.Q.fill(0);
      }
      for (int k = 0; k < 9; k++)
        for (int c0 : {1, -1}) {
          int m1, c1, m2, c2;
          jn(k / 3 - 1, c0, m1, c1);
          jn(k % 3 - 1, c0, m2, c2);
          auto& t = d[3 * (m1 + 1) + m2 + 1];
          for (int e = 0; e + c1 <= DG; e++) {
            t.N[e + c1] += c[k].N[e];
            t.Q[e + c1] += c[k].Q[e] + (c2 - c1) * c[k].N[e];
          }
        }
      c = d;
    }
    r[i] = c;
  }
  return r;
}
typedef array<P, 4> Q4;
Po Dl(const Q4& T, int m) {
  vector<int> v;
  lvs(T[0], v);
  lvs(T[1], v);
  int q = v.size();
  auto& ch = chain(m);
  Po D;
  D.fill(0);
  for (int c0 = 0; c0 < (1 << q); c0 += 2) {
    int col = 0;
    for (int i = 0; i < q; i++)
      if (c0 >> i & 1) col |= 1 << v[i];
    int a, ca, b, cb, e, ce, f, cf;
    ev(T[0], col, a, ca);
    ev(T[1], col, b, cb);
    ev(T[2], col, e, ce);
    ev(T[3], col, f, cf);
    auto& s = ch[3 * (a + 1) + e + 1];
    for (int k = 0; k < 9; k++) {
      int m1, c1, m2, c2;
      jn(k / 3 - 1, b, m1, c1);
      jn(k % 3 - 1, f, m2, c2);
      int o = ca + cb + c1;
      LL d = ce + cf + c2 - o;
      for (int x = 0; x + o <= DG; x++) D[x + o] += s[k].Q[x] + d * s[k].N[x];
    }
  }
  for (auto& x : D) x *= 2;
  return D;
}
LL val(const Po& G, int k, int a) {
  LL s = 0, c = 1;
  for (int i = 0; i <= k; i++) {
    s += c * G[k - i];
    c = c * 2 * (a - i) / (i + 1);
  }
  return s;
}
int main(int ac, char** av) {
  double secs = atof(av[1]);
  g.seed(atoi(av[2]));
  int q = atoi(av[3]);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  ll cnt = 0, vj = 0, vm = 0;
  string wj, wm;
  vector<double> mj(DG + 1, 1e9);
  vector<string> wmj(DG + 1);
  auto same = [&](const Q4& t) { return nf(t[0]) == nf(t[2]) && nf(t[1]) == nf(t[3]); };
  auto RM = [&](const Q4& t, int M) {
    Q4 r;
    for (int i = 0; i < 4; i++) r[i] = rm(t[i], M);
    return r;
  };
  while (el() < secs) {
    int m = vector<int>{3, 6, 10, 20, 40}[g() % 5];
    Q4 X;
    vector<int> a, b, c, d;
    for (int i = 0; i < q; i++) {
      (g() & 1 ? a : b).push_back(i);
      (g() & 1 ? c : d).push_back(i);
    }
    X = {rt(a), rt(b), rt(c), rt(d)};
    double cur = 1e9;
    for (int it = 0; it < 200 && el() < secs; it++) {
      Q4 Y = X;
      if (it) {
        int l = g() % q, w = (g() % 3 == 0) ? 0 : 2;
        Y[w] = rm(Y[w], 1 << l);
        Y[w + 1] = rm(Y[w + 1], 1 << l);
        int z = w + (g() & 1);
        function<P(P)> f = [&](P s) -> P {
          if (!s) return lf(l);
          if (s->l >= 0 || g() % 3 == 0) return mk(s, lf(l));
          return g() & 1 ? mk(f(s->a), s->b) : mk(s->a, f(s->b));
        };
        Y[z] = f(Y[z]);
      }
      if (same(Y)) continue;
      cnt++;
      int n = q + m;
      Po D = Dl(Y, m);
      double vv = 1e9;
      for (int i = 0; i < q; i++) {
        Q4 Z = RM(Y, 1 << i);
        Po E = Dl(Z, m), G;
        for (int k = 0; k <= DG; k++) G[k] = D[k] - E[k];
        for (int k = 1; k <= DG; k++) {
          int A = max(0, (3 * k + 2 - n + 1) / 2);
          if (val(G, k, A) < 0) {
            vm++;
            if (wm.empty())
              wm = "m=" + to_string(m) + " k=" + to_string(k) + " leaf" + to_string(i) + " " + str(Y[0]) + "~" + str(Y[1]) +
                   " | " + str(Y[2]) + "~" + str(Y[3]);
            break;
          }
        }
      }
      vector<pair<int, int>> ch;
      function<void(P)> fc = [&](P t) {
        if (!t || t->l >= 0) return;
        if (t->a->l >= 0 && t->b->l >= 0) ch.push_back({t->a->l, t->b->l});
        fc(t->a);
        fc(t->b);
      };
      fc(Y[0]);
      fc(Y[1]);
      for (auto& x : ch) {
        Q4 Z = RM(Y, (1 << x.first) | (1 << x.second));
        if (same(Z)) continue;
        Po E = Dl(Z, m), G;
        for (int k = 0; k <= DG; k++) G[k] = D[k] - E[k] - (k ? 2 * E[k - 1] : 0);
        for (int k = 1; k <= DG; k++) {
          int A = max(0, (3 * k + 3 - n + 1) / 2);
          LL v = val(G, k, A);
          double r = (double)v / max(1., (double)val(D, k, A));
          if (k > 1) vv = min(vv, r * (k == 2 ? n / 4. : 1));
          if (r < mj[k]) {
            mj[k] = r;
            wmj[k] = "m=" + to_string(m) + " ch" + to_string(x.first) + to_string(x.second) + " " + str(Y[0]) + "~" +
                     str(Y[1]) + " | " + str(Y[2]) + "~" + str(Y[3]);
          }
          if (v < 0) {
            vj++;
            if (wj.empty()) wj = "k=" + to_string(k) + " " + wmj[k];
          }
        }
      }
      if (vv <= cur + 0.01) {
        cur = vv;
        X = Y;
      }
    }
  }
  printf("q=%d pairs %lld cherry viol %lld %s leaf viol %lld %s\n", q, cnt, vj, wj.c_str(), vm, wm.c_str());
  for (int k = 1; k <= DG; k++) printf("  k=%d min gain/value %.4f %s\n", k, mj[k], wmj[k].c_str());
}
