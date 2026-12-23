// Matrix L(e,f) of inequality (I): cherry {i,j} of T sits at the root of T'', in S leaf i hangs on edge e and leaf j on
// edge f of S''. Test: is L conditionally negative definite (=> L(e,f)>=0 since L(e,e)=0)?  n=m+2 leaves. Modes: random
// / climb.
#include <bits/stdc++.h>
using namespace std;
typedef uint8_t u8;
int m, N;
mt19937_64 rg;
struct T {
  vector<array<int, 2>> c;
  int root;
};  // rooted binary, leaves 0..m-1, inner m..2m-2
string nw(const T& t, int v) { return v < m ? to_string(v) : "(" + nw(t, t.c[v][0]) + "," + nw(t, t.c[v][1]) + ")"; }
void attach(T& t, int x, int l, int id) {
  t.c[id] = {x, l};
  if (x == t.root)
    t.root = id;
  else
    for (int y = m; y < 2 * m - 1; y++)
      if (y != id)
        for (int& z : t.c[y])
          if (z == x) {
            z = id;
            return;
          }
}
T rnd() {
  T t;
  t.c.assign(2 * m - 1, {-1, -1});
  vector<int> p(m);
  iota(p.begin(), p.end(), 0);
  shuffle(p.begin(), p.end(), rg);
  t.root = p[0];
  vector<int> nd = {p[0]};
  for (int k = 1; k < m; k++) {
    int id = m + k - 1;
    attach(t, nd[rg() % nd.size()], p[k], id);
    nd.push_back(id);
    nd.push_back(p[k]);
  }
  return t;
}
void desc(const T& t, int v, vector<int>& o) {
  o.push_back(v);
  if (v >= m) {
    desc(t, t.c[v][0], o);
    desc(t, t.c[v][1], o);
  }
}
void spr(T& t) {  // prune random subtree v and regraft (rooted SPR)
  vector<int> all;
  desc(t, t.root, all);
  for (int tr = 0; tr < 50; tr++) {
    int v = all[rg() % all.size()];
    if (v == t.root) continue;
    int p = -1, g = -1;
    for (int y = m; y < 2 * m - 1; y++) {
      for (int z : t.c[y])
        if (z == v) p = y;
    }
    for (int y = m; y < 2 * m - 1; y++)
      for (int z : t.c[y])
        if (z == p) g = y;
    int s = t.c[p][0] == v ? t.c[p][1] : t.c[p][0];
    if (g < 0)
      t.root = s;
    else
      for (int& z : t.c[g])
        if (z == p) z = s;
    t.c[p] = {-1, -1};
    vector<int> o;
    desc(t, t.root, o);
    attach(t, o[rg() % o.size()], v, p);
    return;
  }
}
void swp(T& t) {
  int a = rg() % m, b = rg() % m;
  for (int y = m; y < 2 * m - 1; y++)
    for (int& z : t.c[y]) z = z == a ? b : z == b ? a : z;
}
typedef vector<u8> V;
int bit(int l, int y) { return l == 0 ? 0 : (y >> (l - 1) & 1); }
void tdata(const T& t, V& tau, V& st) {
  vector<V> s(2 * m - 1);
  tau.assign(N, 0);
  function<void(int)> f = [&](int v) {
    s[v].resize(N);
    if (v < m) {
      for (int y = 0; y < N; y++) s[v][y] = 1 << bit(v, y);
      return;
    }
    f(t.c[v][0]);
    f(t.c[v][1]);
    auto* a = s[t.c[v][0]].data();
    auto* b = s[t.c[v][1]].data();
    for (int y = 0; y < N; y++) {
      u8 i = a[y] & b[y], z = i == 0;
      tau[y] += z;
      s[v][y] = i | ((a[y] | b[y]) & (u8)-z);
    }
  };
  f(t.root);
  st = s[t.root];
}
struct SD {
  int E;
  vector<V> A, B, U;
};                      // pairs e<=f index, doubled g_a, g_b, and 2-sab-sba
SD sdata(const T& t) {  // edges of unrooted tree
  int M = 2 * m - 1;
  vector<vector<int>> adj(M);
  for (int y = m; y < M; y++)
    if (y != t.root)
      for (int z : t.c[y]) adj[y].push_back(z), adj[z].push_back(y);
  {
    int a = t.c[t.root][0], b = t.c[t.root][1];
    adj[a].push_back(b);
    adj[b].push_back(a);
  }
  vector<array<int, 2>> ed;
  for (int v = 0; v < M; v++)
    for (int w : adj[v])
      if (v < w) ed.push_back({v, w});
  int E = ed.size();
  map<array<int, 2>, int> id;
  for (int e = 0; e < E; e++) id[ed[e]] = id[{ed[e][1], ed[e][0]}] = e;
  SD R;
  R.E = E;
  R.A.assign(E * E, {});
  R.B = R.U = R.A;
  typedef array<V, 2> C2;
  auto edge = [&](C2& q) {
    for (int y = 0; y < N; y++) {
      u8 a = q[0][y], b = q[1][y];
      q[0][y] = min<u8>(a, b + 1);
      q[1][y] = min<u8>(b, a + 1);
    }
  };
  // up message: cost of side v (away from p) as function of colour of p-side point after crossing half edge
  map<array<int, 2>, C2> ms;
  function<C2&(int, int)> mg = [&](int v, int p) -> C2& {
    auto it = ms.find({v, p});
    if (it != ms.end()) return it->second;
    C2 q;
    if (v < m) {
      q[0].resize(N);
      q[1].resize(N);
      for (int y = 0; y < N; y++) {
        q[0][y] = bit(v, y) ? 50 : 0;
        q[1][y] = bit(v, y) ? 0 : 50;
      }
    } else {
      q[0].assign(N, 0);
      q[1].assign(N, 0);
      for (int w : adj[v])
        if (w != p) {
          C2& r = mg(w, v);
          for (int c = 0; c < 2; c++)
            for (int y = 0; y < N; y++) q[c][y] += r[c][y];
        }
    }
    edge(q);
    return ms[{v, p}] = q;
  };
  for (int e = 0; e < E; e++) {  // subdivision node u on e forced to colour cu ; F[cu][f][cv]
    int a = ed[e][0], b = ed[e][1];
    vector<array<C2, 2>> F(E);
    for (int cu = 0; cu < 2; cu++) {
      C2 q;
      for (int c = 0; c < 2; c++) {
        q[c].resize(N);
        for (int y = 0; y < N; y++) q[c][y] = c == cu ? mg(a, b)[c][y] + mg(b, a)[c][y] : 50;
      }
      F[e][cu] = q;
      for (int side = 0; side < 2; side++) {
        int v0 = side ? b : a,
            o = side ? a : b;  // walk into v0 with incoming message from u (including the other side)
        C2 in;
        for (int c = 0; c < 2; c++) {
          in[c].resize(N);
          for (int y = 0; y < N; y++) in[c][y] = (c == cu ? 0 : 1) + mg(o, v0)[cu][y];
        }
        function<void(int, int, const C2&)> go = [&](int v, int p, const C2& in) {
          if (v < m) return;
          for (int w : adj[v])
            if (w != p) {
              C2 x = in;
              for (int z : adj[v])
                if (z != p && z != w) {
                  C2& r = mg(z, v);
                  for (int c = 0; c < 2; c++)
                    for (int y = 0; y < N; y++) x[c][y] += r[c][y];
                }
              edge(x);
              C2 q = x;
              C2& r = mg(w, v);
              for (int c = 0; c < 2; c++)
                for (int y = 0; y < N; y++) q[c][y] += r[c][y];
              F[id[{v, w}]][cu] = q;
              go(w, v, x);
            }
        };
        go(v0, o, in);
      }
    }
    for (int f = e; f < E; f++) {
      V J[2][2];
      for (int ci = 0; ci < 2; ci++)
        for (int cj = 0; cj < 2; cj++) {
          J[ci][cj].assign(N, 99);
          if (f != e) {
            for (int cu = 0; cu < 2; cu++)
              for (int cv = 0; cv < 2; cv++) {
                u8 p = (cu != ci) + (cv != cj);
                u8* o = J[ci][cj].data();
                u8* q = F[f][cu][cv].data();
                for (int y = 0; y < N; y++) o[y] = min<u8>(o[y], q[y] + p);
              }
          } else
            for (int cu = 0; cu < 2; cu++)
              for (int w = 0; w < 2; w++) {
                u8 p = (cu != w) + (w != ci) + (w != cj);
                u8* o = J[ci][cj].data();
                u8* q = F[e][cu][cu].data();
                for (int y = 0; y < N; y++) o[y] = min<u8>(o[y], q[y] + p);
              }
        }
      V ga(N), gb(N), un(N);
      for (int y = 0; y < N; y++) {
        int aa = J[0][0][y], bb = J[1][1][y], ab = J[0][1][y], ba = J[1][0][y];
        int v = min(min(aa, bb), min(ab, ba));
        ga[y] = 2 * aa - min(aa, ab) - min(aa, ba);
        gb[y] = 2 * bb - min(bb, ab) - min(bb, ba);
        un[y] = 2 - (ab - v) - (ba - v);
      }
      R.A[e * E + f] = ga;
      R.B[e * E + f] = gb;
      R.U[e * E + f] = un;
    }
  }
  return R;
}
int K, Aa;
vector<double> co;
double W(int d) { return d >= 0 && d <= Aa ? co[d] : 0; }
void Lmat(const V& tau, const V& st, const SD& S, vector<double>& L) {
  int E = S.E;
  vector<float> wa(N), wb(N), wu(N);
  for (int y = 0; y < N; y++) {
    wa[y] = .5 * W(K - tau[y] - (st[y] == 2));
    wb[y] = .5 * W(K - tau[y] - (st[y] == 1));
    wu[y] = W(K - 1 - tau[y]);
  }
  L.assign(E * E, 0);
  vector<int> nz;
  for (int y = 0; y < N; y++)
    if (wa[y] || wb[y] || wu[y]) nz.push_back(y);
  for (int e = 0; e < E; e++)
    for (int f = e; f < E; f++) {
      auto* a = S.A[e * E + f].data();
      auto* b = S.B[e * E + f].data();
      auto* u = S.U[e * E + f].data();
      double s = 0;
      for (int y : nz) s += wa[y] * a[y] + wb[y] * b[y] - wu[y] * u[y];
      L[e * E + f] = L[f * E + e] = s;
    }
}
vector<double> eig(vector<double> A, int n) {
  for (int sw = 0; sw < 60; sw++) {
    double off = 0, di = 0;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) (i == j ? di : off) += A[i * n + j] * A[i * n + j];
    if (off <= 1e-22 * (di + 1e-300)) break;
    for (int p = 0; p < n; p++)
      for (int q = p + 1; q < n; q++) {
        double g = A[p * n + q];
        if (fabs(g) < 1e-300) continue;
        double th = (A[q * n + q] - A[p * n + p]) / (2 * g), t = (th >= 0 ? 1 : -1) / (fabs(th) + sqrt(th * th + 1)),
               c = 1 / sqrt(t * t + 1), s = t * c;
        for (int k = 0; k < n; k++) {
          double x = A[k * n + p], y = A[k * n + q];
          A[k * n + p] = c * x - s * y;
          A[k * n + q] = s * x + c * y;
        }
        for (int k = 0; k < n; k++) {
          double x = A[p * n + k], y = A[q * n + k];
          A[p * n + k] = c * x - s * y;
          A[q * n + k] = s * x + c * y;
        }
      }
  }
  vector<double> d(n);
  for (int i = 0; i < n; i++) d[i] = A[i * n + i];
  sort(d.begin(), d.end());
  return d;
}
// returns relative second smallest eigenvalue of -CLC (one zero always from the vector 1), and min offdiag L / max L
array<double, 3> ev(const vector<double>& L, int E) {
  vector<double> r(E, 0);
  double tot = 0, mx = 0, mn = 1e300;
  for (int i = 0; i < E; i++) {
    for (int j = 0; j < E; j++) {
      r[i] += L[i * E + j] / E;
      if (i != j) {
        mx = max(mx, fabs(L[i * E + j]));
        mn = min(mn, L[i * E + j]);
      }
    }
    tot += r[i] / E;
  }
  vector<double> G(E * E);
  for (int i = 0; i < E; i++)
    for (int j = 0; j < E; j++) G[i * E + j] = -.5 * (L[i * E + j] - r[i] - r[j] + tot);
  // shift the 1-direction up so that it does not hide a zero
  for (double& g : G) g += mx;
  auto d = eig(G, E);
  double dg = 0;
  for (int i = 0; i < E; i++) dg = max(dg, fabs(L[i * E + i]));
  return {d[0] / mx, mn / mx, dg / mx};
}
int main(int c, char** v) {
  string mode = v[1];
  m = atoi(v[2]) - 2;
  N = 1 << (m - 1);
  K = atoi(v[3]);
  Aa = atoi(v[4]);
  double sec = atof(v[5]);
  rg.seed(atoi(v[6]));
  double x = 1;
  for (int e = 0; e <= Aa; e++) {
    co.push_back(x);
    x = x * (Aa - e) / (e + 1) * 2;
  }
  int rho = m + 2 + 2 * Aa - 3 * K;
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  vector<double> L;
  V tau, st;
  long ne = 0, nl = 0, cnt = 0;
  double b0 = 9, b1 = 9;
  string ex0, ex1;
  if (mode == "rnd") {
    while (el() < sec) {
      T S = rnd();
      SD d = sdata(S);
      for (int r = 0; r < 30; r++) {
        T t = S;
        int q = rg() % 5;
        if (q == 4)
          t = rnd();
        else {
          for (int i = 0; i <= q; i++) rg() & 1 ? spr(t) : swp(t);
          if (rg() % 2) { /*reroot: attach point at random*/
          }
        }
        tdata(t, tau, st);
        Lmat(tau, st, d, L);
        auto w = ev(L, d.E);
        cnt++;
        ne += w[0] < -1e-6;
        nl += w[1] < -1e-6;
        if (w[2] > 1e-6) printf("DIAG %g\n", w[2]);
        if (w[0] < b0) {
          b0 = w[0];
          ex0 = nw(t, t.root) + " " + nw(S, S.root);
        }
        if (w[1] < b1) {
          b1 = w[1];
          ex1 = nw(t, t.root) + " " + nw(S, S.root);
        }
      }
    }
    printf("n%d k%d a%d rho%d: %ld matrices, notCND %ld, Lneg %ld, min eig %.5g %s, min L %.5g %s\n", m + 2, K, Aa, rho,
           cnt, ne, nl, b0, ex0.c_str(), b1, ex1.c_str());
  } else {  // climb: minimise eig (mode e) or min L (mode l)
    int w = mode == "l";
    double best = 9;
    string bs;
    long evn = 0;
    while (el() < sec) {
      T S = rnd(), t = rnd();
      SD d = sdata(S);
      tdata(t, tau, st);
      Lmat(tau, st, d, L);
      double cur = ev(L, d.E)[w];
      int bad = 0;
      while (bad < 60 && el() < sec) {
        bool ms = rg() % 3 == 0;
        T S2 = S, t2 = t;
        auto mv = [&](T& u) {
          int r = rg() % 4;
          if (r == 0)
            swp(u);
          else
            spr(u);
          if (r == 3) spr(u);
        };
        if (ms)
          mv(S2);
        else
          mv(t2);
        SD d2;
        if (ms) d2 = sdata(S2);
        tdata(t2, tau, st);
        Lmat(tau, st, ms ? d2 : d, L);
        double nx = ev(L, d.E)[w];
        evn++;
        if (nx < cur - 1e-12) {
          cur = nx;
          bad = 0;
        } else
          bad++;
        if (nx <= cur + 1e-12) {
          S = S2;
          t = t2;
          if (ms) d = d2;
        }
      }
      if (cur < best) {
        best = cur;
        printf("  %.6g %s %s\n", cur, nw(t, t.root).c_str(), nw(S, S.root).c_str());
        fflush(stdout);
        bs = nw(t, t.root) + " " + nw(S, S.root);
      }
    }
    printf("climb-%s n%d k%d a%d rho%d best %.6g  %s  (%ld)\n", mode.c_str(), m + 2, K, Aa, rho, best, bs.c_str(), evn);
  }
}
