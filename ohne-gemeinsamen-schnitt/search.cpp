// Annealing over pairs of trees (T, S): smallest margin of T. A search, not a proof.
// usage: search n k seconds goal seed class start
//   goal   E = sum_{t=k} (s-k);  X = H'(1)/H(1) - (n-5)/3;
//          rule = largest gain (E(S) - E(S'))/|A_k| over the cherries {i,j} of T, where S' is S with i moved next to j or j next
//          to i (for a cherry containing leaf n-1 only the other leaf is moved)
//   class  A = no common nontrivial split;  B = every common split has equal trees on at least one side
//   start  random | far (caterpillar with one leaf moved from one end to the other)
// Leaf n-1 has colour a in all colourings, so counts inside are halves; printed E is the full count. Needs 7 <= n <= 32.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint64_t u64;
typedef vector<u64> V;
int n, k, mode;
bool rulemode = false;
size_t Nw;
struct Tree {
  int l[40], r[40], p[40], root;
};  // nodes 0..n-2 leaves, n-1..2n-4 inner; root leaf n-1 attached above root
int NN() { return 2 * n - 3; }
static vector<V> leafp;
void init() {
  Nw = max<size_t>(1, (size_t(1) << (n - 1)) / 64);
  leafp.assign(n - 1, V(Nw));
  static const u64 b[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                           0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  for (int i = 0; i < n - 1; i++)
    for (size_t w = 0; w < Nw; w++) leafp[i][w] = i < 6 ? b[i] : ((w >> (i - 6)) & 1 ? ~0ull : 0);
}
typedef mt19937_64 R;
Tree rnd(R& g, int shape) {
  Tree t;
  vector<int> a(n - 1);
  iota(a.begin(), a.end(), 0);
  shuffle(a.begin(), a.end(), g);
  int nx = n - 1;
  while (a.size() > 1) {
    int i, j;
    if (shape == 1) {
      i = 0;
      j = 1;
    } else {
      i = g() % a.size();
      do j = g() % a.size();
      while (j == i);
    }
    int x = a[i], y = a[j];
    t.l[nx] = x;
    t.r[nx] = y;
    t.p[x] = t.p[y] = nx;
    a[i] = nx;
    a.erase(a.begin() + j);
    nx++;
  }
  t.root = a[0];
  t.p[t.root] = -1;
  return t;
}
void post(const Tree& t, vector<int>& o) {
  o.clear();
  vector<int> st{t.root};
  while (st.size()) {
    int v = st.back();
    st.pop_back();
    if (v >= n - 1) {
      o.push_back(v);
      st.push_back(t.l[v]);
      st.push_back(t.r[v]);
    }
  }
  reverse(o.begin(), o.end());
}
void clusters(const Tree& t, vector<unsigned>& c) {
  vector<int> o;
  post(t, o);
  vector<unsigned> m(NN());
  for (int i = 0; i < n - 1; i++) m[i] = 1u << i;
  c.clear();
  for (int v : o) {
    m[v] = m[t.l[v]] | m[t.r[v]];
    if (v != t.root) c.push_back(m[v]);
  }
  sort(c.begin(), c.end());
}
int common(const Tree& a, const Tree& b) {
  vector<unsigned> x, y, z;
  clusters(a, x);
  clusters(b, y);
  set_intersection(x.begin(), x.end(), y.begin(), y.end(), back_inserter(z));
  return z.size();
}
bool blockclass = false;
// number of common splits with a difference on both sides
int bad(const Tree& a, const Tree& b) {
  vector<unsigned> x, y, z;
  clusters(a, x);
  clusters(b, y);
  set_intersection(x.begin(), x.end(), y.begin(), y.end(), back_inserter(z));
  int r = 0;
  vector<unsigned> d;
  set_difference(x.begin(), x.end(), y.begin(), y.end(), back_inserter(d));
  if (d.empty()) return 99;
  for (unsigned c : z) {
    bool in = false, out = false;
    for (unsigned u : d) ((u & ~c) == 0 ? in : out) = true;
    r += in && out;
  }
  return r;
}
int crit(const Tree& a, const Tree& b) { return blockclass ? bad(a, b) : common(a, b); }
struct Ev {
  vector<V> A, B;
  vector<V> lev;
  vector<long> cnt;
  vector<int> o;
  V conf;
  Ev() : A(NN(), V(Nw)), B(NN(), V(Nw)), conf(Nw) {
    for (int i = 0; i < n - 1; i++)
      for (size_t w = 0; w < Nw; w++) {
        B[i][w] = leafp[i][w];
        A[i][w] = ~leafp[i][w];
      }
  }
  template <class F>
  void run(const Tree& t, F f) {
    post(t, o);
    for (int v : o) {
      const u64 *a = A[t.l[v]].data(), *b = B[t.l[v]].data(), *c = A[t.r[v]].data(), *d = B[t.r[v]].data();
      u64 *x = A[v].data(), *y = B[v].data(), *z = conf.data();
      for (size_t w = 0; w < Nw; w++) {
        u64 p = a[w] & c[w], q = b[w] & d[w], e = ~(p | q);
        z[w] = e;
        x[w] = p | e;
        y[w] = q | e;
      }
      f(conf);
    }
    const u64* x = A[t.root].data();
    u64* z = conf.data();
    for (size_t w = 0; w < Nw; w++) z[w] = ~x[w];
    f(conf);
  }
  void setT(const Tree& t) {
    vector<V> bit(5, V(Nw, 0));
    run(t, [&](const V& c) {
      for (size_t w = 0; w < Nw; w++) {
        u64 x = c[w];
        for (int i = 0; i < 5 && x; i++) {
          u64 y = bit[i][w] & x;
          bit[i][w] ^= x;
          x = y;
        }
      }
    });
    int m = n / 2 + 1;
    lev.assign(m, V(Nw));
    cnt.assign(m, 0);
    for (int j = 0; j < m; j++)
      for (size_t w = 0; w < Nw; w++) {
        u64 x = ~0ull;
        for (int i = 0; i < 5; i++) x &= (j >> i & 1) ? bit[i][w] : ~bit[i][w];
        lev[j][w] = x;
        cnt[j] += __builtin_popcountll(x);
      }
  }
  vector<long> levelsum(const Tree& s) {
    vector<long> r(lev.size(), 0);
    int top = mode < 2 ? k + 1 : (int)lev.size();
    run(s, [&](const V& c) {
      for (int j = (mode == 0 ? k : 0); j < top; j++) {
        long q = 0;
        const u64 *l = lev[j].data(), *d = c.data();
        for (size_t w = 0; w < Nw; w++) q += __builtin_popcountll(l[w] & d[w]);
        r[j] += q;
      }
    });
    for (int j = 0; j < top; j++) r[j] -= j * cnt[j];
    return r;
  }
  double val(const Tree& s) {
    auto d = levelsum(s);
    if (mode == 0) return d[k];
    if (mode == 1) {
      double h = 0;
      for (int j = 0; j < k; j++) h += d[j];
      return h > 0 ? n * d[k] / h : 1e9;
    }
    double h = 0, H = 0, H1 = 0;
    for (size_t j = 0; j < d.size(); j++) {
      h += d[j];
      H += h;
      H1 += j * h;
    }
    return H1 / H - (n - 5) / 3.;
  }
};
void regraft(Tree& t, int v, int e) {  // put subtree v next to e (e=-1: next to the root leaf)
  int p = t.p[v], s = t.l[p] == v ? t.r[p] : t.l[p];
  if (e < 0 && p == t.root) return;
  if (e == s) return;
  int q = t.p[p];
  t.p[s] = q;
  if (q < 0)
    t.root = s;
  else
    (t.l[q] == p ? t.l[q] : t.r[q]) = s;
  if (e < 0) e = t.root;
  int f = t.p[e];
  t.p[p] = f;
  if (f < 0)
    t.root = p;
  else
    (t.l[f] == e ? t.l[f] : t.r[f]) = p;
  t.l[p] = e;
  t.r[p] = v;
  t.p[e] = p;
  t.p[v] = p;
}
// largest gain (E(S)-E(S'))/|A_k| over all cherries {i,j} of T and S' = S with one of i, j moved next to the other
double rule(Ev& E, const Tree& T, const Tree& S) {
  double e = E.val(S), b = -1e9;
  auto tr = [&](int v, int x) {
    Tree Z = S;
    regraft(Z, v, x);
    b = max(b, (e - E.val(Z)) / E.cnt[k]);
  };
  for (int v = n - 1; v < NN(); v++) {
    int i = T.l[v], j = T.r[v];
    if (i < n - 1 && j < n - 1) {
      tr(i, j);
      tr(j, i);
    }
  }
  if (T.l[T.root] < n - 1) tr(T.l[T.root], -1);
  if (T.r[T.root] < n - 1) tr(T.r[T.root], -1);
  return b;
}
bool anc(const Tree& t, int a, int v) {
  while (v != -1) {
    if (v == a) return true;
    v = t.p[v];
  }
  return false;
}
void spr(Tree& t, R& g) {
  for (;;) {
    int v = g() % NN();
    if (v == t.root) continue;
    int p = t.p[v], s = t.l[p] == v ? t.r[p] : t.l[p];
    int e = g() % NN();
    if (anc(t, v, e) || e == p || e == s) continue;
    int q = t.p[p];
    t.p[s] = q;
    if (q < 0)
      t.root = s;
    else
      (t.l[q] == p ? t.l[q] : t.r[q]) = s;
    int f = t.p[e];
    t.p[p] = f;
    if (f < 0)
      t.root = p;
    else
      (t.l[f] == e ? t.l[f] : t.r[f]) = p;
    t.l[p] = e;
    t.r[p] = v;
    t.p[e] = p;
    t.p[v] = p;
    return;
  }
}
void swp(Tree& t, R& g) {
  for (;;) {
    int a = g() % (n - 1), b = g() % (n - 1), pa = t.p[a], pb = t.p[b];
    if (a == b || pa == pb) continue;
    (t.l[pa] == a ? t.l[pa] : t.r[pa]) = b;
    (t.l[pb] == b ? t.l[pb] : t.r[pb]) = a;
    t.p[a] = pb;
    t.p[b] = pa;
    return;
  }
}
string str(const Tree& t, int v) { return v < n - 1 ? to_string(v) : "(" + str(t, t.l[v]) + "," + str(t, t.r[v]) + ")"; }
int main(int c, char** v) {
  n = atoi(v[1]);
  k = atoi(v[2]);
  double sec = atof(v[3]);
  string goal = v[4];
  mode = goal == "X" ? 2 : 0;
  rulemode = goal == "rule";
  int seed = atoi(v[5]), mc = 0;
  blockclass = c > 6 && v[6][0] == 'B';
  if (n < 7 || n > 32) return 1;
  init();
  double best = 1e18;
  Tree bT, bS;
  long evals = 0, runs = 0;
  bool start = c > 7 && string(v[7]) == "far";
  double t0 = omp_get_wtime();
#pragma omp parallel
  {
    R g(seed * 1000 + omp_get_thread_num());
    Ev E;
    uniform_real_distribution<double> U;
    while (omp_get_wtime() - t0 < sec) {
      Tree T = rnd(g, start || g() % 3 == 0), S = T;
      if (start) {
        regraft(S, S.l[n - 1], -1);
      }
      int tries = 0;
      if (!start)
        for (int i = 0; i < 3; i++) spr(S, g);
      while (crit(T, S) > mc && tries++ < 2000) spr(S, g);
      if (crit(T, S) > mc) continue;
      E.setT(T);
      double cur = rulemode ? rule(E, T, S) : E.val(S);
      double temp0 = rulemode ? .02 : mode == 0 ? .15 * fabs(cur) : mode == 1 ? .3 : .03;
      int steps = n >= 18 ? 3000 : 6000;
      long ev = 0;
      for (int i = 0; i < steps && omp_get_wtime() - t0 < sec; i++) {
        double te = temp0 * pow(1 - (double)i / steps, 2) + 1e-9;
        Tree T1 = T, S1 = S;
        bool ch = g() % 4 == 0;
        Tree& Z = ch ? T1 : S1;
        if (g() % 3 == 0)
          swp(Z, g);
        else
          spr(Z, g);
        if (crit(T1, S1) > mc) continue;
        if (ch) E.setT(T1);
        double x = rulemode ? rule(E, T1, S1) : E.val(S1);
        ev++;
        if (x <= cur || U(g) < exp((cur - x) / te)) {
          cur = x;
          T = T1;
          S = S1;
#pragma omp critical
          if (x < best) {
            best = x;
            bT = T;
            bS = S;
          }
        } else if (ch)
          E.setT(T);
      }
#pragma omp atomic
      evals += ev;
#pragma omp atomic
      runs++;
    }
  }
  mode = 1;
  Ev E;
  E.setT(bT);
  auto d = E.levelsum(bS);
  double h = 0;
  for (int j = 0; j < k; j++) h += d[j];
  double r = n * d[k] / h;
  long e = d[k];
  mode = 2;
  E.setT(bT);
  double X = E.val(bS);
  printf("n=%d k=%d goal=%s class %s: best %.5f | E=%ld E/|A_k|=%.4f r=n*E/h=%.3f X=%.4f | %ld runs %ld evals\n  T=%s\n  S=%s\n",
         n, k, v[4], blockclass ? "B" : "A", best, 2 * e, (double)e / E.cnt[k], r, X, runs, evals, str(bT, bT.root).c_str(),
         str(bS, bS.root).c_str());
}
