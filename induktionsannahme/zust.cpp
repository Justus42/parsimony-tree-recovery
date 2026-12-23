// zust.cpp -- states of tree pairs at a cherry, exact integer polynomials in z.
//
// For a pair (T,S) on leaves 0..n-1 and a cherry {i,j} of T (T°, S° = T, S without i and j):
//   D  = Delta(T,S)  = sum_x z^t (s - t),  t = l(x,T), s = l(x,S), over all 2^n colourings x
//   E0, E1           = Delta(T°,S°) split by dec(y): dec = 1 iff exactly one colour of a new leaf at the
//                      cherry's place in T° is free; E0 + E1 = Delta(T°,S°)
//   L  = D - (2+2z) E0 - (1+3z) E1          (coupling term, lageanalyse/BERICHT.md section 1)
//   Q  = 2^(n-4) P_Q(T,S),  Qo = 2^(n-6) P_Q(T°,S°),  Qn = the part of Q from quartets that contain i or j,  P_Q = sum over quartets of T separated by one edge and
//        wrong in S of prod_B H_|B|(z),  H_d = X_d/2 + 2z X_(d-1)   (frage-neu/BERICHT.md section 2)
//        so that Delta_Q = 2z(1-z) P_Q.
// Modes:
//   zust all n out.bin       all pairs: T one tree per unrooted shape, S every labelled tree; writes the distinct
//                            state vectors (D,E0,E1,Q,Qo) with multiplicities, and one example pair per vector
//   zust file n out.bin      pairs "T S" (newick, leaves 0..n-1) from stdin, both orders T,S and S,T
// Output record: int32 header (n, len), then int64 multiplicity, int64 example index, then the coefficients.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long U;
typedef long long ll;
typedef vector<ll> Poly;

struct UT {  // unrooted binary tree, leaves 0..n-1, internal nodes n..2n-3
  int n;
  vector<vector<int>> a;
};

static string newick(const UT& t, int v, int p) {
  if (v < t.n) return to_string(v);
  vector<string> c;
  for (int w : t.a[v])
    if (w != p) c.push_back(newick(t, w, v));
  string r = "(";
  for (size_t i = 0; i < c.size(); i++) r += (i ? "," : "") + c[i];
  return r + ")";
}
static string newick(const UT& t) {  // rooted at the neighbour of leaf 0
  int r = t.a[0][0];
  vector<string> c = {"0"};
  for (int w : t.a[r])
    if (w != 0) c.push_back(newick(t, w, r));
  return "(" + c[0] + ",(" + c[1] + "," + c[2] + "))";
}

static UT parse(const string& s, int n) {
  UT t;
  t.n = n;
  t.a.assign(2 * n, {});
  int nx = n;
  size_t p = 0;
  function<int()> rd = [&]() -> int {
    if (s[p] == '(') {
      p++;
      vector<int> ch;
      while (true) {
        ch.push_back(rd());
        if (s[p] == ',') {
          p++;
          continue;
        }
        p++;  // ')'
        break;
      }
      int v = nx++;
      for (int c : ch) {
        t.a[v].push_back(c);
        t.a[c].push_back(v);
      }
      return v;
    }
    int x = 0;
    while (isdigit(s[p])) x = 10 * x + (s[p++] - '0');
    return x;
  };
  int r = rd();
  if (t.a[r].size() == 2) {  // suppress root of degree 2
    int x = t.a[r][0], y = t.a[r][1];
    for (auto& w : t.a[x])
      if (w == r) w = y;
    for (auto& w : t.a[y])
      if (w == r) w = x;
    t.a[r].clear();
    // relabel last internal node into r to keep nodes n..2n-3
    int last = nx - 1;
    if (last != r) {
      t.a[r] = t.a[last];
      for (int w : t.a[r])
        for (auto& q : t.a[w])
          if (q == last) q = r;
      t.a[last].clear();
    }
    nx--;
  }
  t.a.resize(2 * n - 2);
  return t;
}

// remove leaf set (sorted list), relabel remaining leaves in increasing order to 0..m-1
static UT removeLeaves(const UT& t, const vector<int>& del) {
  int n = t.n;
  vector<vector<int>> a = t.a;
  vector<char> dead(a.size(), 0);
  for (int l : del) {
    int c = a[l][0];
    dead[l] = 1;
    vector<int> o;
    for (int w : a[c])
      if (w != l) o.push_back(w);
    // c has degree 3 -> connect o[0]-o[1]
    for (auto& w : a[o[0]])
      if (w == c) w = o[1];
    for (auto& w : a[o[1]])
      if (w == c) w = o[0];
    dead[c] = 1;
    a[c].clear();
  }
  int m = n - del.size();
  vector<int> id(a.size(), -1);
  int k = 0;
  for (int v = 0; v < n; v++)
    if (!dead[v]) id[v] = k++;
  for (int v = n; v < (int)a.size(); v++)
    if (!dead[v]) id[v] = k++;
  UT r;
  r.n = m;
  r.a.assign(k, {});
  for (int v = 0; v < (int)a.size(); v++)
    if (!dead[v])
      for (int w : a[v]) r.a[id[v]].push_back(id[w]);
  return r;
}

// Fitch plan: postorder list of (node, child1, child2) rooted at leaf 0; top = neighbour of leaf 0
struct Plan {
  int n, top;
  vector<array<int, 3>> ord;
};
static Plan plan(const UT& t) {
  Plan P;
  P.n = t.n;
  P.top = t.a[0][0];
  function<void(int, int)> rec = [&](int v, int p) {
    if (v < t.n) return;
    int c[2], k = 0;
    for (int w : t.a[v])
      if (w != p) c[k++] = w;
    rec(c[0], v);
    rec(c[1], v);
    P.ord.push_back({v, c[0], c[1]});
  };
  rec(P.top, 0);
  return P;
}

// bit-sliced Fitch over all 2^n colourings; ev receives n-1 event vectors (cost +1 where set)
struct Fitch {
  int n, W;
  U tail;
  vector<U> lp;  // leaf patterns, n*W
  vector<U> Pp, Mm;
  void init(int n_) {
    n = n_;
    W = max(1, (1 << n) / 64);
    tail = n < 6 ? ((1ull << (1 << n)) - 1) : ~0ull;
    lp.assign((size_t)n * W, 0);
    static const U pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                             0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
    for (int v = 0; v < n; v++)
      for (int i = 0; i < W; i++) lp[(size_t)v * W + i] = (v < 6 ? pat[v] : (((i >> (v - 6)) & 1) ? ~0ull : 0)) & tail;
  }
  void run(const Plan& P, vector<U>& ev) {
    int N = 2 * n;
    Pp.assign((size_t)N * W, 0);
    Mm.assign((size_t)N * W, 0);
    for (int v = 0; v < n; v++)
      for (int i = 0; i < W; i++) {
        Pp[(size_t)v * W + i] = lp[(size_t)v * W + i];
        Mm[(size_t)v * W + i] = ~lp[(size_t)v * W + i] & tail;
      }
    ev.assign((size_t)(n - 1) * W, 0);
    int e = 0;
    for (auto& o : P.ord) {
      U *p = &Pp[(size_t)o[0] * W], *m = &Mm[(size_t)o[0] * W];
      U *p1 = &Pp[(size_t)o[1] * W], *m1 = &Mm[(size_t)o[1] * W], *p2 = &Pp[(size_t)o[2] * W], *m2 = &Mm[(size_t)o[2] * W];
      U* c = &ev[(size_t)e * W];
      for (int i = 0; i < W; i++) {
        U ip = p1[i] & p2[i], im = m1[i] & m2[i];
        U em = ~(ip | im) & tail;
        c[i] = em;
        p[i] = ip | (em & (p1[i] | p2[i]));
        m[i] = im | (em & (m1[i] | m2[i]));
      }
      e++;
    }
    // combine top with leaf 0
    {
      U *p1 = &Pp[(size_t)P.top * W], *m1 = &Mm[(size_t)P.top * W], *p2 = &Pp[0], *m2 = &Mm[0];
      U* c = &ev[(size_t)e * W];
      for (int i = 0; i < W; i++) c[i] = ~((p1[i] & p2[i]) | (m1[i] & m2[i])) & tail;
      e++;
    }
  }
  vector<int> values(const vector<U>& ev) {  // l(x) for every colouring
    vector<int> r((size_t)W * 64, 0);
    for (int e = 0; e < n - 1; e++)
      for (int i = 0; i < W; i++) {
        U a = ev[(size_t)e * W + i];
        while (a) {
          int b = __builtin_ctzll(a);
          r[i * 64 + b]++;
          a &= a - 1;
        }
      }
    if (n < 6) r.resize(1 << n);
    return r;
  }
};

// ---------- quartet weights ----------
static vector<Poly> XP, H2;  // X_d, 2H_d = X_d + 4z X_(d-1)
static Poly padd(Poly a, const Poly& b) {
  if (a.size() < b.size()) a.resize(b.size(), 0);
  for (size_t i = 0; i < b.size(); i++) a[i] += b[i];
  return a;
}
static Poly pmul(const Poly& a, const Poly& b) {
  Poly r(a.size() + b.size() - 1, 0);
  for (size_t i = 0; i < a.size(); i++)
    if (a[i])
      for (size_t j = 0; j < b.size(); j++) r[i + j] += a[i] * b[j];
  return r;
}
static Poly shiftz(const Poly& a, int s, ll f) {
  Poly r(a.size() + s, 0);
  for (size_t i = 0; i < a.size(); i++) r[i + s] = f * a[i];
  return r;
}
static void initPolys(int n) {
  XP = {{0}, {1}, {1}};
  for (int d = 3; d <= n + 1; d++) XP.push_back(padd(XP[d - 1], shiftz(XP[d - 2], 1, 2)));
  H2.assign(n + 2, {});
  H2[1] = {1};
  for (int d = 2; d <= n; d++) H2[d] = padd(XP[d], shiftz(XP[d - 1], 1, 4));
}
struct Quart {
  int a, b, c, d;
  Poly w;
};
// quartets ab|cd separated by exactly one edge of t, weights scaled by 2^(n-4); labels mapped by lab[]
static vector<Quart> quartets(const UT& t, const vector<int>& lab) {
  int n = t.n;
  vector<Quart> R;
  if (n < 4) return R;
  function<int(int, int)> sz = [&](int v, int p) -> int {
    if (v < n) return 1;
    int s = 0;
    for (int x : t.a[v])
      if (x != p) s += sz(x, v);
    return s;
  };
  // pr: leaves below v (coming from p) with weight prod 2H(sibling) and count of factors
  function<void(int, int, Poly, int, vector<tuple<int, Poly, int>>&)> pr = [&](int v, int p, Poly w, int h,
                                                                           vector<tuple<int, Poly, int>>& o) {
    if (v < n) {
      o.push_back({v, w, h});
      return;
    }
    int c[2], k = 0;
    for (int x : t.a[v])
      if (x != p) c[k++] = x;
    pr(c[0], v, pmul(w, H2[sz(c[1], v)]), h + 1, o);
    pr(c[1], v, pmul(w, H2[sz(c[0], v)]), h + 1, o);
  };
  for (int v = n; v < (int)t.a.size(); v++)
    for (int w : t.a[v])
      if (w > v) {
        vector<tuple<int, Poly, int>> b[4];
        int q = 0;
        for (int x : t.a[v])
          if (x != w) pr(x, v, {1}, 0, b[q++]);
        for (int x : t.a[w])
          if (x != v) pr(x, w, {1}, 0, b[q++]);
        for (auto& A : b[0])
          for (auto& B : b[1])
            for (auto& C : b[2])
              for (auto& D : b[3]) {
                Poly p = pmul(pmul(get<1>(A), get<1>(B)), pmul(get<1>(C), get<1>(D)));
                int h = get<2>(A) + get<2>(B) + get<2>(C) + get<2>(D);
                for (auto& x : p) x <<= (n - 4 - h);
                R.push_back({lab[get<0>(A)], lab[get<0>(B)], lab[get<0>(C)], lab[get<0>(D)], p});
              }
      }
  return R;
}
static vector<vector<int>> distances(const UT& t) {
  int n = t.n;
  vector<vector<int>> d(n, vector<int>(n));
  vector<int> dd(t.a.size());
  for (int s = 0; s < n; s++) {
    vector<pair<int, int>> st = {{s, -1}};
    dd[s] = 0;
    while (!st.empty()) {
      auto [v, p] = st.back();
      st.pop_back();
      if (v < n) d[s][v] = dd[v];
      for (int x : t.a[v])
        if (x != p) {
          dd[x] = dd[v] + 1;
          st.push_back({x, v});
        }
    }
  }
  return d;
}
static Poly Qsum(const vector<Quart>& qs, const vector<vector<int>>& d) {
  Poly r;
  for (auto& q : qs) {
    int x = d[q.a][q.b] + d[q.c][q.d];
    if (!(x < d[q.a][q.c] + d[q.b][q.d] && x < d[q.a][q.d] + d[q.b][q.c])) r = padd(r, q.w);
  }
  return r;
}

// ---------- per-T data ----------
struct Cherry {
  int i, j;
  UT To;
  vector<U> mask0, mask1;  // y-space masks, (t°=m) x dec, index m*Wo
  int Wo;
  vector<Quart> qo, qn;  // quartets of T°; quartets of T that contain i or j
};
struct TData {
  UT T;
  int n, W;
  vector<U> maskT;  // t = m, index m*W
  vector<Quart> q;
  vector<Cherry> ch;
};

static TData prepT(const UT& T) {
  TData D;
  D.T = T;
  int n = D.n = T.n;
  Fitch F;
  F.init(n);
  D.W = F.W;
  vector<U> ev;
  F.run(plan(T), ev);
  vector<int> tv = F.values(ev);
  D.maskT.assign((size_t)(n + 1) * F.W, 0);
  for (size_t x = 0; x < tv.size(); x++) D.maskT[(size_t)tv[x] * F.W + x / 64] |= 1ull << (x % 64);
  vector<int> id(n);
  iota(id.begin(), id.end(), 0);
  D.q = quartets(T, id);
  // cherries
  for (int v = n; v < (int)T.a.size(); v++) {
    vector<int> l;
    for (int w : T.a[v])
      if (w < n) l.push_back(w);
    if (l.size() >= 2)
      for (size_t x = 0; x < l.size(); x++)
        for (size_t y = x + 1; y < l.size(); y++) {
          Cherry C;
          C.i = min(l[x], l[y]);
          C.j = max(l[x], l[y]);
          C.To = removeLeaves(T, {C.i, C.j});
          int m = n - 2;
          vector<int> lab;
          for (int u = 0; u < n; u++)
            if (u != C.i && u != C.j) lab.push_back(u);
          C.qo = quartets(C.To, lab);
          for (auto& q : D.q)
            if (q.a == C.i || q.b == C.i || q.c == C.i || q.d == C.i || q.a == C.j || q.b == C.j || q.c == C.j || q.d == C.j)
              C.qn.push_back(q);
          Fitch Fo;
          Fo.init(m);
          C.Wo = Fo.W;
          vector<U> evo;
          Fo.run(plan(C.To), evo);
          vector<int> to = Fo.values(evo);
          C.mask0.assign((size_t)(m + 1) * Fo.W, 0);
          C.mask1 = C.mask0;
          for (size_t y = 0; y < to.size(); y++) {
            // x(y,c,c)
            size_t x0 = 0;
            for (int k = 0; k < m; k++)
              if (y >> k & 1) x0 |= 1ull << lab[k];
            size_t x1 = x0 | (1ull << C.i) | (1ull << C.j);
            int d0 = tv[x0] - to[y], d1 = tv[x1] - to[y];
            if (min(d0, d1) != 0 || max(d0, d1) > 1) {
              fprintf(stderr, "dec error\n");
              exit(1);
            }
            int dec = d0 != d1;
            (dec ? C.mask1 : C.mask0)[(size_t)to[y] * Fo.W + y / 64] |= 1ull << (y % 64);
          }
          D.ch.push_back(C);
        }
  }
  return D;
}

static Poly leadPoly(const vector<U>& ev, const vector<U>& mask, int n, int W) {
  Poly r(n + 1, 0);
  for (int m = 0; m <= n; m++) {
    const U* M = &mask[(size_t)m * W];
    ll cnt = 0, s = 0;
    for (int i = 0; i < W; i++) cnt += __builtin_popcountll(M[i]);
    if (!cnt) continue;
    for (int e = 0; e < n - 1; e++) {
      const U* c = &ev[(size_t)e * W];
      for (int i = 0; i < W; i++) s += __builtin_popcountll(c[i] & M[i]);
    }
    r[m] = s - (ll)m * cnt;
  }
  return r;
}

// record: D (n+1), E0 (n-1), E1 (n-1), Q (n+1), Qo (n+1), Qn (n+1)  -> fixed length 6n+4
static int recLen(int n) { return 6 * n + 4; }
static void fill(vector<ll>& v, size_t off, const Poly& p, size_t len) {
  for (size_t i = 0; i < len; i++) v[off + i] = i < p.size() ? p[i] : 0;
  for (size_t i = len; i < p.size(); i++)
    if (p[i]) {
      fprintf(stderr, "degree overflow\n");
      exit(1);
    }
}

struct VecHash {
  size_t operator()(const vector<ll>& v) const {
    size_t h = 1469598103934665603ull;
    for (ll x : v) h = (h ^ (size_t)x) * 1099511628211ull;
    return h;
  }
};

struct Acc {
  unordered_map<vector<ll>, pair<ll, ll>, VecHash> M;  // -> (mult, example id = state id)
  vector<pair<string, string>> ex;
  unordered_map<vector<ll>, ll, VecHash> P;            // sorted state ids of the cherries of one pair -> mult
};

static void doPair(const TData& D, const UT& S, Acc& A, Fitch& F, map<int, Fitch>& Fo, bool keepEx) {
  int n = D.n;
  vector<U> ev;
  F.run(plan(S), ev);
  Poly Dp = leadPoly(ev, D.maskT, n, D.W);
  auto dist = distances(S);
  Poly Q = Qsum(D.q, dist);
  vector<ll> ids;
  for (auto& C : D.ch) {
    UT So = removeLeaves(S, {C.i, C.j});
    auto& fo = Fo[n - 2];
    if (fo.n != n - 2) fo.init(n - 2);
    vector<U> evo;
    fo.run(plan(So), evo);
    Poly E0 = leadPoly(evo, C.mask0, n - 2, C.Wo), E1 = leadPoly(evo, C.mask1, n - 2, C.Wo);
    Poly Qo = Qsum(C.qo, dist), Qn = Qsum(C.qn, dist);
    vector<ll> v(recLen(n));
    fill(v, 0, Dp, n + 1);
    fill(v, n + 1, E0, n - 1);
    fill(v, 2 * n, E1, n - 1);
    fill(v, 3 * n - 1, Q, n + 1);
    fill(v, 4 * n, Qo, n + 1);
    fill(v, 5 * n + 1, Qn, n + 1);
    auto it = A.M.find(v);
    if (it == A.M.end()) {
      ll id = A.ex.size();
      A.ex.push_back({newick(D.T), newick(S) + " " + to_string(C.i) + "," + to_string(C.j)});
      A.M.emplace(v, make_pair(1LL, id));
      ids.push_back(id);
    } else {
      it->second.first++;
      ids.push_back(it->second.second);
    }
  }
  sort(ids.begin(), ids.end());
  A.P[ids]++;
}

static string shapeKey(const UT& t) {
  int n = t.n;
  function<string(int, int)> f = [&](int v, int p) -> string {
    vector<string> x;
    for (int w : t.a[v])
      if (w != p) x.push_back(f(w, v));
    if (x.empty()) return "x";
    sort(x.begin(), x.end());
    string r = "(";
    for (auto& y : x) r += y;
    return r + ")";
  };
  string b;
  for (int v = n; v < (int)t.a.size(); v++) {
    string y = f(v, -1);
    if (b.empty() || y < b) b = y;
  }
  return b;
}

// enumerate all labelled trees with n leaves
static void allTrees(int n, const function<void(const UT&)>& cb) {
  UT t;
  t.n = n;
  t.a.assign(2 * n - 2, {});
  // star 0,1,2 at node n
  for (int l = 0; l < 3; l++) {
    t.a[n].push_back(l);
    t.a[l].push_back(n);
  }
  function<void(int)> rec = [&](int l) {
    if (l == n) {
      cb(t);
      return;
    }
    int c = n + l - 2;
    // edges: (v,w) with v<w
    vector<pair<int, int>> E;
    for (int v = 0; v < c; v++)
      for (int w : t.a[v])
        if (v < w) E.push_back({v, w});
    for (auto [v, w] : E) {
      for (auto& x : t.a[v])
        if (x == w) x = c;
      for (auto& x : t.a[w])
        if (x == v) x = c;
      t.a[c] = {v, w, l};
      t.a[l] = {c};
      rec(l + 1);
      for (auto& x : t.a[v])
        if (x == c) x = w;
      for (auto& x : t.a[w])
        if (x == c) x = v;
      t.a[c].clear();
      t.a[l].clear();
    }
  };
  rec(3);
}

static void writeOut(const string& fn, int n, Acc& A) {
  FILE* f = fopen(fn.c_str(), "wb");
  int hdr[2] = {n, recLen(n)};
  fwrite(hdr, sizeof hdr, 1, f);
  ll cnt = A.M.size();
  fwrite(&cnt, sizeof cnt, 1, f);
  for (auto& [v, mi] : A.M) {
    fwrite(&mi.first, sizeof(ll), 1, f);
    fwrite(&mi.second, sizeof(ll), 1, f);
    fwrite(v.data(), sizeof(ll), v.size(), f);
  }
  fclose(f);
  FILE* h = fopen((fn + ".pairs").c_str(), "wb");
  ll pc = A.P.size();
  fwrite(&pc, sizeof pc, 1, h);
  for (auto& [ids, m] : A.P) {
    ll len = ids.size();
    fwrite(&m, sizeof m, 1, h);
    fwrite(&len, sizeof len, 1, h);
    fwrite(ids.data(), sizeof(ll), len, h);
  }
  fclose(h);
  FILE* g = fopen((fn + ".ex").c_str(), "w");
  for (auto& e : A.ex) fprintf(g, "%s %s\n", e.first.c_str(), e.second.c_str());
  fclose(g);
}

int main(int ac, char** av) {
  string mode = av[1];
  int n = atoi(av[2]);
  string out = av[3];
  initPolys(n + 2);
  Acc A;
  if (mode == "all") {
    // shapes
    vector<UT> reps;
    set<string> seen;
    allTrees(n, [&](const UT& t) {
      if (seen.insert(shapeKey(t)).second) reps.push_back(t);
    });
    fprintf(stderr, "n=%d shapes %zu\n", n, reps.size());
    int nt = 4;
    vector<Acc> acc(nt);
    vector<thread> th;
    atomic<ll> pairs{0};
    for (int r = 0; r < nt; r++)
      th.emplace_back([&, r] {
        Fitch F;
        F.init(n);
        map<int, Fitch> Fo;
        for (size_t s = r; s < reps.size(); s += nt) {
          TData D = prepT(reps[s]);
          allTrees(n, [&](const UT& S) {
            doPair(D, S, acc[r], F, Fo, true);
            pairs++;
          });
        }
      });
    for (auto& x : th) x.join();
    // merge
    for (int r = 0; r < nt; r++) {
      vector<ll> remap(acc[r].ex.size());
      for (auto& [v, mi] : acc[r].M) {
        ll id = mi.second;
        auto it = A.M.find(v);
        if (it == A.M.end()) {
          ll nid = A.ex.size();
          A.ex.push_back(acc[r].ex[id]);
          A.M.emplace(v, make_pair(mi.first, nid));
          remap[id] = nid;
        } else {
          it->second.first += mi.first;
          remap[id] = it->second.second;
        }
      }
      acc[r].M.clear();
      for (auto& [ids, m] : acc[r].P) {
        vector<ll> g;
        for (ll x : ids) g.push_back(remap[x]);
        sort(g.begin(), g.end());
        A.P[g] += m;
      }
      acc[r].P.clear();
    }
    fprintf(stderr, "pairs %lld distinct states %zu\n", (ll)pairs, A.M.size());
  } else {
    string a, b;
    Fitch F;
    F.init(n);
    map<int, Fitch> Fo;
    while (cin >> a >> b) {
      if ((int)count(a.begin(), a.end(), ',') + 1 != n) continue;
      UT T = parse(a, n), S = parse(b, n);
      TData D1 = prepT(T);
      doPair(D1, S, A, F, Fo, true);
      TData D2 = prepT(S);
      doPair(D2, T, A, F, Fo, true);
    }
    fprintf(stderr, "distinct states %zu\n", A.M.size());
  }
  writeOut(out, n, A);
}
