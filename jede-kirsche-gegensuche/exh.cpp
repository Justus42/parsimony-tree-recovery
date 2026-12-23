// All pairs with n single leaves: every shape of T, every S. J* for every cherry of T, M* for every leaf, k = 1..KX with
// the smallest a. Bit-sliced Fitch; a removed leaf is skipped in the pass (its colour then only doubles the counts).
// usage: exh n cJ cM sym part parts [doM]     range n+2a >= 3k+c;  sym=1: S only up to swapping the two leaves of a cherry
//                                      of T (ties are counted twice)
#include "eng.h"
const int KX = 40, MW = 64;
int n, W, B, K;
alignas(64) U pp[40][MW], mm[40][MW], pln[4][MW];
Tr S;
int gone;  // bit mask of removed leaves
static inline void addp(const U* q) {
  for (int i = 0; i < W; i++) {
    U a = pln[0][i], b = pln[1][i], c = pln[2][i], x = q[i], z = a & x, w = b & z;
    pln[0][i] = a ^ x, pln[1][i] = b ^ z, pln[2][i] = c ^ w;
  }
}
int rec(const Tr& t, int v) {  // returns index of planes or -1
  if (v < n) return gone >> v & 1 ? -1 : v;
  int a = rec(t, t.c[v][0]), b = rec(t, t.c[v][1]);
  if (a < 0) return b;
  if (b < 0) return a;
  const U *p1 = pp[a], *m1 = mm[a], *p2 = pp[b], *m2 = mm[b];
  U *P = pp[v], *M = mm[v];
  for (int i = 0; i < W; i++) {
    U q = (p1[i] & m2[i]) | (m1[i] & p2[i]);
    P[i] = (p1[i] | p2[i]) & ~q, M[i] = (m1[i] | m2[i]) & ~q;
    U a = pln[0][i], b = pln[1][i], c = pln[2][i], z = a & q, w = b & z;
    pln[0][i] = a ^ q, pln[1][i] = b ^ z, pln[2][i] = c ^ w;
  }
  return v;
}
void run(const Tr& t, int g) {
  gone = g;
  memset(pln, 0, sizeof pln);
  int r = rec(t, t.root);
  if (!(g >> (n - 1) & 1)) addp(mm[r]);
}
struct Lev {  // levels of T without the leaves g
  int g;
  alignas(64) U m[8][MW];
  long long cnt[8];
  double M[KX + 1][8];  // coefficient k as a linear form in D_1..D_7
};
Coef CF;
void prep(const Tr& T, int g, int c, int b, int m, Lev& L) {
  L.g = g;
  run(T, g);
  for (int k = 0; k < 8; k++) {
    L.cnt[k] = 0;
    for (int i = 0; i < W; i++) {
      U z = (pln[0][i] ^ (k & 1 ? 0 : ~0ull)) & (pln[1][i] ^ (k & 2 ? 0 : ~0ull)) & (pln[2][i] ^ (k & 4 ? 0 : ~0ull));
      if (n - 1 < 6) z &= (1ull << (1 << (n - 1))) - 1;
      L.m[k][i] = z;
      L.cnt[k] += __builtin_popcountll(z);
    }
  }
  int r = __builtin_popcount(g);
  double f = r == 0 ? 2 : r == 1 ? 1 : 0.5;
  for (int l = 1; l < 8; l++) {
    Prof p;
    p.n = m;
    memset(p.a, 0, sizeof p.a);
    p.a[l] = l <= m / 2 ? f : 0;
    vector<double> v;
    CF.eval(p, n, c, b, v);
    for (int k = 1; k <= KX; k++) L.M[k][l] = v[k];
  }
}
void value(const Lev& L, double* out) {
  run(S, L.g);
  double D[8];
  int lim = K;
  for (int k = 1; k <= lim; k++) {
    long long q0 = 0, q1 = 0, q2 = 0;
    for (int i = 0; i < W; i++) {
      U z = L.m[k][i];
      q0 += __builtin_popcountll(z & pln[0][i]);
      q1 += __builtin_popcountll(z & pln[1][i]);
      q2 += __builtin_popcountll(z & pln[2][i]);
    }
    D[k] = q0 + 2 * q1 + 4 * q2 - k * L.cnt[k];
  }
  for (int k = 1; k <= KX; k++) {
    double s = 0;
    for (int l = 1; l <= lim; l++) s += L.M[k][l] * D[l];
    out[k] = s;
  }
}
int main(int ac, char** av) {
  n = atoi(av[1]);
  int cJ = atoi(av[2]), cM = atoi(av[3]), sym = atoi(av[4]), part = atoi(av[5]), parts = atoi(av[6]), doM = ac > 7 ? atoi(av[7]) : 1;
  W = n - 1 <= 6 ? 1 : 1 << (n - 7);
  assert(W <= MW && n <= 13);
  K = n / 2;
  static const U pat[6] = {0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
                           0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull};
  for (int v = 0; v < n - 1; v++)
    for (int i = 0; i < W; i++) pp[v][i] = v < 6 ? pat[v] : (i >> (v - 6)) & 1 ? ~0ull : 0, mm[v][i] = ~pp[v][i];
  // shapes of T: unlabelled unrooted trees, by growing and canonical strings (centre-free: minimum over all root leaves)
  auto canon = [&](const Tr& t) {
    vector<vector<int>> ad(2 * t.n);
    for (int v = t.n; v < 2 * t.n - 2; v++)
      for (int i = 0; i < 2; i++) ad[v].push_back(t.c[v][i]), ad[t.c[v][i]].push_back(v);
    ad[t.n - 1].push_back(t.root), ad[t.root].push_back(t.n - 1);
    string best;
    function<string(int, int)> f = [&](int v, int p) -> string {
      if (v < t.n) return "x";
      vector<string> s;
      for (int w : ad[v])
        if (w != p) s.push_back(f(w, v));
      sort(s.begin(), s.end());
      return "(" + s[0] + s[1] + ")";
    };
    for (int l = 0; l < t.n; l++) {
      string s = f(ad[l][0], l);
      if (best.empty() || s < best) best = s;
    }
    return best;
  };
  map<string, Tr> sh;
  {
    Tr t;
    t.n = 3, t.c[3][0] = 0, t.c[3][1] = 1, t.root = 3;
    sh[canon(t)] = t;
    for (int m = 4; m <= n; m++) {
      map<string, Tr> nx;
      for (auto& kv : sh) {
        const Tr& o = kv.second;
        for (int e = 0; e < 2 * o.n - 2; e++) {
          if (e == o.n - 1) continue;
          // relabel: internal nodes shift by one, root leaf o.n-1 -> m-1, new leaf m-2
          Tr q;
          q.n = m;
          auto id = [&](int v) { return v < o.n - 1 ? v : v == o.n - 1 ? m - 1 : v + 1; };
          for (int v = o.n; v < 2 * o.n - 2; v++) q.c[v + 1][0] = id(o.c[v][0]), q.c[v + 1][1] = id(o.c[v][1]);
          q.root = id(o.root);
          int nw = 2 * m - 3, x = id(e);
          if (q.root == x)
            q.root = nw;
          else
            for (int v = m; v < nw; v++)
              for (int i = 0; i < 2; i++)
                if (q.c[v][i] == x) q.c[v][i] = nw, v = nw, i = 2;
          q.c[nw][0] = x, q.c[nw][1] = m - 2;
          nx.emplace(canon(q), q);
        }
      }
      sh = nx;
    }
  }
  vector<double> bJ(KX + 1, 1e9), bM(KX + 1, 1e9);
  vector<string> wJ(KX + 1), wM(KX + 1);
  long long pairs = 0, tests = 0, vJ = 0, vM = 0, zJ = 0, vk = 0;
  long long idx = 0;
  for (auto& kv : sh) {
    const Tr& T = kv.second;
    auto ch = cherries(T);
    vector<Lev> LJ(ch.size()), LM(n), L0(2);
    prep(T, 0, cJ, 0, n, L0[0]), prep(T, 0, cM, 0, n, L0[1]);
    for (size_t i = 0; i < ch.size(); i++) prep(T, 1 << ch[i].first | 1 << ch[i].second, cJ, 1, n - 2, LJ[i]);
    for (int i = 0; i < n; i++) prep(T, 1 << i, cM, 0, n - 1, LM[i]);
    static U key[1 << 13];
    if (!key[1]) {
      Rng r(5);
      for (auto& x : key) x = r();
    }
    U all = (1u << (n - 1)) - 1;  // splits as leaf sets without leaf n-1
    function<U(const Tr&, int, U&)> hs = [&](const Tr& t, int v, U& h) -> U {
      if (v < n) return 1u << v;
      U x = hs(t, t.c[v][0], h) | hs(t, t.c[v][1], h);
      h += key[x];
      return x;
    };
    (void)all;
    U hT = 0;
    hs(T, T.root, hT);
    S.n = n;
    int dep[16];
    int par[40];
    double v0[KX + 1], v1[KX + 1], v2[KX + 1];
    auto leaf = [&]() {
      if (sym) {
        for (int v = n; v < 2 * n - 2; v++) par[S.c[v][0]] = par[S.c[v][1]] = v;
        for (auto& c : ch)
          for (int v : {c.first, c.second})
            if (v != n - 1) {
              int d = 0;
              for (int w = v; w != S.root; w = par[w]) d++;
              dep[v] = d;
            }
        for (auto& c : ch)
          if (c.second != n - 1 && dep[c.first] > dep[c.second]) return;
      }
      U h = 0;
      hs(S, S.root, h);
      if (h == hT) return;
      pairs++;
      value(L0[0], v0);
      for (size_t i = 0; i < ch.size(); i++) {
        value(LJ[i], v2);
        tests++;
        bool bad = false, nul = false;
        int look = 0;
        for (int k = 1; k <= KX; k++) {
          double g = v0[k] - v2[k], tol = 1e-9 * (fabs(v0[k]) + fabs(v2[k]) + 1);
          look |= (g <= tol) | (g < bJ[k] * v0[k]);
        }
        if (!look) continue;
        for (int k = 1; k <= KX; k++) {
          double g = v0[k] - v2[k], tol = 1e-9 * (fabs(v0[k]) + fabs(v2[k]) + 1);
          if (g < -tol) bad = true, vk += k <= 30;
          if (k > 1 && g <= tol) nul = true;
          if (k > 1 && g > tol && v0[k] > tol && g / v0[k] < bJ[k])
            bJ[k] = g / v0[k], wJ[k] = to_string(ch[i].first) + "," + to_string(ch[i].second) + " " + str(T) + " | " + str(S);
        }
        vJ += bad, zJ += nul;
        if (bad && vJ <= 3) printf("violation J %d,%d %s | %s\n", ch[i].first, ch[i].second, str(T).c_str(), str(S).c_str());
      }
      if (!doM) return;
      value(L0[1], v1);
      for (int i = 0; i < n; i++) {
        value(LM[i], v2);
        bool bad = false;
        for (int k = 1; k <= KX; k++) {
          double g = v1[k] - v2[k], tol = 1e-9 * (fabs(v1[k]) + fabs(v2[k]) + 1);
          if (g < -tol) bad = true;
          if (k > 1 && g > tol && v1[k] > tol && g / v1[k] < bM[k])
            bM[k] = g / v1[k], wM[k] = to_string(i) + " " + str(T) + " | " + str(S);
        }
        vM += bad;
        if (bad && vM <= 3) printf("violation M %d %s | %s\n", i, str(T).c_str(), str(S).c_str());
      }
    };
    function<void(int)> ins = [&](int l) {  // insert leaf l (1..n-2); internal node n+l-1
      if (l == n - 1) return leaf();
      if (l == 6 && idx++ % parts != part) return;  // split the work by the subtree on the first leaves
      int nw = n + l - 1;
      S.c[nw][1] = l;
      int r = S.root;
      S.root = nw, S.c[nw][0] = r;
      ins(l + 1);
      S.root = r;
      for (int v = n; v < nw; v++)
        for (int i = 0; i < 2; i++) {
          int x = S.c[v][i];
          S.c[v][i] = nw, S.c[nw][0] = x;
          ins(l + 1);
          S.c[v][i] = x;
        }
    };
    S.root = 0;
    ins(1);
  }
  printf("n=%d shapes %zu range J>=3k+%d M>=3k+%d sym=%d part %d/%d pairs %lld cherry tests %lld violations J %lld M %lld zero J (k>1) %lld violating (cherry,k<=30) %lld\n", n,
         sh.size(), cJ, cM, sym, part, parts, pairs, tests, vJ, vM, zJ, vk);
  for (int k : {2, 3, 4, 5, 6, 7, 8, 9, 20, 39, 40})
    printf("  k=%d smallest positive gain/value J %.5f%s\n", k, bJ[k], doM ? (string(" M ") + to_string(bM[k])).c_str() : "");
  int kb = 2;
  for (int k = 2; k <= KX; k++)
    if (bJ[k] < bJ[kb]) kb = k;
  printf("  J worst k=%d %s\n", kb, wJ[kb].c_str());
}
