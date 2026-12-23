// Simulated annealing over pairs (T,S), looking for violations. Floating point: a hint, not a proof.
// G_K = F_K / [w^K]u^e, F = R u^(8-n), K = 0..48 and the limit K -> infinity (last value).
// Usage: ./search n e mode seconds seed
// mode 0: depth of a valley of G_K, 1: largest relative increase of G_K, 2: min of both ends / min inside, 3:
// G_(K-1)G_(K+1)/G_K^2
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef long double ld;
typedef vector<u64> V;
int n, N, W;
const int KM = 48;
vector<V> LA;
mt19937_64 rng;
struct Tr {
  vector<int> L, R, P;
  int root;
};
struct Work {
  vector<V> A, B;
};
Work wk;
void lens(const Tr& t, array<V, 4>& c) {
  for (auto& x : c) fill(x.begin(), x.end(), 0);
  vector<int> st{t.root}, ord;
  while (!st.empty()) {
    int v = st.back();
    st.pop_back();
    if (v < N) continue;
    ord.push_back(v);
    st.push_back(t.L[v]);
    st.push_back(t.R[v]);
  }
  for (int q = ord.size() - 1; q >= 0; q--) {
    int v = ord[q], l = t.L[v], r = t.R[v];
    u64 *Al = wk.A[l].data(), *Bl = wk.B[l].data(), *Ar = wk.A[r].data(), *Br = wk.B[r].data(), *Av = wk.A[v].data(),
        *Bv = wk.B[v].data();
    u64 *c0 = c[0].data(), *c1 = c[1].data(), *c2 = c[2].data(), *c3 = c[3].data();
    for (int w = 0; w < W; w++) {
      u64 a = Al[w] & Ar[w], b = Bl[w] & Br[w], e = ~(a | b);
      Av[w] = a | (e & (Al[w] | Ar[w]));
      Bv[w] = b | (e & (Bl[w] | Br[w]));
      u64 x = e, y;
      y = c0[w] & x;
      c0[w] ^= x;
      x = y;
      y = c1[w] & x;
      c1[w] ^= x;
      x = y;
      y = c2[w] & x;
      c2[w] ^= x;
      x = y;
      c3[w] ^= x;
    }
  }
  for (int w = 0; w < W; w++) {
    u64 x = ~wk.A[t.root][w], y;
    for (int i = 0; i < 4; i++) {
      y = c[i][w] & x;
      c[i][w] ^= x;
      x = y;
    }
  }
}
void randtree(Tr& t) {
  int m = 2 * N - 1;
  t.L.assign(m, -1);
  t.R = t.P = t.L;
  t.root = 0;
  vector<int> nodes{0};
  vector<int> pm(N);
  iota(pm.begin(), pm.end(), 0);
  shuffle(pm.begin(), pm.end(), rng);
  t.root = pm[0];
  nodes = {pm[0]};
  for (int i = 1; i < N; i++) {
    int x = nodes[rng() % nodes.size()], p = t.P[x], v = N + i - 1;
    t.L[v] = x;
    t.R[v] = pm[i];
    t.P[v] = p;
    t.P[x] = t.P[pm[i]] = v;
    if (p < 0)
      t.root = v;
    else if (t.L[p] == x)
      t.L[p] = v;
    else
      t.R[p] = v;
    nodes.push_back(pm[i]);
    nodes.push_back(v);
  }
}
void spr(Tr& t) {  // prune random node x (not root), regraft
  int m = 2 * N - 1;
  while (1) {
    int x = rng() % m;
    int p = t.P[x];
    if (p < 0) continue;
    int s = t.L[p] == x ? t.R[p] : t.L[p];
    int g = t.P[p];
    // candidates: nodes not in subtree x and != p
    vector<char> in(m, 0);
    vector<int> st{x};
    while (!st.empty()) {
      int v = st.back();
      st.pop_back();
      in[v] = 1;
      if (v >= N) {
        st.push_back(t.L[v]);
        st.push_back(t.R[v]);
      }
    }
    vector<int> c;
    for (int y = 0; y < m; y++)
      if (!in[y] && y != p && y != s) c.push_back(y);
    if (c.empty()) continue;
    int y;
    if (rng() % 2) {  // local move: near s
      vector<int> d;
      for (int z : c)
        if (t.P[z] == g || t.P[z] == s || z == g || (g >= 0 && t.P[z] == t.P[g])) d.push_back(z);
      if (d.empty()) continue;
      y = d[rng() % d.size()];
    } else
      y = c[rng() % c.size()];
    t.P[s] = g;
    if (g < 0)
      t.root = s;
    else if (t.L[g] == p)
      t.L[g] = s;
    else
      t.R[g] = s;
    int q = t.P[y];
    t.P[p] = q;
    if (q < 0)
      t.root = p;
    else if (t.L[q] == y)
      t.L[q] = p;
    else
      t.R[q] = p;
    t.L[p] = x;
    t.R[p] = y;
    t.P[y] = p;
    t.P[x] = p;
    return;
  }
}
void swapl(Tr& t, int a, int b) {
  auto rep = [&](int x, int p, int y) {
    if (t.L[p] == x)
      t.L[p] = y;
    else
      t.R[p] = y;
  };
  int pa = t.P[a], pb = t.P[b];
  if (pa == pb) return;
  rep(a, pa, b);
  rep(b, pb, a);
  swap(t.P[a], t.P[b]);
}
string nw(const Tr& t, int v) { return v < N ? to_string(v + 1) : "(" + nw(t, t.L[v]) + "," + nw(t, t.R[v]) + ")"; }
vector<vector<ld>> M;  // M[j][K], normalized by b ; last = limit
ld uc(ld e, int k) {
  if (k == 0) return 1;
  ld p = e;
  for (int i = 1; i < k; i++) p *= (3 * k + e - 2 * i) / (i + 1);
  return p / powl(27, k / 2.0L);
}
void setup(ld e) {
  int J = n / 2;
  M.assign(J, vector<ld>(KM + 2, 0));
  ld s3 = sqrtl(3);
  for (int j = 0; j < J; j++) {
    ld ex = 3 * j + 8 - n;
    for (int K = j; K <= KM; K++) M[j][K] = uc(ex, K - j) / powl(27, j / 2.0L) / uc(e, K);
    M[j][KM + 1] = ex * powl(s3, ex - 1) * powl(27, -j / 2.0L) / (e * powl(s3, e - 1));
  }
}
vector<long long> Rp(const Tr& T, const Tr& S) {
  static array<V, 4> c, d;
  for (auto& x : c) x.resize(W);
  for (auto& x : d) x.resize(W);
  lens(T, c);
  lens(S, d);
  int J = n / 2;
  vector<long long> r(J, 0);
  // sum over t<=k of (s-t)
  vector<long long> D(J + 1, 0);
  for (int w = 0; w < W; w++) {
    u64 df = 0;
    for (int i = 0; i < 4; i++) df |= c[i][w] ^ d[i][w];
    if (!df) continue;
    for (int k = 1; k <= J; k++) {
      u64 m = ~0ull;
      for (int i = 0; i < 4; i++) m &= (k >> i & 1) ? c[i][w] : ~c[i][w];
      m &= df;
      if (!m) continue;
      long long s = 0;
      for (int i = 0; i < 4; i++) s += (long long)__builtin_popcountll(d[i][w] & m) << i;
      D[k] += s - (long long)k * __builtin_popcountll(m);
    }
  }
  long long a = 0;
  for (int k = 1; k <= J; k++) {
    a += D[k];
    r[k - 1] = a;
  }
  return r;
}
int mode;
ld score(const vector<long long>& r, vector<ld>* out = 0) {
  bool z = true;
  for (auto x : r)
    if (x) z = false;
  if (z) return -1e9;
  vector<ld> G(KM + 2, 0);
  for (size_t j = 0; j < r.size(); j++)
    for (int K = 0; K <= KM + 1; K++) G[K] += r[j] * M[j][K];
  if (out) *out = G;
  ld mx = 0;
  for (auto g : G) mx = max(mx, fabsl(g));
  if (mode == 0) {  // valley depth
    vector<ld> suf(KM + 3, -1e30);
    for (int K = KM + 1; K >= 0; K--) suf[K] = max(suf[K + 1], G[K]);
    ld pre = G[0], best = -1e9;
    for (int K = 1; K <= KM; K++) {
      best = max(best, (min(pre, suf[K + 1]) - G[K]) / fabsl(G[K]));
      pre = max(pre, G[K]);
    }
    return best;
  }
  if (mode == 1) {
    ld b = -1e9;
    for (int K = 0; K <= KM; K++) b = max(b, (G[K + 1] - G[K]) / fabsl(G[K]));
    return b;
  }  // increase
  if (mode == 2) {
    ld m = 1e30;
    for (int K = 1; K <= KM; K++) m = min(m, G[K]);
    return min(G[0], G[KM + 1]) / m;
  }  // endpoints principle
  if (mode == 3) {
    ld b = -1e9;
    for (int K = 1; K < KM; K++) b = max(b, G[K - 1] * G[K + 1] / (G[K] * G[K]));
    return b;
  }  // logconcavity
  return 0;
}
int main(int ac, char** av) {
  n = atoi(av[1]);
  ld e = atof(av[2]);
  mode = atoi(av[3]);
  double sec = atof(av[4]);
  rng.seed(atoi(av[5]));
  int cher = ac > 6 ? atoi(av[6]) : 0;
  N = n - 1;
  W = (1 << N) / 64;
  int m = 2 * N - 1;
  wk.A.assign(m, V(W));
  wk.B = wk.A;
  for (int i = 0; i < N; i++)
    for (int f = 0; f < (1 << N); f++) (f >> i & 1 ? wk.A : wk.B)[i][f / 64] |= 1ull << (f % 64);
  setup(e);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  ld gb = -1e18;
  Tr bT, bS;
  long ev = 0;
  vector<long long> br;
  while (el() < sec) {
    Tr T, S;
    randtree(T);
    if (rng() % 2) {
      S = T;
      for (int i = 0; i < 1 + (int)(rng() % 4); i++) spr(S);
    } else
      randtree(S);
    ld cur = score(Rp(T, S));
    ld Tm = 0.05;
    int noimp = 0;
    ld loc = cur;
    for (int it = 0; it < 3000 && el() < sec && noimp < 700; it++, ev++) {
      Tr T2 = T, S2 = S;
      int r = rng() % 5;
      if (r <= 1)
        spr(S2);
      else if (r == 2)
        spr(T2);
      else if (r == 3)
        swapl(S2, rng() % N, rng() % N);
      else {
        int a = rng() % N, b = rng() % N;
        swapl(S2, a, b);
        swapl(T2, a, b);
        spr(S2);
      }
      vector<long long> rr = Rp(T2, S2);
      ld s = score(rr);
      if (s >= cur || (s > -1e8 && exp((double)((s - cur) / Tm)) > (rng() % 100000) / 1e5)) {
        T = T2;
        S = S2;
        cur = s;
      }
      Tm *= 0.998;
      if (cur > loc + 1e-9) {
        loc = cur;
        noimp = 0;
      } else
        noimp++;
      if (cur > gb) {
        gb = cur;
        bT = T;
        bS = S;
        br = rr;
      }
    }
  }
  printf("n=%d e=%g mode=%d evals=%ld best=%.6Lf R=", n, (double)e, mode, ev, gb);
  br = Rp(bT, bS);
  for (auto x : br) printf("%lld ", x);
  vector<ld> G;
  score(br, &G);
  printf("\n G:");
  for (int K = 0; K <= 12; K++) printf(" %.4Lg", G[K]);
  printf(" .. %.4Lg | %.4Lg\n T=(%d,%s)\n S=(%d,%s)\n", G[KM], G[KM + 1], n, nw(bT, bT.root).c_str(), n,
         nw(bS, bS.root).c_str());
}
