// Independent check of the merging induction (Satz D).  All pairs of a chunk run through the induction together.
// usage: batch weights.bin own_m.txt m [offset=3] [debug=0] [sample file]      offset o: the claim is tested for n >= 3k + o
//
// Differences to verschmelzen/: Delta on the blocks from minimal cuts (dynamic programme over the state of every node) instead of Fitch sets; own pair list; the merged function comes from one
// kernel in closed form; nothing is skipped because "another branch has it": every partial claim of the text is demanded, equal ones are
// recognised by name (which blocks were merged with which r, which sizes were fixed at which value); own weights; rigorous rounding bound.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
typedef __int128 Z;
typedef vector<Z> Poly;
typedef vector<char> Mask;

// ---------- weights ----------
struct Table { int rows; vector<double> w; };
static map<pair<int, int>, Table> tables;

// ---------- a function of f variables for B pairs at once: value at corner q, coefficient j, pair p ----------
struct Fun {
  int f, L, B; vector<Z> c; vector<int> id;
  Fun(int f_, int L_, const vector<int>& id_) : f(f_), L(L_), B(id_.size()), c((size_t)B * L_ << f_, 0), id(id_) {}
  Z* at(int q, int j) { return &c[((size_t)q * L + j) * B]; }
  const Z* at(int q, int j) const { return &c[((size_t)q * L + j) * B]; }
};
static Z maxabs(const Fun& F) { Z a = 0; for (Z x : F.c) { Z y = x < 0 ? -x : x; a = max(a, y); } return a; }
static void addmul(Fun& G, int q, const Fun& F, int s, const Poly& K) {
  for (size_t i = 0; i < K.size(); i++) if (K[i] != 0) { Z m = K[i];
    for (int j = 0; j < F.L; j++) { Z* g = G.at(q, j + i); const Z* x = F.at(s, j); for (int p = 0; p < F.B; p++) g[p] += m * x[p]; } }
}
static void tidy(Fun& F) {                      // drop leading zero coefficients
  int L = F.L;
  for (; L > 1; L--) { bool z = true; for (int q = 0; q < 1 << F.f && z; q++) { const Z* x = F.at(q, L - 1); for (int p = 0; p < F.B; p++) if (x[p] != 0) { z = false; break; } } if (!z) break; }
  if (L == F.L) return;
  Fun G(F.f, L, F.id);
  for (int q = 0; q < 1 << F.f; q++) copy(F.at(q, 0), F.at(q, 0) + (size_t)L * F.B, G.at(q, 0));
  F = move(G);
}
static Fun select(const Fun& F, const vector<int>& pos) {
  vector<int> id; for (int p : pos) id.push_back(F.id[p]);
  Fun G(F.f, F.L, id);
  for (int q = 0; q < 1 << F.f; q++) for (int j = 0; j < F.L; j++) { const Z* x = F.at(q, j); Z* g = G.at(q, j); for (size_t p = 0; p < pos.size(); p++) g[p] = x[pos[p]]; }
  return G;
}

// ---------- X_t, Y_t as polynomials; kernels ----------
static Poly unit[24][2];                        // unit[t][1] = X_t, unit[t][0] = Y_t
static Poly mul(const Poly& a, const Poly& b) { Poly r(a.size() + b.size() - 1, 0); for (size_t i = 0; i < a.size(); i++) for (size_t j = 0; j < b.size(); j++) r[i + j] += a[i] * b[j]; return r; }
static void units() {
  unit[0][1] = {0}; unit[0][0] = {1}; unit[1][1] = {1}; unit[1][0] = {0};
  for (int t = 2; t < 24; t++) for (int a = 0; a < 2; a++) { Poly r = unit[t - 1][a]; r.resize(max(r.size(), unit[t - 2][a].size() + 1), 0); for (size_t i = 0; i < unit[t - 2][a].size(); i++) r[i + 1] += 2 * unit[t - 2][a][i]; unit[t][a] = r; }
}
static Z norm1(const Poly& K) { Z s = 0; for (Z x : K) s += x < 0 ? -x : x; return s; }
static const Z CAP = (Z)1 << 125;
static void guard(Z big, Z factor) { if (factor && big > CAP / factor) { puts("OVERFLOW"); exit(2); } }

static int drop(int q, int i) { return (q & ((1 << i) - 1)) | (q >> (i + 1) << i); }
static Fun fixvar(const Fun& F, int i, int e, Z big) {      // variable i takes the value e
  guard(big, norm1(unit[e][0]) + norm1(unit[e][1]));
  Fun G(F.f - 1, F.L + max(unit[e][0].size(), unit[e][1].size()) - 1, F.id);
  for (int q = 0; q < 1 << F.f; q++) addmul(G, drop(q, i), F, q, unit[e][q >> i & 1]);
  tidy(G); return G;
}
// variables i < j are replaced by one new variable s in place i: G(s) = F(2r, 2r+s) - (4z^2)^r F(0, s)
static Fun mergevars(const Fun& F, int i, int j, int r, Z big) {
  Poly K[2][2][2]; size_t len = 0; Z total = 0;
  for (int s = 0; s < 2; s++) { Z sum = 0; for (int a = 0; a < 2; a++) for (int b = 0; b < 2; b++) {
    Poly k = mul(unit[2 * r][a], unit[2 * r + s][b]); if (k.size() < size_t(2 * r + 1)) k.resize(2 * r + 1, 0);
    if (a == 0 && b == s) k[2 * r] -= (Z)1 << (2 * r);
    while (k.size() > 1 && k.back() == 0) k.pop_back();
    K[s][a][b] = k; len = max(len, k.size()); sum += norm1(k); } total = max(total, sum); }
  guard(big, total);
  Fun G(F.f - 1, F.L + len - 1, F.id);
  for (int q = 0; q < 1 << F.f; q++) for (int s = 0; s < 2; s++) { int a = q >> i & 1, b = q >> j & 1, t = drop(q, j); t = (t & ~(1 << i)) | s << i; addmul(G, t, F, q, K[s][a][b]); }
  tidy(G); return G;
}

// ---------- the last step ----------
struct Stats { long leaves = 0, tests = 0, inner = 0, unclear = 0; double margin = 1; int Nmax = 0, Lmax = 0; Z big = 0; };
static FILE* samplefile = nullptr; static long every = 0;
static Mask last(const Fun& F, int N, Stats& st) {
  int B = F.B, L = F.L, P = (L + 3) / 4 * 4; Mask ok(B, 1);
  st.leaves++; st.tests += B; st.Nmax = max(st.Nmax, N); st.Lmax = max(st.Lmax, L);
  auto it = tables.find({N, P}); if (it == tables.end()) { printf("no table for N=%d L=%d\n", N, P); exit(2); }
  const Table& T = it->second;
  static thread_local vector<double> v, s, a; v.assign((size_t)2 * P * B, 0); s.resize(B); a.resize(B);
  static thread_local vector<Z> sum; sum.assign(B, 0);
  for (int q = 0; q < 2; q++) for (int j = 0; j < L; j++) { const Z* x = F.at(q, j); double* d = &v[(size_t)(q * P + j) * B]; for (int p = 0; p < B; p++) { d[p] = (double)x[p]; sum[p] += x[p]; } }
  for (int p = 0; p < B; p++) if (sum[p] < 0 || F.at(0, 0)[p] < 0 || F.at(1, 0)[p] < 0) ok[p] = 0;      // exact: last difference, k = 0
  const double* w = T.w.data();
  // |computed - true| <= (2P + 4) u * sum|w||x| < 1.1e-14 * a for 2P <= 88 (conversion of w and x, product, summation; u = 2^-53), the threshold is 1e-12.
  for (int r = 0; r < T.rows; r++, w += 2 * P) {
    fill(s.begin(), s.end(), 0.0); fill(a.begin(), a.end(), 0.0); double* S = s.data(); double* A = a.data();
    for (int j = 0; j < 2 * P; j++) if (w[j] != 0) { const double c = w[j], *d = &v[(size_t)j * B];
#pragma omp simd
      for (int p = 0; p < B; p++) { double x = c * d[p]; S[p] += x; A[p] += fabs(x); } }
    for (int p = 0; p < B; p++) if (!(S[p] > 1e-12 * A[p])) { if (ok[p] && S[p] > -1e-12 * A[p]) st.unclear++; ok[p] = 0; } else if (ok[p]) st.margin = min(st.margin, S[p] / A[p]);
  }
  if (samplefile && st.leaves % every == 0) {
#pragma omp critical
    { int p = st.leaves / every % B; fprintf(samplefile, "%d %d %d", N, L, (int)ok[p]); for (int q = 0; q < 2; q++) for (int j = 0; j < L; j++) { Z x = F.at(q, j)[p]; bool neg = x < 0; if (neg) x = -x; fprintf(samplefile, " %s%lld*%lld+%lld", neg ? "-" : "", (long long)(x >> 60), 1LL << 60, (long long)(x & ((1LL << 60) - 1))); } fprintf(samplefile, "\n"); }
  }
  return ok;
}

// ---------- the induction ----------
// Every variable has a name: block number, or (name,name,r) after a merger.  Operations on different variables commute, so the names of the
// free variables and of the fixed ones with their values determine the function.
struct Run {
  Stats st; bool debug = false;
  unordered_map<string, Mask> known; unordered_map<string, size_t> print;
  int chunk;

  static string key(const vector<string>& vars, vector<string> fixed) { vector<string> v = vars; sort(v.begin(), v.end()); sort(fixed.begin(), fixed.end()); string s; for (auto& x : v) s += x + " "; s += "|"; for (auto& x : fixed) s += x + " "; return s; }

  Mask claim(const Fun& F, const vector<string>& vars, const vector<string>& fixed, int N, double loss) {
    string name = key(vars, fixed);
    if (debug) { size_t h = 1469598103934665603ULL; vector<int> ord(vars.size()); for (size_t i = 0; i < ord.size(); i++) ord[i] = i; sort(ord.begin(), ord.end(), [&](int a, int b) { return vars[a] < vars[b]; });
      for (int p = 0; p < F.B; p++) { size_t g = 7 + F.id[p]; for (int q = 0; q < 1 << F.f; q++) { int q2 = 0; for (size_t i = 0; i < ord.size(); i++) if (q >> i & 1) q2 |= 1 << ord[i]; for (int j = 0; j < F.L; j++) if (F.at(q2, j)[p] != 0) g = (g * 1099511628211ULL) ^ (size_t)(F.at(q2, j)[p] * 31 + j * 1000003 + q * 7919); }
        string nm = name + "#" + to_string(F.id[p]) + "@" + to_string(N); h = g; auto it = print.find(nm); if (it == print.end()) print[nm] = h; else if (it->second != h) { puts("NAME CLASH"); exit(2); } } }
    Mask& memo = known.try_emplace(name, Mask(chunk, 0)).first->second;       // references into unordered_map stay valid
    vector<int> todo; for (int p = 0; p < F.B; p++) if (!memo[F.id[p]]) todo.push_back(p);
    if (!todo.empty()) {
      if ((int)todo.size() < F.B) compute(select(F, todo), vars, fixed, N, loss, memo); else compute(F, vars, fixed, N, loss, memo);
    }
    Mask ok(F.B); for (int p = 0; p < F.B; p++) ok[p] = memo[F.id[p]];
    return ok;
  }

  void compute(const Fun& F, const vector<string>& vars, const vector<string>& fixed, int N, double loss, Mask& memo) {
    if (F.f == 1) { Mask ok = last(F, N, st); for (int p = 0; p < F.B; p++) if (ok[p]) memo[F.id[p]] = 1; return; }
    st.inner++;
    // merge the two variables made of the fewest blocks
    vector<int> ord(F.f); for (int i = 0; i < F.f; i++) ord[i] = i;
    auto blocks = [&](int i) { return count(vars[i].begin(), vars[i].end(), ','); };
    sort(ord.begin(), ord.end(), [&](int a, int b) { return make_pair(blocks(a), vars[a]) < make_pair(blocks(b), vars[b]); });
    int i = min(ord[0], ord[1]), j = max(ord[0], ord[1]);
    static const double LOSS[5] = {0, 1, 0.4, 0.15, 0.05};                     // only decides which r is tried first
    Fun cur = F;
    for (int r = loss + F.f - 1 <= 3.3 + 1e-9 ? 1 : 2; r <= 4; r++) {
      Z big = maxabs(cur); st.big = max(st.big, big);
      vector<string> v = vars; string a = vars[i], b = vars[j]; if (b < a) swap(a, b);
      v[i] = "(" + a + "," + b + "," + to_string(r) + ")"; v.erase(v.begin() + j);
      Mask ok = claim(mergevars(cur, i, j, r, big), v, fixed, N + 4 * r, loss + LOSS[r]);
      vector<int> yes, no; for (int p = 0; p < cur.B; p++) (ok[p] ? yes : no).push_back(p);
      if (!yes.empty()) {
        Fun G = no.empty() ? cur : select(cur, yes); Mask all(G.B, 1);
        for (int x : {i, j}) for (int e = 0; e < 2 * r; e++) {
          vector<string> v2 = vars, f2 = fixed; f2.push_back(vars[x] + "=" + to_string(e)); v2.erase(v2.begin() + x);
          Mask m = claim(fixvar(G, x, e, big), v2, f2, N + e, loss);
          for (int p = 0; p < G.B; p++) all[p] &= m[p];
        }
        for (int p = 0; p < G.B; p++) if (all[p]) memo[G.id[p]] = 1; else no.push_back(yes[p]);
      }
      if (no.empty()) return;
      sort(no.begin(), no.end()); cur = select(cur, no);
    }
  }
};

// ---------- trees: prefix form, '*' joins the next two subtrees, the whole hangs at leaf 0 ----------
struct Tree { vector<int> tok; };               // -1 = '*'
static thread_local int state[16];                           // block message: 0 = a, 1 = b, 2 = free
static const int INF = 99;
static pair<int, int> walk(const Tree& t, size_t& i) {
  int x = t.tok[i++];
  if (x >= 0) return {state[x] == 1 ? INF : 0, state[x] == 0 ? INF : 0};
  auto l = walk(t, i), r = walk(t, i);
  auto best = [](pair<int, int> u, int c) { return c == 0 ? min(u.first, u.second + 1) : min(u.second, u.first + 1); };
  return {best(l, 0) + best(r, 0), best(l, 1) + best(r, 1)};
}
static int changes(const Tree& t) {             // fewest edges with different ends; leaf 0 is joined to the rest by one edge
  size_t i = 0; auto u = walk(t, i); int A = min(u.first, u.second + 1), B = min(u.second, u.first + 1);
  return state[0] == 0 ? A : state[0] == 1 ? B : min(A, B);
}
struct Pair { Tree T, S; };

int main(int ac, char** av) {
  units(); int m = atoi(av[3]), off = ac > 4 ? atoi(av[4]) : 3; bool debug = ac > 5 && atoi(av[5]);
  if (ac > 6) { samplefile = fopen(av[6], "w"); every = m < 8 ? 40 : 4001; }
  FILE* f = fopen(av[1], "rb"); int h[3];
  while (fread(h, 4, 3, f) == 3) { Table t{h[2], vector<double>((size_t)h[2] * 2 * h[1])}; if (fread(t.w.data(), 8, t.w.size(), f) != t.w.size()) return 3; tables[{h[0], h[1]}] = move(t); }
  fclose(f);
  vector<Pair> P; char buf[1024]; f = fopen(av[2], "r");
  while (fgets(buf, sizeof buf, f)) { Pair p; int side = 0; for (char* s = strtok(buf, " \n"); s; s = strtok(nullptr, " \n")) if (*s == '|') side = 1; else (side ? p.S : p.T).tok.push_back(*s == '*' ? -1 : atoi(s)); P.push_back(p); }
  fclose(f);
  int size = 140, chunks = (P.size() + size - 1) / size; Stats sum; vector<int> bad; int tot = 1; for (int i = 0; i < m; i++) tot *= 3;
  double t0 = omp_get_wtime();
#pragma omp parallel for schedule(dynamic, 1)
  for (int c = 0; c < chunks; c++) {
    int lo = c * size, B = min<int>(size, P.size() - lo); vector<int> id(B); for (int p = 0; p < B; p++) id[p] = p;
    Fun F(m, 2 * m + 2, id);
    for (int p = 0; p < B; p++) {
      static thread_local vector<long> col; col.assign((size_t)(m + 1) << m, 0);
      for (int x = 0; x < tot; x++) { int y = x, fr = 0; for (int i = 0; i < m; i++, y /= 3) { state[i] = y % 3; if (state[i] == 2) fr |= 1 << i; } int a = changes(P[lo + p].T); col[(size_t)fr * (m + 1) + a] += changes(P[lo + p].S) - a; }
      for (int e = 0; e < 1 << m; e++) for (int fr = 0; fr < 1 << m; fr++) if (!(fr & ~e)) { int g = __builtin_popcount(fr); for (int j = 0; j <= m; j++) F.at(e, j + g)[p] += (Z)col[(size_t)fr * (m + 1) + j] << g; }   // Y_2 = 2z, Y_1 = 0
    }
    tidy(F);
    Run run; run.debug = debug; run.chunk = B; vector<string> vars; for (int i = 0; i < m; i++) vars.push_back(to_string(i));
    Mask ok = run.claim(F, vars, {}, m + 3 - off, 0.0);
#pragma omp critical
    { for (int p = 0; p < B; p++) if (!ok[p]) bad.push_back(lo + p + 1);
      sum.leaves += run.st.leaves; sum.tests += run.st.tests; sum.inner += run.st.inner; sum.unclear += run.st.unclear; sum.margin = min(sum.margin, run.st.margin); sum.Nmax = max(sum.Nmax, run.st.Nmax); sum.Lmax = max(sum.Lmax, run.st.Lmax); sum.big = max(sum.big, run.st.big); }
  }
  sort(bad.begin(), bad.end());
  printf("m=%d, n >= 3k+%d: %zu of %zu pairs proved, %ld one-variable claims, smallest (value / sum of moduli) %.1e, %ld unclear, N <= %d, %d coefficients, |entries| <= 2^%d, %.0f s\n",
         m, off, P.size() - bad.size(), P.size(), sum.tests, sum.margin, sum.unclear, sum.Nmax, sum.Lmax, (int)ceil(log2((double)sum.big)), omp_get_wtime() - t0);
  if (!bad.empty()) { printf("  not proved, lines:"); for (size_t i = 0; i < bad.size() && i < 40; i++) printf(" %d", bad[i]); puts(""); }
}
