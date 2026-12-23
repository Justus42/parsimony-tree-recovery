// Pairs of trees sharing m rooted blocks (sizes a_b), any n. Joint table N(i,j) by Fitch over 3^m block states.
// Random search for violations of diag / cell / tail (see test2.py) at all k with n >= 3k+3.
// Doubles only: hits are recounted exactly in exact.py. Usage: blocks m seconds seed maxsize [edge: only k = floor((n-3)/3)]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef vector<double> P;
static P mul(const P& a, const P& b) { P c(a.size() + b.size() - 1); for (size_t i = 0; i < a.size(); i++) if (a[i]) for (size_t j = 0; j < b.size(); j++) c[i + j] += a[i] * b[j]; return c; }
static P add(const P& a, const P& b, double f = 1, int sh = 0) { P c(max(a.size(), b.size() + sh)); for (size_t i = 0; i < a.size(); i++) c[i] += a[i]; for (size_t i = 0; i < b.size(); i++) c[i + sh] += f * b[i]; return c; }
int m, W; vector<vector<u8>> st;          // st[b][w] state of block b
struct Node { int l, r; };
static vector<Node> randtree(mt19937& g) { // nodes 0..m-1 blocks; block m-1 is root side
  int nn = m - 1; vector<Node> ch(2 * nn, {-1, -1}); vector<int> par(2 * nn, -1), nodes = {0}; int next = nn;
  for (int i = 1; i < nn; i++) { int v = nodes[g() % nodes.size()], w = next++, p = par[v]; ch[w] = {v, i}; par[v] = par[i] = w; par[w] = p;
    if (p >= 0) (ch[p].l == v ? ch[p].l : ch[p].r) = w; nodes.push_back(i); nodes.push_back(w); }
  for (int v = 0; v < 2 * nn - 1 || v == 0; v++) if (par[v] < 0) { ch.push_back({v, -1}); break; } return ch; } // last = root pointer
static vector<Node> nni(vector<Node> ch, mt19937& g) { for (int tr = 0; tr < 50; tr++) { int p = g() % (ch.size() - 1); if (ch[p].l < 0) continue;
    int c = g() & 1 ? ch[p].l : ch[p].r; if (ch[c].l < 0) continue; int& o = (ch[p].l == c) ? ch[p].r : ch[p].l; int& q = g() & 1 ? ch[c].l : ch[c].r; swap(o, q); return ch; } return ch; }
static void leafmove(vector<Node>& ch, mt19937& g) { // swap two blocks
  int a = g() % (m - 1), b = g() % (m - 1); for (auto& q : ch) { auto f = [&](int& v) { if (v == a) v = b; else if (v == b) v = a; }; f(q.l); f(q.r); } }
static vector<vector<u8>> buf;
static void eval(const vector<Node>& ch, vector<u8>& len) { fill(len.begin(), len.end(), 0);
  function<const u8*(int)> go = [&](int v) -> const u8* { if (v < m - 1) return st[v].data(); const u8 *a = go(ch[v].l), *b = go(ch[v].r); u8* o = buf[v].data(); u8* L = len.data();
    for (int x = 0; x < W; x++) { u8 i = a[x] & b[x], z = i == 0; o[x] = i | (u8)(3 * z); L[x] += z; } return o; };
  const u8* a = go(ch.back().l); const u8* b = st[m - 1].data(); for (int x = 0; x < W; x++) len[x] += !(a[x] & b[x]); }
static string str(const vector<Node>& ch, int v) { return v < m - 1 ? to_string(v) : "(" + str(ch, ch[v].l) + "," + str(ch, ch[v].r) + ")"; }
int main(int c, char** a) {
  m = atoi(a[1]); double secs = atof(a[2]); mt19937 g(atoi(a[3])); int mx = atoi(a[4]); bool edge = c > 5; W = 1; for (int i = 0; i < m; i++) W *= 3;
  st.assign(m, vector<u8>(W)); buf.assign(2 * m, vector<u8>(W)); vector<int> amb(W); for (int w = 0; w < W; w++) { int q = w; for (int b = 0; b < m; b++) { st[b][w] = q % 3 + 1; if (q % 3 == 2) amb[w] |= 1 << b; q /= 3; } }
  vector<P> X(mx + 1), Y(mx + 1); X[1] = {1}; Y[1] = {0}; for (int i = 2; i <= mx; i++) { X[i] = add(mul(X[i - 1], X[1]), mul(Y[i - 1], X[1])); Y[i] = add(P{0}, mul(X[i - 1], X[1]), 2, 1); }
  auto t0 = chrono::steady_clock::now(); long pairs = 0; double best[4] = {9, 9, 9, 9}; vector<u8> T(W), S(W); int choices[] = {1, 1, 2, 2, 2, 2, 3, 3, 4, 5, 6, 8, 10, 13};
  while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
    auto A = randtree(g), B = A; int mode = g() % 5; if (mode == 0) B = randtree(g); else if (mode == 1) B = nni(A, g); else if (mode == 2) { B = nni(nni(A, g), g); } else { leafmove(B, g); if (mode == 4) leafmove(B, g); }
    eval(A, T); eval(B, S); if (T == S) continue; map<array<int,3>, double> C; { static thread_local vector<int> cnt; cnt.assign((1 << m) * 256, 0); for (int w = 0; w < W; w++) cnt[amb[w] * 256 + T[w] * 16 + S[w]]++;
      for (int i = 0; i < (int)cnt.size(); i++) if (cnt[i]) C[{i >> 8, (i >> 4) & 15, i & 15}] = cnt[i]; }
    for (int rep = 0; rep < 12; rep++) { vector<int> sz(m); int n = 0; for (int& q : sz) { do q = choices[g() % 14]; while (q > mx); if (rep % 3 == 0) q = min(q, 2); n += q; } if (g() % 4 == 0) { int b = g() % m; n -= sz[b]; sz[b] = 1 + g() % mx; n += sz[b]; }
      if (n < 9) continue; int K = (n - 3) / 3; vector<P> PA(1 << m); for (int s = 0; s < 1 << m; s++) { PA[s] = {1}; bool z = false; for (int b = 0; b < m; b++) if (s >> b & 1 && sz[b] == 1) z = true; if (z) { PA[s].clear(); continue; } for (int b = 0; b < m; b++) PA[s] = mul(PA[s], s >> b & 1 ? Y[sz[b]] : X[sz[b]]); }
      int L = n + 2; vector<double> N(L * L); for (auto& q : C) { auto& p = PA[q.first[0]]; for (size_t j = 0; j < p.size(); j++) if (p[j]) { int i1 = q.first[1] + j, i2 = q.first[2] + j; if (i1 < L && i2 < L) N[i1 * L + i2] += q.second * p[j]; } }
      pairs++; for (int k = edge ? K : 1; k <= K; k++) { auto M = [&](int i, int j) { return i < 0 || j < 0 || j >= L ? 0. : N[i * L + j]; }; double v[4] = {0, 9, 9, 9}, up = 0, lo = 0, tot = 0;
        for (int j = 0; j < L; j++) { v[0] += (j - k) * M(k, j); tot += abs(j - k) * M(k, j); } if (tot == 0) continue; v[0] /= tot; auto rel = [](double h, double l) { return h + l == 0 ? 9. : (h - l) / (h + l); };
        for (int d = L; d >= 1; d--) { up += M(k, k + d); lo += M(k, k - d); v[3] = min(v[3], rel(up, lo)); v[1] = min(v[1], rel(M(k, k + d), M(k - d, k))); v[2] = min(v[2], rel(M(k, k + d), M(k, k - d))); }
        for (int q = 0; q < 4; q++) if (v[q] < best[q] - 1e-9) { best[q] = v[q]; if (v[q] < 1e-9) { printf("%s %.5f k=%d n=%d T=%s S=%s sizes=", (const char*[]){"D", "diag", "cell", "tail"}[q], v[q], k, n, str(A, A.back().l).c_str(), str(B, B.back().l).c_str()); for (int s : sz) printf("%d,", s); puts(""); } } } } }
  printf("m=%d configs=%ld min relative D/diag/cell/tail %.5f %.5f %.5f %.5f\n", m, pairs, best[0], best[1], best[2], best[3]);
}
