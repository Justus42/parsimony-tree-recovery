// Second, independent program.  Shares no code and no method with joint.py:
//  * block costs from the definition: minimum over ALL colourings of the inner nodes, for each colour of the block root (no Fitch)
//  * gluing by minimal costs (c0,c1) per root colour
//  * counting modulo many primes by evaluation at roots of unity and inverse transform; chinese remaindering is left to verify.py
// Usage: second r cutfile primes [radius 2]  < "b, then 2(b-1) children for T, then for S" (nodes 0..b-1 leaves, b.. inner nodes in order, last = root)
// cutfile: n k weight(s|sym) and then the source cells "t s".  Prints per prime: p, W_{k-1}(X), W_k(neighbourhood of X), R_{k-1}*2, R_k*2, D_k and total, all mod p.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef vector<u> V;
static u P; static u mulm(u a, u b) { return a * b % P; } static u pw(u a, u e) { u r = 1; for (; e; e >>= 1, a = mulm(a, a)) if (e & 1) r = mulm(r, a); return r; }
static bool prime(u p) { for (u d = 2; d * d <= p; d++) if (p % d == 0) return false; return true; }
int main(int c, char** a) {
  int r = atoi(a[1]), np = atoi(a[3]), rad = c > 4 ? atoi(a[4]) : 2, b; cin >> b; vector<array<int,2>> ch[2]; for (auto& x : ch) { x.resize(b - 1); for (auto& y : x) cin >> y[0] >> y[1]; }
  ifstream f(a[2]); int n, k; string wt; f >> n >> k >> wt; int m = n / 2 + 1, L = 1; while (L < m) L *= 2; if (n != b * r) return 1;
  vector<char> X(m * m), Y(m * m); { int i, j; while (f >> i >> j) X[i * m + j] = 1; } for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) if (X[i * m + j]) for (int p = max(0, i - rad); p <= min(m - 1, i + rad); p++) for (int q = max(0, j - rad); q <= min(m - 1, j + rad); q++) Y[p * m + q] = 1;
  auto w = [&](int t, int s, int h) -> u { if ((t <= h) == (s <= h)) return 0; return wt == "s" ? abs(2 * s - 2 * h - 1) : abs(s - t); };   // twice the weight of level h
  // state: d = c1 - c0 in {-1,0,1} for T and S, value min(c0,c1)
  map<array<int,4>, u> base; for (int x = 0; x < 1 << b; x++) { int d[2], v[2]; for (int z = 0; z < 2; z++) { int best[2] = {99, 99}; for (int y = 0; y < 1 << (b - 1); y++) { int col = x | y << b, e = 0; for (int i = 0; i < b - 1; i++) for (int q : ch[z][i]) e += (col >> (b + i) & 1) != (col >> q & 1); int rc = y >> (b - 2) & 1; best[rc] = min(best[rc], e); } d[z] = max(-1, min(1, best[1] - best[0]));   /* a difference of 2 acts like 1 on the parent edge */ v[z] = min(best[0], best[1]); } base[{d[0], d[1], v[0], v[1]}]++; }
  vector<u> ps; for (u p = (1u << 31) - (1u << 31) % L + 1 - L; (int)ps.size() < np; p -= L) if (prime(p)) ps.push_back(p);
  for (u pr : ps) { P = pr; u g = 2; while (pw(pw(g, (P - 1) / L), L / 2) != P - 1) g++; u om = pw(g, (P - 1) / L); V W(L); W[0] = 1; for (int i = 1; i < L; i++) W[i] = mulm(W[i - 1], om);
    typedef array<V, 9> St; map<int, St> memo; { St z; for (auto& q : z) q.assign(L * L, 0); for (auto& [key, cnt] : base) { V& q = z[(key[0] + 1) * 3 + key[1] + 1]; for (int i = 0; i < L; i++) for (int j = 0; j < L; j++) q[i * L + j] = (q[i * L + j] + cnt * W[(i * key[2] + j * key[3]) % L]) % P; } memo[1] = z; }
    auto join1 = [](int d, int e, int& o) { int A0 = max(0, -d), A1 = max(0, d), B0 = max(0, -e), B1 = max(0, e); int c0 = min(A0, A1 + 1) + min(B0, B1 + 1), c1 = min(A1, A0 + 1) + min(B1, B0 + 1); o = max(-1, min(1, c1 - c0)); return min(c0, c1); };   // child costs minus their minimum
    function<St&(int)> go = [&](int q) -> St& { if (memo.count(q)) return memo[q]; St A = go(q / 2), B = go(q - q / 2), o; for (auto& z : o) z.assign(L * L, 0); for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) { int d, e, i = join1(x / 3 - 1, y / 3 - 1, d), j = join1(x % 3 - 1, y % 3 - 1, e); if (d < -1 || d > 1 || e < -1 || e > 1) abort(); V& z = o[(d + 1) * 3 + e + 1]; const V &p = A[x], &s = B[y];
        for (int g1 = 0; g1 < L; g1++) for (int g2 = 0; g2 < L; g2++) { u v = p[g1 * L + g2] * s[g1 * L + g2] % P; if (i + j) v = v * W[(g1 * i + g2 * j) % L] % P; u& t = z[g1 * L + g2]; t += v; if (t >= P) t -= P; } } return memo[q] = o; };
    St& R = go(r); V E(L * L); for (auto& z : R) for (int i = 0; i < L * L; i++) E[i] = (E[i] + z[i]) % P; u inv = pw((u)L * L % P, P - 2);
    V H(m * L); for (int i = 0; i < m; i++) for (int y = 0; y < L; y++) { u s = 0; for (int x = 0; x < L; x++) s += E[x * L + y] * W[(L - (i * x) % L) % L] % P; H[i * L + y] = s % P; }
    u WX = 0, WY = 0, R0 = 0, R1 = 0, D = 0, tot = 0; for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) { u s = 0; for (int y = 0; y < L; y++) s += H[i * L + y] * W[(L - (j * y) % L) % L] % P; u N = s % P * inv % P; tot += N; u w0 = w(i, j, k - 1), w1 = w(i, j, k); R0 = (R0 + N * w0) % P; R1 = (R1 + N * w1) % P; if (X[i * m + j]) WX = (WX + N * w0) % P; if (Y[i * m + j]) WY = (WY + N * w1) % P; if (i == k) D = (D + N * ((j - i + (long long)P) % P)) % P; }
    printf("%llu %llu %llu %llu %llu %llu %llu\n", P, WX, WY, R0, R1, D, tot % P); fflush(stdout); } }
