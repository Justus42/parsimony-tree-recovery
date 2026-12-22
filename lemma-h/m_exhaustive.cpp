// Exhaustive check of conjecture M: every pair (T, S) of binary trees with n leaves, T up to relabelling.
// build: g++ -O3 -march=native -fopenmp -o m_exhaustive m_exhaustive.cpp      usage: ./m_exhaustive n      prints the smallest H'(1)/H(1) - (n-5)/3 as an exact fraction and how often it occurs
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef long long ll;
int n, N;                                   // leaf 0 has colour a, so N = 2^(n-1) characters
struct Tree { int m, top, c[24][2], p[24]; };   // rooted at leaf 0; leaves 1..n-1, internal nodes n..
typedef vector<int8_t> Col;
vector<Col> leafcol;
Tree start() { Tree t; t.m = 3; t.top = n; t.c[n][0] = 1; t.c[n][1] = 2; t.p[1] = t.p[2] = n; t.p[n] = -1; return t; }
Tree insert(Tree t, int e) {                // hang leaf t.m on the edge above node e
    int x = t.m, q = n + x - 2, f = t.p[e];
    t.c[q][0] = e; t.c[q][1] = x; t.p[q] = f; t.p[e] = t.p[x] = q;
    if (f < 0) t.top = q; else t.c[f][t.c[f][1] == e] = q;
    t.m++; return t;
}
vector<int> edges(const Tree& t) { vector<int> v; for (int i = 1; i < t.m; i++) v.push_back(i); for (int i = 0; i < t.m - 2; i++) v.push_back(n + i); return v; }
const int8_t* fitch(const Tree& t, int x, vector<Col>& buf, int8_t* out) {
    if (x < n) return leafcol[x].data();
    const int8_t *A = fitch(t, t.c[x][0], buf, out), *B = fitch(t, t.c[x][1], buf, out);
    int8_t* o = buf[x].data();
    for (int i = 0; i < N; i++) { int8_t s = A[i] + B[i]; out[i] += (int8_t)(A[i] * B[i]) < 0; o[i] = (s > 0) - (s < 0); }
    return o;
}
void cost(const Tree& t, vector<Col>& buf, int8_t* out) {
    memset(out, 0, N);
    const int8_t* A = fitch(t, t.top, buf, out);
    for (int i = 0; i < N; i++) out[i] += A[i] < 0;           // leaf 0 has message +1
}
string shape(const Tree& t) {               // canonical unrooted shape: smallest rooted code over all leaves
    vector<vector<int>> g(2 * n);
    auto add = [&](int a, int b) { g[a].push_back(b); g[b].push_back(a); };
    add(0, t.top); for (int i = 0; i < n - 2; i++) { add(n + i, t.c[n + i][0]); add(n + i, t.c[n + i][1]); }
    function<string(int, int)> f = [&](int x, int p) { if (x < n && p >= 0) return string("x"); vector<string> v; for (int y : g[x]) if (y != p) v.push_back(f(y, x)); sort(v.begin(), v.end()); string s = "("; for (auto& a : v) s += a; return s + ")"; };
    string b; for (int i = 0; i < n; i++) { string s = f(i, -1); if (b.empty() || s < b) b = s; } return b;
}
int main(int argc, char** argv) {
    n = atoi(argv[1]); N = 1 << (n - 1);
    for (int i = 0; i < n; i++) { Col c(N); for (int x = 0; x < N; x++) c[x] = i && (x >> (i - 1) & 1) ? -1 : 1; leafcol.push_back(c); }
    vector<Tree> L = {start()};             // shapes, grown leaf by leaf
    { int full = n; while (L[0].m < full) { vector<Tree> R; set<string> seen; for (auto& t : L) for (int e : edges(t)) { Tree u = insert(t, e); if (u.m == full) { if (seen.insert(shape(u)).second) R.push_back(u); } else R.push_back(u); }
        if (R[0].m < full) { map<string, Tree> d; int nn = n; for (auto& u : R) { // reduce by rooted shape
              function<string(int)> f = [&](int x) { if (x < nn) return string("x"); string a = f(u.c[x][0]), b = f(u.c[x][1]); if (b < a) swap(a, b); return "(" + a + b + ")"; }; d.emplace(f(u.top), u); }
            R.clear(); for (auto& x : d) R.push_back(x.second); }
        L = R; } }
    int K = L.size(); vector<vector<int16_t>> Q1(K, vector<int16_t>(N)), Q2 = Q1; vector<ll> t1(K), t2(K);
    { vector<Col> buf(2 * n, Col(N)); Col t(N); for (int k = 0; k < K; k++) { cost(L[k], buf, t.data()); for (int i = 0; i < N; i++) { Q1[k][i] = t[i]; Q2[k][i] = t[i] * (t[i] - 1); t1[k] += t[i] * t[i]; t2[k] += t[i] * Q2[k][i]; } } }
    vector<Tree> P = {start()}; while (P[0].m < min(n, 7)) { vector<Tree> R; for (auto& t : P) for (int e : edges(t)) R.push_back(insert(t, e)); P = R; }
    ll ba = 1, bb = 0, cnt = 0, pairs = 0;   // smallest a / b with a = sum t(t-1)(t-s), b = sum t(t-s) = H(1)
    #pragma omp parallel
    {
        vector<Col> buf(2 * n, Col(N)); Col s(N); vector<int16_t> s16(N); ll a0 = 1, b0 = 0, c0 = 0, p0 = 0;
        function<void(const Tree&)> rec = [&](const Tree& t) {
            if (t.m < n) { for (int e : edges(t)) rec(insert(t, e)); return; }
            cost(t, buf, s.data()); for (int i = 0; i < N; i++) s16[i] = s[i];
            for (int k = 0; k < K; k++) {
                int x = 0, y = 0; const int16_t *q1 = Q1[k].data(), *q2 = Q2[k].data(), *q = s16.data();
                for (int i = 0; i < N; i++) { x += q[i] * q1[i]; y += q[i] * q2[i]; }
                ll b = t1[k] - x, a = t2[k] - y;
                if (b == 0) continue;        // H(1) = 0 only for S = T
                p0++; ll d = a * b0 - a0 * b; if (b0 == 0 || d < 0) a0 = a, b0 = b, c0 = 1; else if (d == 0) c0++;
            }
        };
        #pragma omp for schedule(dynamic, 1)
        for (size_t i = 0; i < P.size(); i++) rec(P[i]);
        #pragma omp critical
        { pairs += p0; ll d = a0 * bb - ba * b0; if (b0) { if (bb == 0 || d < 0) ba = a0, bb = b0, cnt = c0; else if (d == 0) cnt += c0; } }
    }
    ll u = 3 * ba - 2 * bb * (n - 5), v = 6 * bb, g = __gcd(llabs(u), v); if (!g) g = 1;
    printf("n = %d: %d shapes of T, %lld pairs, smallest H'(1)/H(1) - (n-5)/3 = %lld/%lld = %.6f, attained by %lld pairs\n", n, K, pairs, u / g, v / g, (double)u / v, cnt);
}
