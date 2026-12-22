// Largest |E[tau^2 (l(x,S') - l(x,S''))]| found by hill climbing over T and TBR neighbours S', S'' on n leaves (uniform characters, exact sums).
// build: g++ -O3 -march=native -o tbr_step tbr_step.cpp      usage: ./tbr_step n seconds seed
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> G;              // adjacency, leaves 0..n-1, inner nodes n..2n-3
int n, N; mt19937_64 rng; vector<vector<int8_t>> col;
void link(G& g, int a, int b) { g[a].push_back(b); g[b].push_back(a); }
void cut(G& g, int a, int b) { g[a].erase(find(g[a].begin(), g[a].end(), b)); g[b].erase(find(g[b].begin(), g[b].end(), a)); }
vector<pair<int,int>> comp(const G& g, int r) { vector<pair<int,int>> e; vector<pair<int,int>> st = {{r, -1}}; while (!st.empty()) { auto [x, p] = st.back(); st.pop_back(); for (int y : g[x]) if (y != p) e.push_back({x, y}), st.push_back({y, x}); } return e; }
G randomTree() { G g(2 * n - 2); link(g, 0, n); link(g, 1, n); link(g, 2, n); for (int i = 3; i < n; i++) { auto e = comp(g, 0); auto [a, b] = e[rng() % e.size()]; int q = n + i - 2; cut(g, a, b); link(g, a, q); link(g, b, q); link(g, i, q); } return g; }
G tbr(G g) {
    auto e = comp(g, 0); auto [a, b] = e[rng() % e.size()]; cut(g, a, b); vector<int> freeNodes;
    int r[2] = {a, b};
    for (int& x : r) if (x >= n) { int u = g[x][0], v = g[x][1]; cut(g, x, u); cut(g, x, v); link(g, u, v); freeNodes.push_back(x); x = u; }
    int at[2], k = 0; for (int i = 0; i < 2; i++) { auto f = comp(g, r[i]); if (f.empty()) { at[i] = r[i]; continue; } auto [u, v] = f[rng() % f.size()]; int q = freeNodes[k++]; cut(g, u, v); link(g, u, q); link(g, v, q); at[i] = q; }
    link(g, at[0], at[1]); return g;
}
void cost(const G& g, vector<int8_t>& out) {
    out.assign(N, 0);
    function<vector<int8_t>(int, int)> f = [&](int x, int p) { if (x < n) return col[x]; vector<int8_t> a; for (int y : g[x]) if (y != p) { auto b = f(y, x); if (a.empty()) a = b; else for (int i = 0; i < N; i++) { int8_t s = a[i] + b[i]; out[i] += (int8_t)(a[i] * b[i]) < 0; a[i] = (s > 0) - (s < 0); } } return a; };
    auto a = f(g[0][0], 0); for (int i = 0; i < N; i++) out[i] += a[i] < 0;
}
int main(int c, char** v) {
    n = atoi(v[1]); double sec = atof(v[2]); rng.seed(atoi(v[3])); N = 1 << (n - 1);
    for (int i = 0; i < n; i++) { vector<int8_t> a(N); for (int x = 0; x < N; x++) a[x] = i && (x >> (i - 1) & 1) ? -1 : 1; col.push_back(a); }
    double best = 0; clock_t t0 = clock(); auto el = [&] { return double(clock() - t0) / CLOCKS_PER_SEC; };
    double mu = n / 3. - 2 / 9. * (1 - pow(-.5, n));
    while (el() < sec) {
        G T = randomTree(), S = randomTree(), R = tbr(S); vector<int8_t> t, s, r; cost(T, t); cost(S, s); cost(R, r);
        auto val = [&] { double a = 0; for (int i = 0; i < N; i++) a += (t[i] - mu) * (t[i] - mu) * (s[i] - r[i]); return fabs(a / N); };
        double cur = val(); int stale = 0;
        while (stale < 150 && el() < sec) {
            auto t1 = t, s1 = s, r1 = r; G T1 = T, S1 = S, R1 = R; int k = rng() % 3;
            if (k == 0) T1 = tbr(T), cost(T1, t1); else if (k == 1) R1 = tbr(S), cost(R1, r1); else S1 = R, R1 = tbr(R), s1 = r, cost(R1, r1);
            swap(t, t1); swap(s, s1); swap(r, r1); double nv = val();
            if (nv > cur + 1e-12) cur = nv, T = T1, S = S1, R = R1, stale = 0; else swap(t, t1), swap(s, s1), swap(r, r1), stale++;
        }
        best = max(best, cur);
    }
    printf("n = %d: largest |E[tau^2 (l(S') - l(S''))]| found %.4f\n", n, best);
}
