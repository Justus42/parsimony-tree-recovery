// Random characters from A_k(T) for larger n, T against its 2(n-3) nearest neighbours (NNI) only.
// Beating the neighbours is necessary for being the unique most parsimonious tree, so m90 here is a LOWER estimate.
// g++ -O3 -march=native -std=c++17 -o /tmp/nni simulate_neighbours.cpp
// /tmp/nni shape n k trials seed     shape: cat (caterpillar), bal (balanced), rnd (random)
#include <bits/stdc++.h>
using namespace std;
typedef long double R; mt19937_64 g; double U() { return uniform_real_distribution<double>(0, 1)(g); }
int n, k; vector<array<int, 2>> ch; vector<int> sz, par; vector<vector<R>> X, Y;   // X[m][c]: message a at cost c, Y: message *
int J(int a, int b) { return !a ? b : !b ? a : a == b ? a : 0; }                     // 0 = *, 1 = a, 2 = b
int build(vector<int> l, const string& s) {                                        // rooted tree on the leaves l
    if (l.size() == 1) return l[0];
    size_t c = s == "cat" ? 1 : s == "bal" ? l.size() / 2 : 1 + g() % (l.size() - 1);
    int a = build(vector<int>(l.begin(), l.begin() + c), s), b = build(vector<int>(l.begin() + c, l.end()), s), v = ch.size();
    ch.push_back({a, b}); sz.push_back(sz[a] + sz[b]); par.push_back(-1); par[a] = par[b] = v; return v;
}
vector<int> up, dn;
void draw(int v, int msg, int c) {                    // uniform colouring of the subtree v with this message and cost
    up[v] = msg; if (v < n) return;
    int a = ch[v][0], b = ch[v][1]; auto &Xa = X[sz[a]], &Xb = X[sz[b]], &Ya = Y[sz[a]], &Yb = Y[sz[b]];
    R tot = 0; int pa = 0, pb = 0, pc = 0; int o = msg ? msg : 1;
    auto opt = [&](R w, int ma, int mb, int ca) { if (w <= 0) return; tot += w; if (U() * tot < w) pa = ma, pb = mb, pc = ca; };
    for (int i = 0; i <= c; i++) {
        if (msg) { opt(Xa[i] * Xb[c - i], o, o, i); opt(Xa[i] * Yb[c - i], o, 0, i); opt(Ya[i] * Xb[c - i], 0, o, i); }
        else { opt(Ya[i] * Yb[c - i], 0, 0, i); if (i < c) { opt(Xa[i] * Xb[c - 1 - i], 1, 2, i); opt(Xa[i] * Xb[c - 1 - i], 2, 1, i); } }
    }
    int cost = c - (!msg && pa); draw(a, pa, pc); draw(b, pb, cost - pc);
}
int main(int argc, char** argv) {
    string s = argv[1]; n = atoi(argv[2]); k = atoi(argv[3]); int trials = atoi(argv[4]); g.seed(atoi(argv[5]));
    ch.assign(n, {-1, -1}); sz.assign(n, 1); par.assign(n, -1); vector<int> l(n - 1); iota(l.begin(), l.end(), 1); int root = build(l, s), V = ch.size();
    X.assign(n + 1, vector<R>(k + 1)); Y = X; X[1][0] = 1;
    for (int m = 2; m <= n; m++) for (int c = 0; c <= k; c++) { X[m][c] = X[m - 1][c] + Y[m - 1][c]; Y[m][c] = c ? 2 * X[m - 1][c - 1] : 0; }
    up.assign(V, 0); dn = up; int M = 12 * n * log(n) / k + 200; vector<int> ok(M + 1); vector<array<int, 2>> sum(V);
    for (int r = 0; r < trials; r++) {
        for (auto& q : sum) q = {0, 0};
        for (int m = 1; m <= M; m++) {
            R w[3] = {Y[n - 1][k], X[n - 1][k], X[n - 1][k - 1]}, t = U() * (w[0] + w[1] + w[2]);
            up[0] = 1; int q = t < w[0] ? 0 : t < w[0] + w[1] ? 1 : 2; draw(root, q, k - (q == 2));
            dn[root] = 1; for (int v = V - 1; v >= n; v--) { int a = ch[v][0], b = ch[v][1]; dn[a] = J(dn[v], up[b]); dn[b] = J(dn[v], up[a]); }
            for (int v = n; v < V; v++) if (v != root) {                  // inner edge v - parent: subtrees A, B below, C, D above
                int p = par[v], A = up[ch[v][0]], B = up[ch[v][1]], C = up[ch[p][0] == v ? ch[p][1] : ch[p][0]], D = dn[p];
                if (!A || !B || !C || !D) continue;
                if (A == B && C == D && A != C) sum[v][0]++, sum[v][1]++;
                if (A != B && C != D) sum[v][A == C ? 0 : 1]--;          // AC|BD or AD|BC saves one change
            }
            bool good = true; for (int v = n; v < V && good; v++) if (v != root) good = sum[v][0] > 0 && sum[v][1] > 0;
            ok[m] += good;
        }
    }
    int m50 = 0, m90 = 0; for (int m = 1; m <= M; m++) { if (!m50 && ok[m] >= .5 * trials) m50 = m; if (!m90 && ok[m] >= .9 * trials) m90 = m; }
    double u = n * log(n) / k; auto f = [&](int m) { return m ? to_string(m) + " (" + to_string(m / u).substr(0, 5) + ")" : ">" + to_string(M); };
    printf("%s n=%d k=%d (n/k)ln n=%.1f  m50=%s m90=%s\n", s.c_str(), n, k, u, f(m50).c_str(), f(m90).c_str());
}
