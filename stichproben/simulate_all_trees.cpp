// How many random characters from A_k(T) until T is the unique most parsimonious tree?  Compares T with ALL trees.
// g++ -O3 -march=native -std=c++17 -o /tmp/sim simulate_all_trees.cpp
// /tmp/sim n k trials mmax seed     prints for each shape of T the smallest m with estimated success >= 0.5 and >= 0.9
#include <bits/stdc++.h>
using namespace std;
typedef vector<array<int, 2>> Tree;                  // edges; leaves 0..n-1, inner nodes 100,101,...
Tree insert_leaf(const Tree& t, size_t e, int leaf) {
    Tree q = t; int w = 100 + leaf - 2; auto old = q[e];
    q[e] = {old[0], w}; q.push_back({w, old[1]}); q.push_back({leaf, w}); return q;
}
string code(vector<vector<int>>& a, int x, int p) {
    if (x < 100) return "o";
    vector<string> c; for (int y : a[x]) if (y != p) c.push_back(code(a, y, x));
    sort(c.begin(), c.end()); string s = "("; for (auto& q : c) s += q; return s + ")";
}
vector<vector<int>> adj(const Tree& t) { vector<vector<int>> a(200); for (auto& e : t) { a[e[0]].push_back(e[1]); a[e[1]].push_back(e[0]); } return a; }
string shape(const Tree& t) { auto a = adj(t); string b; for (int x = 100; x < 200; x++) if (!a[x].empty()) { string s = code(a, x, -1); if (b.empty() || s < b) b = s; } return b; }
void score(const Tree& t, int n, uint8_t* v) {       // Fitch, rooted at leaf 0, which always has colour 0
    auto a = adj(t); vector<array<int, 3>> ord;
    function<void(int, int)> rec = [&](int x, int p) {
        if (x < 100) return; int c[2], k = 0; for (int y : a[x]) if (y != p) { rec(y, x); c[k++] = y; } ord.push_back({x, c[0], c[1]});
    };
    int r = a[0][0]; rec(r, 0); int st[200];
    for (uint32_t x = 0; x < (1u << (n - 1)); x++) {
        st[0] = 1; for (int i = 1; i < n; i++) st[i] = 1 + ((x >> (i - 1)) & 1);
        int s = 0; for (auto& o : ord) { int m = st[o[1]] & st[o[2]]; if (!m) { m = 3; s++; } st[o[0]] = m; }
        v[x] = s + !(st[r] & st[0]);
    }
}
int main(int argc, char** argv) {
    int n = atoi(argv[1]), k = atoi(argv[2]), trials = atoi(argv[3]), M = atoi(argv[4]); mt19937_64 g(atoi(argv[5]));
    vector<Tree> cur = {{{0, 100}, {1, 100}, {2, 100}}};
    for (int l = 3; l < n; l++) { vector<Tree> nx; for (auto& t : cur) for (size_t e = 0; e < t.size(); e++) nx.push_back(insert_leaf(t, e, l)); cur.swap(nx); }
    size_t N = cur.size(), C = 1u << (n - 1); map<string, size_t> shapes; vector<uint8_t> s(N * C);   // one row per tree
    for (size_t i = 0; i < N; i++) { shapes.emplace(shape(cur[i]), i); score(cur[i], n, &s[i * C]); }
    vector<uint8_t> col(N * C); for (size_t x = 0; x < C; x++) for (size_t i = 0; i < N; i++) col[x * N + i] = s[i * C + x];
    vector<uint8_t>().swap(s);
    printf("n=%d k=%d trees=%zu shapes=%zu trials=%d  (n/k) ln n = %.1f\n", n, k, N, shapes.size(), trials, n * log(n) / k);
    for (auto& sh : shapes) {
        size_t T = sh.second; vector<uint32_t> A; for (size_t x = 0; x < C; x++) if (col[x * N + T] == k) A.push_back(x);
        // exact mean: does T win on the whole class?
        vector<long long> tot(N); for (auto x : A) for (size_t i = 0; i < N; i++) tot[i] += col[x * N + i];
        long long gap = LLONG_MAX; for (size_t i = 0; i < N; i++) if (i != T) gap = min(gap, tot[i] - tot[T]);
        vector<int> ok(M + 1); vector<uint16_t> sum(N);
        for (int r = 0; r < trials; r++) {
            fill(sum.begin(), sum.end(), 0);
            for (int m = 1; m <= M; m++) {
                const uint8_t* c = &col[(size_t)A[g() % A.size()] * N]; for (size_t i = 0; i < N; i++) sum[i] += c[i];
                uint16_t best = 65535; uint16_t own = sum[T]; sum[T] = 65535; for (size_t i = 0; i < N; i++) best = min(best, sum[i]); sum[T] = own;
                ok[m] += own < best;
            }
        }
        int m50 = 0, m90 = 0; for (int m = 1; m <= M; m++) { if (!m50 && ok[m] >= .5 * trials) m50 = m; if (!m90 && ok[m] >= .9 * trials) m90 = m; }
        printf("%s |A_k|/2=%zu gap/2=%lld m50=%d m90=%d P(m90)=%.3f\n", sh.first.c_str(), A.size(), gap, m50, m90, m90 ? ok[m90] / (double)trials : 0.); fflush(stdout);
    }
}
