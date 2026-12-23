// Very large pairs (T, S) built from small rearrangements placed at many ends of a common tree.
// A "part" is a pair of rooted trees on the same leaves. For its 3 x 3 pairs of root messages (a, b, *) it stores
//   P(z) = sum z^t, Q(z) = sum (s - t) z^t   (t, s = parsimony costs inside the part, over all characters),
// as Taylor coefficients at z = 1 up to order 2, times (z^(-1/3) / 2) per leaf. For a complete pair
// Q(z) = (1 - z) H(z), so  X = H'(1)/H(1) - (n-5)/3  comes out without cancellation, in constant time per
// operation, also for n = 10^6. For large n, n (h_k/h_{k-1} - 1) -> 13.5 X at n = 3k+3 (sketch in
// versuche/m-stern.md), so a pair with X < 0 would point to a counterexample. Search, not proof.
//
// Operations: J a b        T = S = (a,b)
//             N a b c      T = ((a,b),c), S = ((a,c),b)
//             R t s a b c d  T and S = rooted shapes number t, s on four slots
// usage: large_pairs ROUNDS KEEP TRIES SEED [MAXN]    (only pairs with n divisible by 3 are reported, so that n = 3k+3 is possible)
// Output: for every size range the pair with the smallest X, as a list of operations read by boundary eval.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
struct Part { double p[9][3], q[9][3]; double n; int op, a[4], t, s; double score[4]; };
struct Shape { int l[3], r[3]; };                    // slots 0..3, inner nodes 4, 5, 6 (root)
static vector<Shape> shapes;
static vector<Part> all;

// Fitch message join on {0:a, 1:b, 2:*}
static inline int msg(int x, int y, int& c) { if (x == 2) return y; if (y == 2) return x; if (x == y) return x; c++; return 2; }
static inline void addmul(double* o, const double* x, const double* y) { o[0] += x[0] * y[0]; o[1] += x[0] * y[1] + x[1] * y[0]; o[2] += x[0] * y[2] + x[1] * y[1] + x[2] * y[0]; }
static inline void power(double* o, const double* x, int c) { o[0] = x[0]; o[1] = x[1]; o[2] = x[2]; while (c--) { o[2] += o[1]; o[1] += o[0]; } }

static Part combine(const Part* const* x, int m, const Shape* T, const Shape* S) {
    Part o{}; int st[4];
    function<void(int, const double*, const double*)> go = [&](int i, const double* p, const double* q) {
        if (i == m) {
            int mt[7], ms[7], ct = 0, cs = 0;
            for (int j = 0; j < m; j++) { mt[j] = st[j] / 3; ms[j] = st[j] % 3; }
            for (int j = 0; j < m - 1; j++) { mt[4 + j] = msg(mt[T->l[j]], mt[T->r[j]], ct); ms[4 + j] = msg(ms[S->l[j]], ms[S->r[j]], cs); }
            double b[3]; for (int j = 0; j < 3; j++) b[j] = q[j] + (cs - ct) * p[j];
            double u[3], v[3]; power(u, p, ct); power(v, b, ct);
            int z = mt[4 + m - 2] * 3 + ms[4 + m - 2];
            for (int j = 0; j < 3; j++) { o.p[z][j] += u[j]; o.q[z][j] += v[j]; }
            return;
        }
        for (int s = 0; s < 9; s++) {
            if (x[i]->p[s][0] == 0) continue;
            double a[3] = {}, b[3] = {}; addmul(a, p, x[i]->p[s]); addmul(b, p, x[i]->q[s]); addmul(b, q, x[i]->p[s]);
            st[i] = s; go(i + 1, a, b);
        }
    };
    double one[3] = {1, 0, 0}, zero[3] = {}; go(0, one, zero);
    for (int i = 0; i < m; i++) o.n += x[i]->n;
    return o;
}
static const Shape join2{{0}, {1}}, nt{{0, 4}, {1, 2}}, ns{{0, 4}, {2, 1}};
static double closeX(const Part& a, const Part& b) {
    const Part* x[2] = {&a, &b}; Part o = combine(x, 2, &join2, &join2);
    double q1 = 0, q2 = 0; for (int s = 0; s < 9; s++) q1 += o.q[s][1], q2 += o.q[s][2];
    return fabs(q1) < 1e-13 ? 1e9 : q2 / q1 + 5.0 / 3;
}
static void build(Part& g) {
    const Part* x[4]; int m = g.op == 'J' ? 2 : g.op == 'N' ? 3 : 4; for (int i = 0; i < m; i++) x[i] = &all[g.a[i]];
    Part o = m == 2 ? combine(x, 2, &join2, &join2) : m == 3 ? combine(x, 3, &nt, &ns) : combine(x, 4, &shapes[g.t], &shapes[g.s]);
    o.op = g.op; copy(g.a, g.a + 4, o.a); o.t = g.t; o.s = g.s; g = o;
}
static void print(int i, map<int, int>& id) {
    if (id.count(i)) return;
    const Part& g = all[i]; int m = g.op == 'L' ? 0 : g.op == 'J' ? 2 : g.op == 'N' ? 3 : 4;
    for (int j = 0; j < m; j++) print(g.a[j], id);
    int z = id.size(); id[i] = z; printf("%d=%c", z, g.op); if (m == 4) printf(",%d,%d", g.t, g.s);
    for (int j = 0; j < m; j++) printf(",%d", id[g.a[j]]);
    printf(";");
}

int main(int argc, char** argv) {
    int rounds = atoi(argv[1]), keep = atoi(argv[2]), tries = atoi(argv[3]); mt19937_64 rng(atoll(argv[4])); double maxn = argc > 5 ? atof(argv[5]) : 3e6;
    // all 15 rooted shapes on four slots, sorted so that their numbers are reproducible
    { set<vector<int>> seen; function<void(vector<int>, vector<int>, int)> go = [&](vector<int> act, vector<int> code, int next) {
          if (act.size() == 1) { if (seen.insert(code).second) { Shape s; for (int i = 0; i < 3; i++) s.l[i] = code[2 * i], s.r[i] = code[2 * i + 1]; shapes.push_back(s); } return; }
          for (size_t i = 0; i < act.size(); i++) for (size_t j = i + 1; j < act.size(); j++) { vector<int> b; for (size_t h = 0; h < act.size(); h++) if (h != i && h != j) b.push_back(act[h]); b.push_back(next); auto c = code; c.push_back(act[i]); c.push_back(act[j]); go(b, c, next + 1); } };
      go({0, 1, 2, 3}, {}, 4); }
    Part leaf{}; leaf.op = 'L'; leaf.n = 1; double e = -1.0 / 3; for (int s : {0, 4}) { leaf.p[s][0] = 0.5; leaf.p[s][1] = 0.5 * e; leaf.p[s][2] = 0.5 * e * (e - 1) / 2; }
    all.push_back(leaf); int same = 0;
    for (int i = 0; i < 20; i++) { Part g{}; g.op = 'J'; g.a[0] = g.a[1] = i; build(g); all.push_back(g); same++; }   // balanced unchanged trees
    vector<int> small = {0, 1, 2, 3, 10}, pool; map<int, pair<double, pair<int, int>>> best;                          // log2 size -> X, pair
    auto rnd = [&](int z) { return (int)(rng() % z); };
    for (int r = 0; r < rounds; r++) {
        vector<Part> cand(tries);
        for (auto& g : cand) {
            auto pick = [&]() { return pool.empty() || rnd(3) == 0 ? (rnd(4) ? small[rnd(small.size())] : rnd(same + 1)) : pool[rnd(pool.size())]; };
            int z = rnd(10); g = Part{}; g.op = z < 5 ? 'J' : z < 9 ? 'N' : 'R';
            for (int i = 0; i < 4; i++) g.a[i] = pick();
            if (g.op == 'J' && rnd(2)) g.a[1] = g.a[0];
            if (g.op == 'R') g.t = rnd(shapes.size()), g.s = rnd(shapes.size());
        }
        vector<char> ok(tries, 0);
        #pragma omp parallel for schedule(dynamic, 64)
        for (int i = 0; i < tries; i++) {
            Part& g = cand[i]; build(g); if (g.n > maxn) continue;
            g.score[0] = closeX(g, all[0]); g.score[1] = closeX(g, all[1]); g.score[2] = closeX(g, all[10]); g.score[3] = closeX(g, g);
            ok[i] = g.score[3] < 1e8;
        }
        int from = all.size(); for (int i = 0; i < tries; i++) if (ok[i]) all.push_back(cand[i]);
        vector<int> cur = pool; for (size_t i = from; i < all.size(); i++) cur.push_back(i);
        for (size_t i = from; i < all.size(); i++) for (int c = 0; c < 4; c++) {
            int o = c == 0 ? 0 : c == 1 ? 1 : c == 2 ? 10 : (int)i; double n = all[i].n + all[o].n; int b = (int)log2(n);
            if (n <= maxn && n >= 9 && fmod(n, 3) == 0 && (!best.count(b) || all[i].score[c] < best[b].first - 1e-12)) best[b] = {all[i].score[c], {(int)i, o}};
        }
        // keep the best by each criterion and by size class, dropping parts with equal values
        set<int> next;
        for (int c = 0; c < 4; c++) {
            sort(cur.begin(), cur.end(), [&](int x, int y) { return all[x].score[c] < all[y].score[c]; });
            map<int, int> cnt; double last = 1e9; int got = 0;
            for (int i : cur) { if (fabs(all[i].score[c] - last) < 1e-10) continue; last = all[i].score[c]; int b = (int)log2(all[i].n); if (got < keep || cnt[b] < keep / 8) next.insert(i), got++, cnt[b]++; }
        }
        // forget parts nobody needs, to bound memory
        vector<char> need(all.size(), 0); function<void(int)> mark = [&](int i) { if (need[i]) return; need[i] = 1; const Part& g = all[i]; int m = g.op == 'L' ? 0 : g.op == 'J' ? 2 : g.op == 'N' ? 3 : 4; for (int j = 0; j < m; j++) mark(g.a[j]); };
        for (int i = 0; i <= same; i++) mark(i);
        for (int i : next) mark(i);
        for (auto& [b, v] : best) mark(v.second.first), mark(v.second.second);
        vector<int> to(all.size()); int c = 0; for (size_t i = 0; i < all.size(); i++) if (need[i]) { to[i] = c; Part g = all[i]; for (int j = 0; j < 4; j++) g.a[j] = to[g.a[j]]; all[c++] = g; }
        all.resize(c); pool.clear(); for (int i : next) pool.push_back(to[i]);
        for (auto& [b, v] : best) v.second = {to[v.second.first], to[v.second.second]};
        if (r % 10 == 9 || r + 1 == rounds) { double m = 1e9; for (auto& [b, v] : best) m = min(m, v.first); fprintf(stderr, "round %d pool %zu smallest X %.6f\n", r + 1, pool.size(), m); }
    }
    for (auto& [b, v] : best) {
        printf("n=%.0f X=%.9f pair=", all[v.second.first].n + all[v.second.second].n, v.first);
        map<int, int> id; print(v.second.first, id); print(v.second.second, id); printf("C,%d,%d\n", id[v.second.first], id[v.second.second]);
    }
}
