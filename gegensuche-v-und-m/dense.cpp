// usage: dense nmax beam seconds seed doublings. rooted places are combined by joins and small rearranged cores; score of a place g is
// M' = 3 (17/18 + E[tau^2 W] / (2 E[tau W])) of the tree obtained by doubling g again and again (g,g) and closing with an edge.
// Moments are carried relative to n/3, so sizes up to millions are harmless in double precision.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <string>
#include <random>
#include <algorithm>
#include <chrono>
using namespace std;
struct Mo { double n0 = 0, n1 = 0, n2 = 0, e0 = 0, e1 = 0, e2 = 0; };
static inline Mo mul(const Mo &a, const Mo &b) { Mo r; r.n0 = a.n0 * b.n0; r.n1 = a.n1 * b.n0 + a.n0 * b.n1; r.n2 = a.n2 * b.n0 + 2 * a.n1 * b.n1 + a.n0 * b.n2; r.e0 = a.e0 * b.n0 + a.n0 * b.e0; r.e1 = a.e1 * b.n0 + a.e0 * b.n1 + a.n1 * b.e0 + a.n0 * b.e1; r.e2 = a.e2 * b.n0 + 2 * a.e1 * b.n1 + a.e0 * b.n2 + a.n2 * b.e0 + 2 * a.n1 * b.e1 + a.n0 * b.e2; return r; }
static inline Mo shift(const Mo &a, double c, double cs) { double d = cs - c; Mo r; r.n0 = a.n0; r.n1 = a.n1 + c * a.n0; r.n2 = a.n2 + 2 * c * a.n1 + c * c * a.n0; r.e0 = a.e0 + d * r.n0; r.e1 = a.e1 + c * a.e0 + d * r.n1; r.e2 = a.e2 + 2 * c * a.e1 + c * c * a.e0 + d * r.n2; return r; }
static inline void add(Mo &a, const Mo &b) { a.n0 += b.n0; a.n1 += b.n1; a.n2 += b.n2; a.e0 += b.e0; a.e1 += b.e1; a.e2 += b.e2; }
typedef array<Mo, 16> St; static const int IX[9] = {5, 6, 7, 9, 10, 11, 13, 14, 15};
struct G { St s; long n; bool same; string name; double score = 99; };
static G leaf() { G g; g.n = 1; g.same = true; g.name = "o"; Mo a; a.n0 = .5; g.s = St(); g.s[5] = g.s[10] = shift(a, -1.0 / 3, -1.0 / 3); return g; }
static St joinS(const St &a, const St &b) { St r = St(); for (int i : IX) if (a[i].n0 > 0) for (int j : IX) if (b[j].n0 > 0) { int t = (i >> 2) & (j >> 2), s = (i & 3) & (j & 3), ct = !t, cs = !s; if (!t) t = 3; if (!s) s = 3; add(r[4 * t + s], shift(mul(a[i], b[j]), ct, cs)); } return r; }
static double close(const St &a, const St &b) { Mo z; for (int i : IX) if (a[i].n0 > 0) for (int j : IX) if (b[j].n0 > 0) add(z, shift(mul(a[i], b[j]), !((i >> 2) & (j >> 2)), !((i & 3) & (j & 3)))); double mu = z.n1, c = z.e1 - mu * z.e0, q = z.e2 - 2 * mu * z.e1 + mu * mu * z.e0; return c > -1e-13 ? 99 : 3 * (17.0 / 18 + q / (2 * c)); }
static int DB = 7;
static double score(const St &s) { St x = s; for (int i = 0; i < DB; i++) x = joinS(x, x); return close(x, x); }
// cores: T0, S0 rooted on slots 0..k-1, written as fold lists
struct Core { int k; vector<array<int, 3>> t, s; const char *nm; }; // node index k.. = result of (a,b)
static vector<Core> cores = {{3, {{0, 1, 3}, {3, 2, 4}}, {{0, 2, 3}, {3, 1, 4}}, "N"}, {4, {{0, 1, 4}, {2, 3, 5}, {4, 5, 6}}, {{0, 2, 4}, {1, 3, 5}, {4, 5, 6}}, "Q"}, {4, {{0, 1, 4}, {4, 2, 5}, {5, 3, 6}}, {{2, 3, 4}, {4, 1, 5}, {5, 0, 6}}, "R"}, {4, {{0, 1, 4}, {2, 3, 5}, {4, 5, 6}}, {{0, 2, 4}, {4, 1, 5}, {5, 3, 6}}, "P"}, {4, {{0, 1, 4}, {4, 2, 5}, {5, 3, 6}}, {{0, 2, 4}, {1, 3, 5}, {4, 5, 6}}, "p"}, {4, {{0, 1, 4}, {4, 2, 5}, {5, 3, 6}}, {{1, 2, 4}, {4, 3, 5}, {5, 0, 6}}, "K"}};
static St coreS(const Core &c, const St *const *b) { St r = St(); int mt[8], ms[8]; auto rec = [&](auto &self, int q, const Mo &p) -> void { if (q == c.k) { int ct = 0, cs = 0; for (auto &x : c.t) { int z = mt[x[0]] & mt[x[1]]; if (!z) { z = 3; ct++; } mt[x[2]] = z; } for (auto &x : c.s) { int z = ms[x[0]] & ms[x[1]]; if (!z) { z = 3; cs++; } ms[x[2]] = z; } add(r[4 * mt[2 * c.k - 2] + ms[2 * c.k - 2]], shift(p, ct, cs)); return; } for (int i : IX) if ((*b[q])[i].n0 > 0) { mt[q] = i >> 2; ms[q] = i & 3; self(self, q + 1, q ? mul(p, (*b[q])[i]) : (*b[q])[i]); } }; rec(rec, 0, Mo()); return r; }
int main(int, char **v) {
    int N = atoi(v[1]), B = atoi(v[2]); double secs = atof(v[3]); mt19937_64 r(atoi(v[4])); DB = atoi(v[5]); auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    vector<vector<G>> P(N + 1); vector<G> com(N + 1); com[1] = leaf(); for (int n = 2; n <= N; n++) { com[n].n = n; com[n].same = true; com[n].name = to_string(n); com[n].s = joinS(com[n - 1].s, com[1].s); } com[1].name = "1"; G best; long ev = 0;
    auto put = [&](G &&g) { g.score = score(g.s); ev++; if (g.score > 90) return; auto &p = P[g.n]; for (auto &q : p) if (fabs(q.score - g.score) < 1e-10) return; if (g.score < best.score) best = g; p.push_back(move(g)); if ((int)p.size() > 2 * B) { sort(p.begin(), p.end(), [](const G &a, const G &b) { return a.score < b.score; }); size_t keep = B; for (size_t i = B; i < p.size() && keep < (size_t)B + B / 4; i++) if (r() % 4 == 0) swap(p[keep++], p[i]); p.resize(keep); } };
    auto pick = [&](int n) -> const G & { if (P[n].empty() || r() % 3 == 0) return com[n]; size_t k = P[n].size(); size_t i = min(r() % k, r() % k); return P[n][i]; };
    while (el() < secs) { int n = 3 + r() % (N - 2); int kind = r() % 3; if (kind == 0) { int a = 1 + r() % (n - 1); const G &x = pick(a), &y = pick(n - a); if (x.same && y.same) continue; G g; g.n = n; g.same = false; g.name = "(" + x.name + "," + y.name + ")"; g.s = joinS(x.s, y.s); put(move(g)); }
        else { const Core &c = cores[kind == 1 ? 0 : r() % cores.size()]; if (n < c.k) continue; vector<int> cut{0, n}; while ((int)cut.size() <= c.k) { int z = 1 + r() % (n - 1); if (find(cut.begin(), cut.end(), z) == cut.end()) cut.push_back(z); } sort(cut.begin(), cut.end()); const St *b[4]; string nm = c.nm; nm += "["; for (int i = 0; i < c.k; i++) { const G &x = pick(cut[i + 1] - cut[i]); b[i] = &x.s; nm += x.name + (i < c.k - 1 ? "," : "]"); } G g; g.n = n; g.same = false; g.name = nm; g.s = coreS(c, b); put(move(g)); } }
    printf("nmax %d evals %ld best %.6f: place with %ld leaves %s\n", N, ev, best.score, best.n, best.name.c_str()); St x = best.s; for (int i = 0; i < 22; i++) { x = joinS(x, x); if (i % 3 == 0 || i > 19) printf("  n=%ld: %.6f", best.n << (i + 2), close(x, x)); } puts("");
}
