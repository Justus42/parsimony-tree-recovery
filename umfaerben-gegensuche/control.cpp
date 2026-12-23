// the sixteen pairs of ordnung-eins/alle-ordnungen/level.txt, regenerated with its generator
#include <functional>
#include <numeric>
#include "leafstep.h"
typedef uint32_t u; int n; mt19937 rng;
struct T0 { int L[60], R[60], root; };
T0 grow(bool cat) { T0 t; t.root = 1; for (int k = 2; k < n; k++) { int nn = n + k - 2; vector<int *> slot; function<void(int *)> rec = [&](int *p) { slot.push_back(p); if (*p >= n) { rec(&t.L[*p]); rec(&t.R[*p]); } }; rec(&t.root); int *p = cat ? &t.root : slot[rng() % slot.size()]; t.L[nn] = *p; t.R[nn] = k; *p = nn; } return t; }
T0 nni(T0 t) { while (true) { int v = n + rng() % (n - 2); int *a = &t.L[v], *b = &t.R[v]; if (rng() & 1) swap(a, b); if (*a < n) continue; swap(rng() & 1 ? t.L[*a] : t.R[*a], *b); return t; } }
T0 relabel(T0 t) { vector<int> p(n); iota(p.begin(), p.end(), 0); shuffle(p.begin() + 1, p.end(), rng); for (int v = n; v < 2 * n - 2; v++) { if (t.L[v] < n) t.L[v] = p[t.L[v]]; if (t.R[v] < n) t.R[v] = p[t.R[v]]; } return t; }
Tree conv(const T0 &t) { Tree r; r.m = n; memset(r.nb, -1, sizeof r.nb); r.nb[0][0] = t.root; r.nb[t.root][0] = 0; function<void(int)> rec = [&](int v) { if (v < n) return; int q = 1; for (int c : {t.L[v], t.R[v]}) { r.nb[v][q++] = c; r.nb[c][0] = v; rec(c); } }; rec(t.root); return r; }
int main() { for (auto p : {pair<int, int>{12, 1}, {12, 2}, {15, 1}, {18, 1}}) { n = p.first; rng.seed(p.second); int k = (n - 3) / 3; for (int mode = 0; mode < 4; mode++) { T0 T = grow(mode & 1), S = mode < 2 ? nni(T) : relabel(T); LeafStep e(conv(T), k); e.eval(conv(S)); printf("n = %d k = %d mode %d lead %.4f W mean %+.4f  sum W / lead %.3f\n", n, k, mode, e.lead[k] / e.size[k], e.dist[k] / n / e.size[k], e.dist[k] / e.lead[k]); } } }
