// Three-leaf step for LARGE trees: the same small rebuilt block (T_B,S_B) with m leaves hangs at each of 2^h ends of a balanced tree.
// Leading behaviour of c_k for k/n fixed: sign of Rest(z) at a saddle z in (0,1]; plus the k->infinity functionals at z=1 (e=0,1).
// Searches blocks for which every cherry and every third leaf (own block, sibling block, farthest block) fails at some z.
// Blocks are trees with n=m+1 leaves whose leaf 0 is the attachment point.   usage: comp m seed secs h
#include "comp.h"
static int H, m; static ll evs = 0;
struct Ctx { array<St, NZ> f; vector<array<St, NZ>> c; }; // f = covector for the block; c[i] = glued subtree with 2^i blocks
// rows: 11 values Rest(z)/(1-z), then the two limit functionals; everything is divided by lambda(z)^n first, 3 lambda(1)/lambda(1)=1 absorbs the n in 3R-(n-8)R
static const int NR = 13; static double Ntot;
static void rows(const double* d, double n, double* r) { for (int i = 0; i < 11; i++) r[i] = d[i] / (1 - zs[i]) / zs[i]; double e = 2e-3, d1 = (d[13] - d[11]) / (2 * e), d2 = (d[13] - 2 * d[12] + d[11]) / (e * e); double R = -d1 / 2, R1 = (-d2 - 4 * R) / 4; r[11] = 3 * R1 + 8 * R; r[12] = 3 * R1 + 9 * R; }
static array<int, 3> lastgood = {-1, -1, -1};
static double value(const Tree& T, const Tree& S, double thr, array<int, 4>* arg = nullptr, bool full = false, vector<array<double, NR>>* dump = nullptr) {
  auto cT = clusters(T), cS = clusters(S); if (cT == cS) return 9; { u32 all = (1u << T.n) - 1; for (u32 c : cT) if (!(c & 1) && __builtin_popcount(c) >= 3 && c != (all ^ 1) && cS.count(c)) { bool same = true; for (u32 d : cT) if ((d & c) == d && !cS.count(d)) { same = false; break; } if (same) return 9; } }
  evs++; Bl b; block(T, S, 0, b); vector<array<St, NZ>> c = {b}; for (int j = 1; j < H; j++) { array<St, NZ> x; for (int i = 0; i < NZ; i++) x[i] = glue(c[j - 1][i], c[j - 1][i], zs[i]); c.push_back(x); }
  vector<const array<St, NZ>*> sib; for (auto& x : c) sib.push_back(&x); auto f = covec(sib); double n = (double)m * (1 << H), M = 1 << H; double d0[NZ]; for (int i = 0; i < NZ; i++) d0[i] = dot(f[i], b[i]); double den[NR]; rows(d0, n, den); double best = -1e9; 
  vector<array<int, 2>> ch; for (auto& q : cherries(T)) if (q[0] && q[1]) ch.push_back(q); map<pair<int, int>, Bl> B2; map<int, array<array<St, NZ>, 2>> other; 
  auto one = [&](int i, int j, int l, int where) { auto it = B2.find({i, j}); if (it == B2.end()) { Bl x; block(T, S, 1u << i | 1u << j, x); it = B2.emplace(make_pair(i, j), x).first; } double d[NZ]; const array<St, NZ>* f3 = &f; Bl b3; const Bl* v3 = &b3;
    if (where == 0) block(T, S, 1u << i | 1u << j | 1u << l, b3); else { v3 = &it->second; auto o = other.find(l); if (o == other.end()) { Bl bl; block(T, S, 1u << l, bl); array<array<St, NZ>, 2> z; auto s2 = sib; s2[0] = &bl; z[0] = covec(s2); array<St, NZ> y = bl; for (int q = 0; q < H - 1; q++) for (int i = 0; i < NZ; i++) y[i] = glue(y[i], c[q][i], zs[i]); auto s3 = sib; s3[H - 1] = &y; z[1] = covec(s3); o = other.emplace(l, z).first; } f3 = &o->second[where - 1]; }
    for (int q = 0; q < NZ; q++) { double L = lam[q]; d[q] = d0[q] - (1 + 2 * zs[q]) / (L * L) * dot(f[q], it->second[q]) - 2 * zs[q] / (L * L * L) * dot((*f3)[q], (*v3)[q]); }
    double r[NR]; rows(d, n, r); double mn = 1e9; array<double, NR> R; for (int q = 0; q < NR; q++) { R[q] = r[q] / den[q] * M; mn = min(mn, R[q]); } if (dump) dump->push_back(R); if (mn > best) { best = mn; if (arg) *arg = {i, j, l, where}; } return mn > thr; };
  if (!full && lastgood[0] >= 0) { auto g = lastgood; for (auto& q : ch) if (minmax(q[0], q[1]) == minmax(g[0], g[1])) if (one(q[0], q[1], g[2], 0)) return best; }
  for (int w = 0; w < 3; w++) for (auto& q : ch) for (int l = 1; l <= m; l++) if (w || (l != q[0] && l != q[1])) if (one(q[0], q[1], l, w)) { if (!w) lastgood = {q[0], q[1], l}; return best; }
  return best; }
int main(int ac, char** av) { m = atoi(av[1]); mt19937 g(atoi(av[2])); double secs = atof(av[3]); H = atoi(av[4]); initJ(); auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (secs == 0) { string a, b; while (cin >> a >> b) { Tree T = parse(a), S = parse(b); m = T.n - 1; array<int, 4> q; vector<array<double, NR>> du; double v = value(T, S, 1e18, &q, true, &du); printf("m=%d h=%d value %.6f best (%d,%d;%d) where %d\n", m, H, v, q[0], q[1], q[2], q[3]); if (ac > 5) for (auto& x : du) { for (double y : x) printf(" %7.3f", y); puts(""); } } return 0; }
  double glob = 9; string ex; int runs = 0, bad = 0; int maxit = 2500 * m; while (el() < secs) { runs++; Tree T = rnd(m + 1, g); shuffle_labels(T, g); Tree S = rnd(m + 1, g); lastgood = {-1, -1, -1}; double v = value(T, S, 1e18); for (int it = 0; it < maxit && el() < secs; it++) { Tree T2 = T, S2 = S; int c = g() % 8; if (c < 4) spr(S2, g, g() % 2 ? 3 : 99); else if (c < 5) swapl(S2, 1 + g() % m, 1 + g() % m); else if (c < 7) spr(T2, g, g() % 2 ? 3 : 99); else { spr(T2, g); spr(S2, g); }
      double te = .1 * pow(1 - (double)it / maxit, 2) + 1e-5, thr = v - te * log((g() + 1.) / 4294967296.); double w = value(T2, S2, thr); if (w > thr) continue; v = w; T = T2; S = S2; if (v < glob - 1e-6) { glob = v; ex = str(T) + " " + str(S); if (v < -1e-6) { printf("BAD %.6f %s\n", v, ex.c_str()); fflush(stdout); } } } if (v < -1e-6) bad++; }
  printf("m=%d h=%d seed %s runs %d evals %lld min best value %.6f %s bad %d\n", m, H, av[2], runs, evs, glob, ex.c_str(), bad); }
