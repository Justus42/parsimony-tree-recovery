// Search for a pair T,S for which NO (cherry ij of T, leaf l) satisfies the three-leaf step in the whole range n+2a>=3k+3.
// Rest(z) = Delta(T,S) - (1+2z) Delta(T-ij) - 2z Delta(T-ijl);  value(ij,l) = min over rows k of c_k(Rest)/c_k(Delta); objective = max over (ij,l).
// usage: drei n seed secs mode [K] ; mode 0: random T; 1: T fixed shape with all ends double cherries (T moves keep nothing fixed: only S moves + label swaps);
//        3: T a caterpillar; 4: T random, start from the pairs with n leaves on stdin
//        2: read pairs from stdin and report strong value (one (ij,l) for all k) and weak value (choice may depend on k)
#include "dl.h"
static Rows Rw; static int n; static ll evs = 0;
struct Cand { int i, j, l; };
static Dv restof(const Dv& D, const Dv& D2, const Dv& D3) { Dv r = D; for (int k = 1; k < 16; k++) r[k] -= D2[k] + 2 * D2[k - 1] + 2 * D3[k - 1]; return r; }
static vector<Cand> order_; 
static double value(const Tree& T, const Tree& S, double thr, Cand* arg = nullptr, vector<double>* weak = nullptr) {
  auto cT = clusters(T), cS = clusters(S); if (!weak && trivial(cT, cS, n)) return 9;
  if (cT == cS) return 9; Dv D; evalD(T, S, 0, D); evs++; int R = Rw.w.size(); vector<double> den(R); for (int r = 0; r < R; r++) den[r] = Rw.val(r, D); auto ch = cherries(T); double best = -1e9; if (weak) weak->assign(R, -1e9);
  map<pair<int, int>, Dv> d2; auto one = [&](int i, int j, int l) { auto it = d2.find({i, j}); if (it == d2.end()) { Dv x; evalD(T, S, 1u << i | 1u << j, x); it = d2.emplace(make_pair(i, j), x).first; } Dv D3; evalD(T, S, 1u << i | 1u << j | 1u << l, D3); Dv q = restof(D, it->second, D3); double m = 1e9; for (int r = 0; r < R; r++) { double v = Rw.val(r, q) / den[r]; m = min(m, v); if (weak) (*weak)[r] = max((*weak)[r], v); } if (m > best) { best = m; if (arg) *arg = {i, j, l}; } return m > thr; };
  set<array<int, 3>> done; auto is = [&](int i, int j) { for (auto& c : ch) if ((c[0] == i && c[1] == j) || (c[0] == j && c[1] == i)) return true; return false; };
  if (!weak) for (size_t q = 0; q < order_.size(); q++) { Cand c = order_[q]; if (!is(c.i, c.j)) continue; done.insert({c.i, c.j, c.l}); if (one(c.i, c.j, c.l)) { order_.erase(order_.begin() + q); order_.insert(order_.begin(), c); return best; } }
  for (auto& c : ch) for (int l = 0; l < n; l++) if (l != c[0] && l != c[1]) { if (done.count({c[0], c[1], l}) || done.count({c[1], c[0], l})) continue; if (one(c[0], c[1], l)) { order_.insert(order_.begin(), {c[0], c[1], l}); if (order_.size() > 6) order_.pop_back(); return best; } }
  return best; }
static Tree dbl(int n, mt19937& g) { // random tree in which every end is a double cherry; remaining leaves are put on inner edges
  int e = max(2, (int)(2 + g() % max(1, n / 4 - 1))); while (4 * e > n) e--; if (e < 2) return rnd(n, g); string s; vector<string> b; int c = 0; for (int i = 0; i < e; i++) { char q[80]; sprintf(q, "((%d,%d),(%d,%d))", c, c + 1, c + 2, c + 3); c += 4; b.push_back(q); }
  int k = n - c; while (b.size() > 2 || k > 0) { if (k > 0 && (b.size() == 2 || g() % 2)) { int i = g() % b.size(); b[i] = "(" + b[i] + "," + to_string(c++) + ")"; k--; } else { int i = g() % b.size(); string x = b[i]; b.erase(b.begin() + i); int j = g() % b.size(); b[j] = "(" + b[j] + "," + x + ")"; } } return parse("(" + b[0] + "," + b[1] + ")"); }
int main(int ac, char** av) { n = atoi(av[1]); mt19937 g(atoi(av[2])); double secs = atof(av[3]); int mode = atoi(av[4]), K = ac > 5 ? atoi(av[5]) : 40; initA(31); auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  if (mode == 2) { string a, b; while (cin >> a >> b) { Tree T = parse(a), S = parse(b); n = T.n; Rw.init(n, K); vector<double> w; Cand c; double v = value(T, S, 1e18, &c, &w); int r = min_element(w.begin(), w.end()) - w.begin(); printf("n=%d strong %.6f (cherry %d,%d leaf %d) weak %.6f at row %d%s\n", n, v, c.i, c.j, c.l, w[r], r < K ? r + 1 : r - K, r < K ? "" : " (limit)"); } return 0; }
  vector<pair<Tree, Tree>> st; if (mode == 4) { string a, b; while (cin >> a >> b) { Tree T = parse(a), S = parse(b); if (T.n == n) st.push_back({T, S}); } }
  string cat = "0"; for (int i = 1; i < n; i++) cat = "(" + cat + "," + to_string(i) + ")"; const Tree Cat = parse(cat);
  Rw.init(n, K); double glob = 9; string ex; ll np = 0; int runs = 0, bad = 0;
  while (el() < secs) { runs++; Tree T = mode == 1 ? dbl(n, g) : mode == 3 ? Cat : rnd(n, g), S = T; if (g() % 2) S = rnd(n, g); else for (int i = 0, m = 2 + g() % 6; i < m; i++) spr(S, g); if (mode == 4) { auto& q = st[runs % st.size()]; T = q.first; S = q.second; } order_.clear(); double v = value(T, S, 1e18); int stall = 0, lim = 3000; double T0 = mode == 4 ? 0.01 : 0.05; int it = 0; int maxit = 1500 + 200 * n;
    for (it = 0; it < maxit && el() < secs; it++) { Tree T2 = T, S2 = S; int c = g() % 8; if (mode == 1 || mode == 3) { if (c < 5) spr(S2, g, g() % 2 ? 3 : 99); else swapl(S2, g() % n, g() % n); } else { if (c < 4) spr(S2, g, g() % 2 ? 3 : 99); else if (c < 5) swapl(S2, g() % n, g() % n); else if (c < 7) spr(T2, g, g() % 2 ? 3 : 99); else { spr(T2, g); spr(S2, g); } }
      double te = T0 * pow(1 - (double)it / maxit, 2) + 1e-5, thr = v - te * log((g() + 1.) / 4294967296.); double w = value(T2, S2, thr); np++; if (w > thr) continue; v = w; T = T2; S = S2; if (v < glob - 1e-9) { glob = v; ex = str(T) + " " + str(S); if (v < -1e-9) { printf("BAD %.6f %s\n", v, ex.c_str()); fflush(stdout); bad++; } } }
    if (v < -1e-7) bad++; }
  printf("n=%d mode %d seed %s runs %d pairs %lld min best value %.6f %s bad %d\n", n, mode, av[2], runs, np, glob, ex.c_str(), bad); }
