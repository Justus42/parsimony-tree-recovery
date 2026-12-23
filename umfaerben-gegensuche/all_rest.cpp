// all_rest n part parts : every shape of T, every S.  Smallest mean over the suitable ends of Br_j / F_j, for order 1 and for orders 2..36.
#include "rest.h"
#include <set>
#include <functional>
static string canon(const Tree &t, int v, int p) { if (v < t.m) return "o"; vector<string> a; for (int k = 0; k < 3; k++) if (t.nb[v][k] != p) a.push_back(canon(t, t.nb[v][k], v)); sort(a.begin(), a.end()); string s = "("; for (auto &x : a) s += x; return s + ")"; }
static string shape(const Tree &t) { string b = "~"; for (int l = 0; l < t.m; l++) b = min(b, canon(t, t.nb[l][0], l)); return b; }
template <class Fn> void every(int n, Fn f) { // all trees on 0..n-1, inner nodes n..2n-3
    function<void(Tree &, int)> go = [&](Tree &t, int l) { if (l == n) { f(t); return; } int e[4 * MAXM][2], c = 0; for (int v = 0; v < 2 * n - 2; v++) if (v < l || (v >= n && v < n + l - 2)) for (int k = 0; k < (v < n ? 1 : 3); k++) if (t.nb[v][k] > v) { e[c][0] = v; e[c++][1] = t.nb[v][k]; } for (int q = 0; q < c; q++) { Tree u = t; insert_leaf(u, l, n + l - 2, e[q][0], e[q][1]); go(u, l + 1); } };
    Tree t = star3(n); go(t, 3);
}
int main(int c, char **v) {
    int n = atoi(v[1]), part = atoi(v[2]), parts = atoi(v[3]), w1[MAXM]; for (int &x : w1) x = 1; vector<Tree> Ts; set<string> seen;
    Rng r(1); int fail = 0; while (fail < 3000) { Tree t = random_tree(n, r); if (seen.insert(shape(t)).second) { Ts.push_back(t); fail = 0; } else fail++; }
    Rest R(n); long pairs = 0, none = 0, i = 0, neg = 0; double b1 = 9, b2 = 9; int bj = 0; string s1, s2;
    every(n, [&](const Tree &S) { if (i++ % parts != part) return; for (auto &T : Ts) { if (!R.eval(T, S)) continue; pairs++; if (!R.ne) { none++; continue; }
        for (int j = 1; j <= JMAX; j++) { double s = 0, g = 0; for (int q = 0; q < R.ne; q++) { s += R.Br[q][j]; g += R.G[q][j]; } if (g < -1e-7 * R.F[j]) neg++; s /= R.ne * R.F[j]; if (j == 1 && s < b1) { b1 = s; s1 = show(T, w1) + " " + show(S, w1); } if (j > 1 && s < b2) { b2 = s; bj = j; s2 = show(T, w1) + " " + show(S, w1); } } } });
    printf("n=%d part %d/%d shapes %zu pairs %ld without suitable end %ld gain sum negative %ld\n order 1: %.5f %s\n orders 2-36: %.5f at %d %s\n", n, part, parts, Ts.size(), pairs, none, neg, b1, s1.c_str(), b2, bj, s2.c_str());
}
