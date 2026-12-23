// worst n seconds seed full steps blocks : anneal for the largest  sum_y W_y / lead.
// full 0: levels 2 <= k <= (n-3)/3.   full 1: all orders 1..36 in the coordinate w, G_j / F_j with G from z*W(z).
// start: S = T with a few local moves, or random.  minblocks is not enforced; T = S is skipped.
#include "leafstep.h"
#include "dbl.h"
int main(int c, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int full = atoi(v[4]), steps = atoi(v[5]); int onlyk = c > 6 ? atoi(v[6]) : 0;
    int K = full ? min(n / 2, DEG) : (n - 3) / 3; Orders ord(n); int w1[MAXM]; for (int &x : w1) x = 1;
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1); double glob = -1e9; long evals = 0, runs = 0; string line; double low = 1e9;
    while (el() < secs) {
        runs++; Tree T = random_tree(n, r); LeafStep *e = new LeafStep(T, K); int bk = 0;
        const bool apart = getenv("APART"); // only pairs without a common edge
        auto value = [&](LeafStep &e, const Tree &T, const Tree &S) { evals++; if (apart && shares_edge(T, S)) return -9.0; e.eval(S); if (e.lead[1] == 0) return -9.0; double b = -1e9;
            if (!full) { for (int k = 2; k <= K; k++) { if (onlyk && k != onlyk) continue; if (e.lead[k] <= 0) { printf("LEAD <= 0 k=%d T=%s S=%s\n", k, show(T, w1).c_str(), show(S, w1).c_str()); continue; } double q = e.dist[k] / e.lead[k]; low = min(low, q); if (q > b) { b = q; bk = k; } } }
            else { double D[DEG + 1], G[DEG + 1], F[JMAX + 1], H[JMAX + 1]; for (int k = 0; k <= DEG; k++) { D[k] = 2 * e.lead[k]; G[k] = 2 * e.dist[k]; } ord.apply(D, F); ord.apply(G, H); for (int j = 1; j <= JMAX; j++) { if (onlyk && j != onlyk) continue; double q = H[j] / F[j]; low = min(low, q); if (q > b) { b = q; bk = j; } } }
            return b; };
        Tree S = U(r) < 0.3 ? random_tree(n, r) : T; for (int i = 1 + r() % 4; i; i--) spr(S, r, U(r) < 0.6); double cur = value(*e, T, S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.3 * pow(0.01, (double)it / steps); Tree S2 = S, T2 = T; bool tm = U(r) < 0.1;
            auto mv = [&](Tree &X) { double q = U(r); if (q < 0.45) spr(X, r, true); else if (q < 0.75) spr(X, r); else swap_leaves(X, r() % n, r() % n); };
            LeafStep *e2 = e; if (tm) { if (U(r) < 0.5) { int x = r() % n, y = r() % n; uint64_t sd = r(); Rng a(sd), b(sd); mv(T2); } else mv(T2); e2 = new LeafStep(T2, K); } else { mv(S2); if (U(r) < 0.2) mv(S2); }
            double x = value(*e2, T2, S2);
            if (x >= cur || U(r) < exp((x - cur) / temp)) { cur = x; S = S2; T = T2; if (tm) { delete e; e = e2; } if (x > glob + 1e-9) { glob = x; value(*e, T, S); char b[200]; sprintf(b, "%.6f n=%d full=%d at %d t=%.0f lead=%g dist=%g ", x, n, full, bk, el(), full ? 0 : e->lead[bk], full ? 0 : e->dist[bk]); line = string(b) + "T=" + show(T, w1) + " S=" + show(S, w1); } }
            else if (tm) delete e2;
        }
        delete e;
    }
    printf("%s\n   runs=%ld evals=%ld smallest ratio %.4f\n", line.c_str(), runs, evals, low);
}
