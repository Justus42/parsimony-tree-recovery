// rest n seconds seed steps jlo jhi mode [T S] : smallest value over orders jlo..jhi of Br_j / F_j
// argument c after the mode: leaves 0..c-1 stand for cherries common to T and S (n counts all leaves)
// mode 0 mean over the suitable ends of T, mode 1 best end (largest of the minima), mode 2 single end (smallest)
#include "rest.h"
#include "dbl.h"
int main(int c, char **v) {
    int n = atoi(v[1]); double secs = atof(v[2]); Rng r(atoi(v[3])); int steps = atoi(v[4]), jl = atoi(v[5]), jh = atoi(v[6]), mode = atoi(v[7]); Rest R(n); int dc = c > 8 && c < 10 ? atoi(v[8]) : 0, m = n - dc; int bj = 0; long evals = 0, runs = 0, none = 0;
    const bool apart = getenv("APART"); // only pairs without a common edge
    int w1[MAXM]; for (int &x : w1) x = 1;
    auto value = [&](const Tree &T0, const Tree &S0) { evals++; if (apart && shares_edge(T0, S0)) return 9.0; Tree T = doubled(T0, dc), S = doubled(S0, dc); if (!R.eval(T, S)) return 9.0; if (!R.ne) { none++; return 9.0; } double b = 9;
        if (mode == 0) for (int j = jl; j <= jh; j++) { double s = 0; for (int q = 0; q < R.ne; q++) s += R.Br[q][j]; s /= R.ne * R.F[j]; if (s < b) { b = s; bj = j; } }
        else { double best = mode == 1 ? -9 : 9; int k = 0; for (int q = 0; q < R.ne; q++) { double m = 9; int mj = 0; for (int j = jl; j <= jh; j++) { double s = R.Br[q][j] / R.F[j]; if (s < m) { m = s; mj = j; } } if (mode == 1 ? m > best : m < best) { best = m; k = mj; } } b = best; bj = k; }
        return b; };
    if (c > 9) { Tree T = parse(v[8], n), S = parse(v[9], n); double x = value(T, S); printf("%.6f at %d\n", x, bj); for (int q = 0; q < R.ne; q++) { printf("end %d %d %d:", R.e[q].i, R.e[q].j, R.e[q].l); for (int j = 0; j < 8; j++) printf(" %g", R.Br[q][j]); puts(""); } printf("F:"); for (int j = 0; j < 8; j++) printf(" %g", R.F[j]); puts(""); return 0; }
    auto t0 = chrono::steady_clock::now(); auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1); double glob = 9; string line;
    while (el() < secs) {
        runs++; Tree T = random_tree(m, r), S = U(r) < 0.4 ? random_tree(m, r) : T; for (int i = 1 + r() % 4; i; i--) spr(S, r, U(r) < 0.6); double cur = value(T, S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.1 * pow(0.01, (double)it / steps); Tree S2 = S, T2 = T; Tree &X = U(r) < 0.3 ? T2 : S2;
            for (int q = U(r) < 0.2 ? 2 : 1; q; q--) { double p = U(r); if (p < 0.4) spr(X, r, true); else if (p < 0.7) spr(X, r); else swap_leaves(X, r() % m, r() % m); }
            double x = value(T2, S2);
            if (x <= cur || U(r) < exp((cur - x) / temp)) { cur = x; S = S2; T = T2; if (x < glob - 1e-9) { glob = x; value(T, S); char b[200]; sprintf(b, "%.5f n=%d mode=%d orders %d-%d at %d ends=%d t=%.0f ", x, n, mode, jl, jh, bj, R.ne, el()); line = string(b) + "T=" + show(doubled(T, dc), w1) + " S=" + show(doubled(S, dc), w1); } }
        }
    }
    printf("%s runs=%ld evals=%ld no end=%ld\n", line.c_str(), runs, evals, none);
}
