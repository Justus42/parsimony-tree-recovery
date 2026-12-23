// high n c seconds seed steps jlo jhi mode : all orders jlo..jhi, S has all c cherries of T, exact counts by Engine.
// mode 0 best cherry, 1 cherry 0 only, 2 mean over cherries; objective min_j gain_j/F_(j-1). Always reports a violation of any
// order.
#include "engine.h"
int main(int c_, char **v) {
    int n = atoi(v[1]), c = atoi(v[2]);
    double secs = atof(v[3]);
    Rng r(atoi(v[4]));
    int steps = atoi(v[5]), jl = atoi(v[6]), jh = atoi(v[7]), mode = atoi(v[8]);
    int m = n - c, w[MAXM];
    for (int i = 0; i < MAXM; i++)
        w[i] = i < c ? 2 : 1;
    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    uniform_real_distribution<double> U(0, 1);
    double glob = 1e9;
    long evals = 0, runs = 0, viol = 0, violE = 0;
    string line;
    while (el() < secs) {
        Tree T;
        T.m = m;
        memset(T.nb, -1, sizeof T.nb);
        int have = 3;
        if (c == 2) {
            T.nb[0][0] = T.nb[1][0] = T.nb[2][0] = m;
            T.nb[m][0] = 0;
            T.nb[m][1] = 1;
            T.nb[m][2] = 2;
        } else
            T = star3(m);
        int e[4 * MAXM][2];
        while (have < m) {
            int k = 0;
            for (int x = 0; x < 2 * m - 2; x++) {
                if (!(x < have || (x >= m && x < m + have - 2)))
                    continue;
                if (have >= c && x < m && x >= c)
                    continue;
                for (int q = 0; q < (x < m ? 1 : 3); q++)
                    if (T.nb[x][q] > x) {
                        e[k][0] = x;
                        e[k++][1] = T.nb[x][q];
                    }
            }
            int q = r() % k;
            insert_leaf(T, have, m + have - 2, e[q][0], e[q][1]);
            have++;
        }
        auto ch = cherries(T, w);
        if ((int)ch.size() != c)
            continue;
        runs++;
        Engine en(T, w, ch);
        int bj = 0;
        auto value = [&](const Tree &S) -> double {
            evals++;
            if (!en.eval(S))
                return 9;
            double best = -9;
            bool any = false, okAll = false;
            double sum[JMAX + 1] = {0};
            for (int q = 0; q < c; q++) {
                if (!en.suit[q])
                    continue;
                any = true;
                bool ok = true;
                for (int j = 0; j <= JMAX; j++) {
                    if (en.Gn[q][j] < -1e-7 * en.F[j])
                        ok = false;
                    sum[j] += en.Gn[q][j];
                }
                okAll |= ok;
                if (!ok)
                    violE++;
                if (mode == 1 && q)
                    continue;
                double mn = 9;
                int mj = 0;
                for (int j = jl; j <= jh; j++) {
                    double x = en.Gn[q][j] / en.F[j - 1];
                    if (x < mn) {
                        mn = x;
                        mj = j;
                    }
                }
                if (mn > best) {
                    best = mn;
                    bj = mj;
                }
            }
            if (!any)
                return 9;
            if (!okAll) {
                if (viol++ < 3)
                    printf("VIOLATION T=%s S=%s\n", show(T, w).c_str(), show(S, w).c_str());
            }
            if (mode == 2) {
                best = 9;
                for (int j = jl; j <= jh; j++) {
                    double x = sum[j] / c / en.F[j - 1];
                    if (x < best) {
                        best = x;
                        bj = j;
                    }
                }
            }
            return best < -8 ? 9 : best;
        };
        Tree S = U(r) < 0.5 ? random_tree(m, r) : T;
        if (U(r) < 0.9) {
            int k = 1 + r() % 8;
            for (int i = 0; i < k; i++)
                spr(S, r);
        }
        double cur = value(S);
        for (int it = 0; it < steps && el() < secs; it++) {
            double temp = 0.06 * pow(0.01, (double)it / steps);
            Tree S2 = S;
            double q = U(r);
            if (q < 0.35)
                spr(S2, r, true);
            else if (q < 0.65)
                spr(S2, r);
            else
                swap_leaves(S2, r() % m, r() % m);
            if (U(r) < 0.2)
                spr(S2, r);
            double x = value(S2);
            if (x <= cur || U(r) < exp((cur - x) / temp)) {
                cur = x;
                S = S2;
                if (x < glob - 1e-9) {
                    glob = x;
                    value(S);
                    char b[300];
                    sprintf(b, "%.6f n=%d c=%d mode=%d orders %d-%d at %d t=%.0f G/F=%.4f ", x, n, c, mode, jl, jh, bj, el(),
                            x * en.F[bj - 1] / en.F[bj]);
                    line = string(b) + "T=" + show(T, w) + " S=" + show(S, w);
                }
            }
        }
    }
    printf("%s\n  runs=%ld evals=%ld pairs without a good cherry=%ld, single bad cherries=%ld\n", line.c_str(), runs, evals, viol,
           violE);
}
