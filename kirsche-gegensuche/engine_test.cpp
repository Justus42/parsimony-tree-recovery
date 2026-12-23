#include "engine.h"
int main() {
    Rng r(5);
    int bad = 0, cnt = 0;
    double t1 = 0, t2 = 0;
    for (int it = 0; it < 400; it++) {
        int m = 8 + r() % 4, d = r() % 3;
        int w[MAXM];
        for (int i = 0; i < MAXM; i++)
            w[i] = i < d ? 2 : 1;
        Tree T = random_tree(m, r), S = random_tree(m, r);
        auto c = cherries(T, w);
        if (c.empty() || c.size() > 4)
            continue;
        Engine e(T, w, c);
        Evaluator ev(m, w, c);
        ev.setT(T);
        ev.value(S);
        if (!e.eval(S))
            continue;
        double E[DEG + 1];
        ev.poly(ev.fs, E);
        for (int k = 0; k <= DEG; k++)
            if (E[k] != e.E[k])
                bad++;
        for (size_t q = 0; q < c.size(); q++) {
            ev.poly(ev.remUse[q], E);
            for (int k = 0; k <= DEG; k++)
                if (E[k] != e.R[q][k])
                    bad++;
        }
        cnt++;
    }
    printf("compared %d pairs, differences %d\n", cnt, bad);
    string a = "(0,(3,((5,13),(((6,(9,(((((11,10),7),12),8),4))),1),(14,2)))))",
           b = "(0,(3,(((2,14),(12,(8,((9,(6,1)),4)))),(7,((11,10),(5,13))))))";
    Tree T = parse(a, 15), S = parse(b, 15);
    int w[26];
    for (int &x : w)
        x = 1;
    auto c = cherries(T, w);
    Engine e(T, w, c);
    e.eval(S);
    for (size_t q = 0; q < c.size(); q++)
        printf("{%d,%d} %g %g %g\n", c[q].i, c[q].j, e.Gn[q][0], e.Gn[q][1], e.Gn[q][2]);
    for (int n : {11, 12}) {
        Tree T = random_tree(n, r), S = random_tree(n, r);
        auto c = cherries(T, w);
        Engine e(T, w, c);
        auto t0 = chrono::steady_clock::now();
        double s = 0;
        for (int i = 0; i < 200000; i++) {
            e.eval(S);
            s += e.F[3];
        }
        printf("n=%d c=%zu W=%d us/eval %.3f\n", n, c.size(), e.W,
               chrono::duration<double>(chrono::steady_clock::now() - t0).count() * 5);
    }
}
