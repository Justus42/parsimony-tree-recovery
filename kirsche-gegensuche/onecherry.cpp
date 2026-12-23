// T = caterpillar with end cherries {0,1},{2,3}; S = T with leaves 2 and 3 taken out and put back anywhere.
// Then {2,3} is not suitable, and the conjecture needs J(0,1) >= 0 in all orders.  All (2n-7)(2n-5) positions are tried.
#include "engine.h"
int main(int c, char **v) {
    int one[MAXM];
    for (int &x : one)
        x = 1;
    for (int n = atoi(v[1]); n <= atoi(v[2]); n++) {
        // caterpillar without 2,3 : leaves 0,1,4..n-1 ; build with labels then insert 2,3
        Tree B;
        B.m = n;
        memset(B.nb, -1, sizeof B.nb);
        B.nb[0][0] = B.nb[1][0] = B.nb[4][0] = n;
        B.nb[n][0] = 0;
        B.nb[n][1] = 1;
        B.nb[n][2] = 4;
        int z = n + 1;
        for (int l = 5; l < n; l++) {
            int a = l - 1;
            int y = B.nb[a][0];
            insert_leaf(B, l, z++, a, y);
        }
        Tree T = B;
        insert_leaf(T, 2, z, n - 1, T.nb[n - 1][0]);
        insert_leaf(T, 3, z + 1, 2, T.nb[2][0]);
        Tree T1 = T;
        auto ch = cherries(T, one);
        vector<Cherry> use;
        for (auto &x : ch)
            if (min(x.i, x.j) == 0)
                use.push_back(x);
        if (use.size() != 1 || ch.size() != 2) {
            printf("bad T %s\n", show(T, one).c_str());
            return 1;
        }
        Engine en(T, one, use);
        double mr = 1e9, mg[7];
        string ex, eg[7];
        for (double &x : mg)
            x = 1e18;
        long cnt = 0, neg = 0;
        int mj = 0;
        auto E = [&](const Tree &t, int e[][2]) {
            int k = 0;
            for (int x = 0; x < t.size(); x++)
                for (int q = 0; q < (x < n ? 1 : 3); q++)
                    if (t.nb[x][q] > x) {
                        e[k][0] = x;
                        e[k++][1] = t.nb[x][q];
                    }
            return k;
        };
        int e1[99][2], e2[99][2];
        int k1 = E(B, e1);
        for (int i = 0; i < k1; i++) {
            Tree S1 = B;
            insert_leaf(S1, 2, z, e1[i][0], e1[i][1]);
            int k2 = E(S1, e2);
            for (int j = 0; j < k2; j++) {
                Tree S = S1;
                insert_leaf(S, 3, z + 1, e2[j][0], e2[j][1]);
                if (!en.eval(S) || !en.suit[0])
                    continue;
                cnt++;
                bool bad = false;
                for (int q = 0; q <= JMAX; q++) {
                    double g = en.Gn[0][q];
                    if (g < -1e-8 * en.F[q])
                        bad = true;
                    if (q) {
                        double r = g / en.F[q - 1];
                        if (r < mr - 1e-12) {
                            mr = r;
                            mj = q;
                            ex = show(S, one);
                        }
                    }
                    if (q < 7 && g < mg[q]) {
                        mg[q] = g;
                        eg[q] = show(S, one);
                    }
                }
                neg += bad;
            }
        }
        printf("n=%d: %ld trees S, J(0,1) negative %ld, min gain orders 0-6: %g %g %g %g %g %g %g, min ratio %.4f order %d\n   "
               "T=%s\n   S=%s\n   order 1 min S=%s\n",
               n, cnt, neg, mg[0], mg[1], mg[2], mg[3], mg[4], mg[5], mg[6], mr, mj, show(T, one).c_str(), ex.c_str(),
               eg[1].c_str());
        fflush(stdout);
    }
}
