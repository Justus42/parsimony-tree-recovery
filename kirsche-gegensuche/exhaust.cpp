// exhaust n collapse cmin cmax part nparts
// collapse=0: every T with n leaves (cmin..cmax cherries) against every S (up to swapping the two leaves of a cherry of T).
// collapse=1: every T, against every S that has all cherries of T.
#include "engine.h"
#include <set>
#include <functional>
static string canon(const Tree &t, int v, int p) {
    if (v < t.m)
        return "o";
    vector<string> s;
    for (int k = 0; k < 3; k++)
        if (t.nb[v][k] != p)
            s.push_back(canon(t, t.nb[v][k], v));
    sort(s.begin(), s.end());
    string r = "(";
    for (auto &x : s)
        r += x;
    return r + ")";
}
static string ucanon(const Tree &t) {
    string b;
    for (int l = 0; l < t.m; l++) {
        string s = canon(t, t.nb[l][0], l);
        if (b.empty() || s < b)
            b = s;
    }
    return b;
}
static Tree grow(const Tree &t, int a, int b) {
    int m = t.m;
    Tree u;
    u.m = m + 1;
    memset(u.nb, -1, sizeof u.nb);
    auto f = [&](int x) { return x < m ? x : x + 1; };
    for (int v = 0; v < 2 * m - 2; v++)
        for (int k = 0; k < (v < m ? 1 : 3); k++)
            u.nb[f(v)][k] = f(t.nb[v][k]);
    insert_leaf(u, m, 2 * m - 1 + 0, f(a), f(b));
    return u;
}
static Tree relabel(const Tree &t, const vector<int> &p) {
    Tree u = t;
    for (int i = 0; i < t.m; i++)
        u.nb[p[i]][0] = t.nb[i][0];
    for (int v = t.m; v < t.size(); v++)
        for (int k = 0; k < 3; k++) {
            int x = t.nb[v][k];
            u.nb[v][k] = x < t.m ? p[x] : x;
        }
    return u;
}
// number of maximal common rooted blocks of T and S
static uint64_t rh(const Tree &t, int v, int p, vector<pair<uint64_t, int>> *out, int *sz) {
    if (v < t.m) {
        *sz = 1;
        uint64_t h = 0x9E3779B97F4A7C15ull * (v + 1);
        h ^= h >> 29;
        h *= 0xBF58476D1CE4E5B9ull;
        h ^= h >> 32;
        return h;
    }
    uint64_t a = 0;
    int s = 0;
    for (int k = 0; k < 3; k++)
        if (t.nb[v][k] != p) {
            int q;
            uint64_t h = rh(t, t.nb[v][k], v, nullptr, &q);
            a += h * (h | 1) + h;
            s += q;
        }
    *sz = s;
    a ^= a >> 31;
    a *= 0x94D049BB133111EBull;
    a ^= a >> 30;
    return a;
}
static int blocks(const Tree &T, const Tree &S) {
    set<uint64_t> hs;
    for (int v = 0; v < S.size(); v++)
        for (int k = 0; k < (v < S.m ? 1 : 3); k++) {
            int q;
            hs.insert(rh(S, v, S.nb[v][k], nullptr, &q));
            if (v < S.m) {
                hs.insert(rh(S, S.nb[v][0], v, nullptr, &q));
            }
        }
    int cnt =
        0; // directed edges v->p of T; block at v is maximal if no larger common block contains it: count leaves by maximal block
    vector<int> best(T.m, 0);
    vector<int> big;
    for (int l = 0; l < T.m; l++)
        best[l] = 1;
    double c = 0;
    auto leavesOf = [&](int v, int p, vector<int> &o) {
        vector<pair<int, int>> st = {{v, p}};
        while (st.size()) {
            auto x = st.back();
            st.pop_back();
            if (x.first < T.m) {
                o.push_back(x.first);
                continue;
            }
            for (int k = 0; k < 3; k++)
                if (T.nb[x.first][k] != x.second)
                    st.push_back({T.nb[x.first][k], x.first});
        }
    };
    for (int v = T.m; v < T.size(); v++)
        for (int k = 0; k < 3; k++) {
            int p = T.nb[v][k], q;
            if (!hs.count(rh(T, v, p, nullptr, &q)))
                continue;
            vector<int> o;
            leavesOf(v, p, o);
            for (int l : o)
                best[l] = max(best[l], q);
        }
    for (int l = 0; l < T.m; l++)
        c += 1.0 / best[l];
    return (int)(c + 0.5);
}
struct Stat {
    double r = 99;
    int j = 0;
    string ex;
};
int main(int c, char **v) {
    int n = atoi(v[1]), col = atoi(v[2]), c0 = atoi(v[3]), c1 = atoi(v[4]), part = atoi(v[5]), np = atoi(v[6]);
    auto t0 = chrono::steady_clock::now();
    vector<Tree> sh = {star3(3)};
    for (int m = 3; m < n; m++) {
        map<string, Tree> s;
        for (auto &t : sh) {
            int e[4 * MAXM][2];
            int k = edges(t, e);
            for (int i = 0; i < k; i++) {
                Tree u = grow(t, e[i][0], e[i][1]);
                s.emplace(ucanon(u), u);
            }
        }
        sh.clear();
        for (auto &x : s)
            sh.push_back(x.second);
    }
    int one[MAXM];
    for (int &x : one)
        x = 1;
    long tot = 0, viol = 0, violAll = 0, violAvg = 0, violNC = 0, same = 0;
    double minabs[6] = {1e18, 1e18, 1e18, 1e18, 1e18, 1e18};
    Stat best, every, nonc, ab[6];
    for (auto &x : ab)
        x.r = 1e18;
    long shapes = 0;
    for (auto &T0 : sh) {
        auto ch = cherries(T0, one);
        int nc = ch.size();
        if (nc < c0 || nc > c1)
            continue;
        shapes++;
        Tree T;
        int w[MAXM];
        for (int &x : w)
            x = 1;
        int m = n;
        vector<char> inc(n, 0);
        for (auto &x : ch)
            inc[x.i] = inc[x.j] = 1;
        if (!col) {
            vector<int> p(n);
            int q = 0;
            for (int i = 0; i < n; i++)
                if (!inc[i])
                    p[i] = q++;
            for (auto &x : ch) {
                p[x.i] = q++;
                p[x.j] = q++;
            }
            T = relabel(T0, p);
        } else {
            m = n - nc;
            T.m = m;
            memset(T.nb, -1, sizeof T.nb);
            vector<int> id(2 * n, -1);
            int q = 0;
            for (auto &x : ch) {
                int y = T0.nb[x.i][0];
                id[y] = q;
                w[q++] = 2;
            }
            for (int i = 0; i < n; i++)
                if (!inc[i])
                    id[i] = q++;
            for (int y = n; y < 2 * n - 2; y++)
                if (id[y] < 0)
                    id[y] = q++;
            for (int y = 0; y < 2 * n - 2; y++) {
                if (y < n && inc[y])
                    continue;
                int k = 0;
                for (int i = 0; i < (y < n ? 1 : 3); i++) {
                    int z = T0.nb[y][i];
                    if (z < n && inc[z])
                        continue;
                    T.nb[id[y]][k++] = id[z];
                }
            }
        }
        ch = cherries(T, w);
        if (col && (int)ch.size() != nc)
            abort();
        Engine e(T, w, ch);
        vector<int> firstOf(m, -1);
        if (!col)
            for (auto &x : ch)
                firstOf[max(x.i, x.j)] = min(x.i, x.j);
        Tree S = star3(m);
        long job = 0;
        int split = min(m - 1, 7);
        function<void(int, int, int, int)> rec = [&](int l, int pi, int px, int py) { // pi: index of the edge used by leaf l-1
            if (l == m) {
                tot++;
                if (!e.eval(S)) {
                    same++;
                    return;
                }
                double bv = -99;
                int bj = 0;
                double ev = 99;
                int ej = 0;
                double sum[JMAX + 1] = {0};
                double mx[6];
                for (double &x : mx)
                    x = -1e18;
                bool any = false;
                double nv = 99;
                int nj = 0;
                for (int q = 0; q < nc; q++) {
                    if (!e.suit[q])
                        continue;
                    any = true;
                    double mn = 99;
                    int mj = 0;
                    if (e.Gn[q][0] < -1e-9) {
                        mn = -50;
                    }
                    for (int j = 1; j <= JMAX; j++) {
                        double r = e.Gn[q][j] / e.F[j - 1];
                        if (r < mn) {
                            mn = r;
                            mj = j;
                        }
                        sum[j] += e.Gn[q][j];
                    }
                    if (mn > bv) {
                        bv = mn;
                        bj = mj;
                        for (int j = 1; j < 6; j++)
                            mx[j] = e.Gn[q][j];
                    }
                    if (mn < ev) {
                        ev = mn;
                        ej = mj;
                    }
                    if (ch[q].j >= 0 && S.nb[ch[q].i][0] != S.nb[ch[q].j][0] && mn < nv) {
                        nv = mn;
                        nj = mj;
                    }
                }
                if (!any) {
                    printf("NO SUITABLE CHERRY\n");
                    return;
                }
                if (bv < -1e-7) {
                    viol++;
                    if (viol < 5) {
                        printf("VIOLATION %.6f order %d T=%s S=%s\n", bv, bj, show(T, w).c_str(), show(S, w).c_str());
                        fflush(stdout);
                    }
                }
                if (ev < -1e-7)
                    violAll++;
                if (nv < -1e-7)
                    violNC++;
                for (int j = 1; j <= JMAX; j++)
                    if (sum[j] < -1e-7 * e.F[j]) {
                        violAvg++;
                        break;
                    }

                int bl = -1;
                auto up = [&](Stat &s, double r, int j) {
                    if (r < s.r - 1e-12) {
                        if (bl < 0)
                            bl = blocks(T, S);
                        if (bl < 9)
                            return;
                        s.r = r;
                        s.j = j;
                        s.ex = show(T, w) + " " + show(S, w);
                    }
                };
                up(best, bv, bj);
                for (int j = 1; j < 6; j++)
                    up(ab[j], mx[j], j);
                up(every, ev, ej);
                up(nonc, nv, nj);
                return;
            }
            if (l == split && (job++ % np) != part)
                return;
            int E[4 * MAXM][2], k = 0;
            for (int x = 0; x < m + l - 2; x++) {
                if (x >= l && x < m)
                    continue;
                for (int q = 0; q < (x < m ? 1 : 3); q++)
                    if (S.nb[x][q] > x) {
                        E[k][0] = x;
                        E[k++][1] = S.nb[x][q];
                    }
            }
            int nv = m + l - 2;
            bool sec = l > 3 && firstOf[l] == l - 1;
            int a = l - 1, va = nv - 1;
            for (int i = 0; i < k; i++) {
                int x = E[i][0], y = E[i][1];
                if (sec && !getenv("NOSYM")) { // S has a on old edge (px,py) with index pi
                    bool nearA = (x == a && y == va);
                    if (!nearA) {
                        if (y == va || x == va) {
                            int o = y == va ? x : y;
                            if (o != px)
                                continue;
                        } else { // old edge: compare index in the old list
                            int lo = min(px, py);
                            int hi = max(px, py);
                            if (!(x > lo || (x == lo && y > hi)))
                                continue;
                        }
                    }
                }
                Tree keep = S;
                insert_leaf(S, l, nv, x, y);
                rec(l + 1, i, x, y);
                S = keep;
            }
        };
        rec(3, 0, 0, 0);
    }
    printf("n=%d collapse=%d cherries %d..%d part %d/%d: shapes %ld, S trees %ld (equal %ld), time %.0f s\n", n, col, c0, c1,
           part, np, shapes, tot, same, chrono::duration<double>(chrono::steady_clock::now() - t0).count());
    printf("  violations: best cherry %ld, every cherry %ld, cherry not in S %ld, average over cherries %ld\n", viol, violAll,
           violNC, violAvg);
    printf("  minima over pairs with at least 9 common blocks:\n  min ratio best   %.6f order %d %s\n  min ratio every  %.6f "
           "order %d %s\n  min ratio not-S  %.6f order %d %s\n",
           best.r, best.j, best.ex.c_str(), every.r, every.j, every.ex.c_str(), nonc.r, nonc.j, nonc.ex.c_str());
    for (int j = 1; j < 6; j++)
        printf("  min gain best cherry order %d: %g %s\n", j, ab[j].r, ab[j].ex.c_str());
}
