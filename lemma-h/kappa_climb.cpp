// Hill climbing over all T and all pairs R1, R2 (one tree S, cut at an edge) with n leaves, for the parts of kappa. Exact sums, a hint only.
// usage: ./kappa_climb n seconds seed MODE      MODE 0: o, 1: -o, 2: e, 3: -e, as in kappa_beam.cpp. Tree code as in tbr_step.cpp.
#include <bits/stdc++.h>
using namespace std;
typedef vector<vector<int>> G; // adjacency, leaves 0..n-1, inner nodes n..2n-3
int n, N;
mt19937_64 rng;
vector<vector<int8_t>> col;
void link(G &g, int a, int b) {
    g[a].push_back(b);
    g[b].push_back(a);
}
void cut(G &g, int a, int b) {
    g[a].erase(find(g[a].begin(), g[a].end(), b));
    g[b].erase(find(g[b].begin(), g[b].end(), a));
}
vector<pair<int, int>> comp(const G &g, int r) {
    vector<pair<int, int>> e;
    vector<pair<int, int>> st = {{r, -1}};
    while (!st.empty()) {
        auto [x, p] = st.back();
        st.pop_back();
        for (int y : g[x])
            if (y != p)
                e.push_back({x, y}), st.push_back({y, x});
    }
    return e;
}
G randomTree() {
    G g(2 * n - 2);
    link(g, 0, n);
    link(g, 1, n);
    link(g, 2, n);
    for (int i = 3; i < n; i++) {
        auto e = comp(g, 0);
        auto [a, b] = e[rng() % e.size()];
        int q = n + i - 2;
        cut(g, a, b);
        link(g, a, q);
        link(g, b, q);
        link(g, i, q);
    }
    return g;
}
G tbr(G g) {
    auto e = comp(g, 0);
    auto [a, b] = e[rng() % e.size()];
    cut(g, a, b);
    vector<int> freeNodes;
    int r[2] = {a, b};
    for (int &x : r)
        if (x >= n) {
            int u = g[x][0], v = g[x][1];
            cut(g, x, u);
            cut(g, x, v);
            link(g, u, v);
            freeNodes.push_back(x);
            x = u;
        }
    int at[2], k = 0;
    for (int i = 0; i < 2; i++) {
        auto f = comp(g, r[i]);
        if (f.empty()) {
            at[i] = r[i];
            continue;
        }
        auto [u, v] = f[rng() % f.size()];
        int q = freeNodes[k++];
        cut(g, u, v);
        link(g, u, q);
        link(g, v, q);
        at[i] = q;
    }
    link(g, at[0], at[1]);
    return g;
}
void cost(const G &g, vector<int8_t> &out) {
    out.assign(N, 0);
    function<vector<int8_t>(int, int)> f = [&](int x, int p) {
        if (x < n)
            return col[x];
        vector<int8_t> a;
        for (int y : g[x])
            if (y != p) {
                auto b = f(y, x);
                if (a.empty())
                    a = b;
                else
                    for (int i = 0; i < N; i++) {
                        int8_t s = a[i] + b[i];
                        out[i] += (int8_t)(a[i] * b[i]) < 0;
                        a[i] = (s > 0) - (s < 0);
                    }
            }
        return a;
    };
    auto a = f(g[0][0], 0);
    for (int i = 0; i < N; i++)
        out[i] += a[i] < 0;
}
string nw(const G &g, int x, int p) {
    if (x < n)
        return to_string(x);
    string r = "(";
    for (int y : g[x])
        if (y != p)
            r += (r.size() > 1 ? "," : "") + nw(g, y, x);
    return r + ")";
}
string show(const G &g) { return "(0," + nw(g, g[0][0], 0) + ")"; }

pair<int, int> ed;
void msgs(const G &g, int a, int b, vector<int8_t> &o) { // message of side a towards b
    function<vector<int8_t>(int, int)> f = [&](int x, int p) {
        if (x < n)
            return col[x];
        vector<int8_t> r;
        for (int y : g[x])
            if (y != p) {
                auto c = f(y, x);
                if (r.empty())
                    r = c;
                else
                    for (int i = 0; i < N; i++) {
                        int8_t s = r[i] + c[i];
                        r[i] = (s > 0) - (s < 0);
                    }
            }
        return r;
    };
    o = f(a, b);
}
int main(int c, char **v) {
    n = atoi(v[1]);
    double sec = atof(v[2]);
    rng.seed(atoi(v[3]));
    int mode = atoi(v[4]);
    N = 1 << (n - 1);
    for (int i = 0; i < n; i++) {
        vector<int8_t> a(N);
        for (int x = 0; x < N; x++)
            a[x] = i && (x >> (i - 1) & 1) ? -1 : 1;
        col.push_back(a);
    }
    double best = -9;
    string bs;
    clock_t t0 = clock();
    auto el = [&] { return double(clock() - t0) / CLOCKS_PER_SEC; };
    double mu = n / 3. - 2 / 9. * (1 - pow(-.5, n));
    while (el() < sec) {
        G T = randomTree(), S = randomTree();
        vector<int8_t> t, a, b;
        cost(T, t);
        auto e = comp(S, 0);
        auto E = e[rng() % e.size()];
        vector<int8_t> g(N);
        auto mk = [&](const G &S, pair<int, int> E, vector<int8_t> &g) {
            vector<int8_t> a, b;
            msgs(S, E.first, E.second, a);
            msgs(S, E.second, E.first, b);
            g.resize(N);
            for (int i = 0; i < N; i++) {
                int8_t z = a[i] * b[i];
                g[i] = mode < 2 ? z : z * z;
            }
        };
        mk(S, E, g);
        auto val = [&](const vector<int8_t> &t, const vector<int8_t> &g) {
            double x = 0, y = 0, z = 0;
            for (int i = 0; i < N; i++) {
                double q = (t[i] - mu);
                q *= q;
                x += q * g[i];
                y += q;
                z += g[i];
            }
            x = x / N - y / N * z / N;
            return mode % 2 ? -x : x;
        };
        double cur = val(t, g);
        int st = 0;
        while (st < 250 && el() < sec) {
            G T1 = T, S1 = S;
            auto E1 = E;
            auto t1 = t, g1 = g;
            if (rng() % 2) {
                T1 = tbr(T);
                cost(T1, t1);
            } else {
                if (rng() % 4) {
                    S1 = tbr(S);
                    auto e = comp(S1, 0);
                    if (rng() % 2 || find(e.begin(), e.end(), E1) == e.end())
                        E1 = e[rng() % e.size()];
                } else {
                    auto e = comp(S1, 0);
                    E1 = e[rng() % e.size()];
                }
                mk(S1, E1, g1);
            }
            double w = val(t1, g1);
            if (w >= cur - 1e-12) {
                if (w > cur + 1e-12)
                    st = 0;
                else
                    st++;
                cur = w;
                T = T1;
                S = S1;
                E = E1;
                t = t1;
                g = g1;
            } else
                st++;
        }
        if (cur > best + 1e-9) {
            best = cur;
            bs = "T=" + show(T) + " R1=" + nw(S, E.first, E.second) + " R2=" + nw(S, E.second, E.first);
        }
    }
    printf("mode %d n=%d %.5f %s\n", mode, n, best, bs.c_str());
}
