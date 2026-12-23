// Trees, completeness of the list of shapes, change numbers, maximum flow.  Shared by check_cert.cpp and check_flows.cpp.
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef long long ll;
typedef uint32_t u32;
static void die(const string& s) { fprintf(stderr, "ERROR %s\n", s.c_str()); exit(2); }

// ---------- trees ----------
struct Tree {                                   // unrooted, adjacency lists; nodes 0..n-1 are the leaves
    int n; vector<vector<int>> adj;
};
static int parse(const string& s, size_t& p, vector<vector<int>>& adj, vector<int>& leaves, int n) {
    if (p >= s.size()) die("bracket");
    if (s[p] == '(') {
        p++; int a = parse(s, p, adj, leaves, n); if (s[p++] != ',') die("comma");
        int b = parse(s, p, adj, leaves, n); if (s[p++] != ')') die("bracket");
        adj.push_back({}); int v = adj.size() - 1;
        adj[v].push_back(a); adj[a].push_back(v); adj[v].push_back(b); adj[b].push_back(v);
        return v;
    }
    int v = 0; if (!isdigit(s[p])) die("digit");
    while (p < s.size() && isdigit(s[p])) v = 10 * v + (s[p++] - '0');
    if (v >= n) die("leaf label"); leaves.push_back(v); return v;
}
static Tree read_tree(const string& s) {
    Tree T; T.n = count(s.begin(), s.end(), ',') + 1; T.adj.resize(T.n); vector<int> lv; size_t p = 0;
    int r = parse(s, p, T.adj, lv, T.n); if (p != s.size()) die("trailing text");
    sort(lv.begin(), lv.end()); for (int i = 0; i < T.n; i++) if ((int)lv.size() != T.n || lv[i] != i) die("leaf set");
    // suppress the root (degree 2)
    int a = T.adj[r][0], b = T.adj[r][1];
    *find(T.adj[a].begin(), T.adj[a].end(), r) = b; *find(T.adj[b].begin(), T.adj[b].end(), r) = a; T.adj.pop_back();
    if ((int)T.adj.size() != 2 * T.n - 2) die("node count");
    for (int v = 0; v < 2 * T.n - 2; v++) if (T.adj[v].size() != (v < T.n ? 1u : 3u)) die("degree");
    return T;
}
struct Canon { string s; long double sym; };    // canonical text of the part behind the edge from->v, number of its automorphisms
static Canon canon(const Tree& T, int v, int from) {
    if (v < T.n) return {"x", 1};
    vector<Canon> c; for (int u : T.adj[v]) if (u != from) c.push_back(canon(T, u, v));
    if (c[0].s > c[1].s) swap(c[0], c[1]);
    return {"(" + c[0].s + c[1].s + ")", c[0].sym * c[1].sym * (c[0].s == c[1].s ? 2 : 1)};
}
// rooted at a leaf: canonical text = minimum over leaves; |Aut| = (leaves attaining it) * (automorphisms fixing that leaf)
static pair<string, ll> shape_of(const Tree& T) {
    string best; ll sym = 0, mult = 0;
    for (int i = 0; i < T.n; i++) {
        Canon c = canon(T, T.adj[i][0], i);
        if (best.empty() || c.s < best) { best = c.s; sym = (ll)c.sym; mult = 1; } else if (c.s == best) mult++;
    }
    return {best, sym * mult};
}

// ---------- change numbers: t(x) for all x with x_{n-1} = 0 ----------
static void order_nodes(const Tree& T, int v, int from, vector<array<int, 3>>& ops) {
    if (v < T.n) return;
    int c[2], j = 0; for (int u : T.adj[v]) if (u != from) { c[j++] = u; order_nodes(T, u, v, ops); }
    ops.push_back({v, c[0], c[1]});
}
static vector<uint8_t> changes(const Tree& T) {
    vector<array<int, 3>> ops; int r = T.n - 1; order_nodes(T, T.adj[r][0], r, ops);
    vector<uint8_t> t((size_t)1 << (T.n - 1)); vector<uint8_t> m(2 * T.n);
    for (u32 x = 0; x < t.size(); x++) {
        for (int i = 0; i < T.n; i++) m[i] = x >> i & 1 ? 2 : 1;
        int c = 0;
        for (auto& o : ops) { int z = m[o[1]] & m[o[2]]; if (!z) { c++; z = 3; } m[o[0]] = z; }
        if (!(m[T.adj[r][0]] & m[r])) c++;
        t[x] = c;
    }
    return t;
}

// ---------- maximum flow, re-checked arc by arc ----------
struct Flow {                                   // Dinic; how the flow is found does not matter, run() checks it at the end
    struct Arc { int a, b; ll c, r; };          // capacities c for a->b and r for b->a
    struct Half { ll c; int to, back; };        // residual capacity, head, index of the opposite half
    int N; vector<Arc> arcs;
    Flow(int n) : N(n) {}
    void arc(int a, int b, ll c, ll r) { if (c < 0 || r < 0) die("negative capacity"); arcs.push_back({a, b, c, r}); }
    ll run(int s, int t) {                      // value of a flow, re-checked: capacities, conservation, net amount into t
        vector<int> st(N + 1, 0), pos(arcs.size());
        for (auto& e : arcs) { st[e.a + 1]++; st[e.b + 1]++; }
        for (int i = 0; i < N; i++) st[i + 1] += st[i];
        vector<Half> g(2 * arcs.size()); vector<int> p(st.begin(), st.end() - 1);
        for (size_t e = 0; e < arcs.size(); e++) { int i = p[arcs[e].a]++, j = p[arcs[e].b]++; g[i] = {arcs[e].c, arcs[e].b, j}; g[j] = {arcs[e].r, arcs[e].a, i}; pos[e] = i; }
        vector<int> lev(N), it(N), q(N), path;
        while (true) {
            fill(lev.begin(), lev.end(), -1); lev[t] = 0; int h = 0, m = 0; q[m++] = t;        // distances to t
            while (h < m && lev[s] < 0) { int u = q[h++]; for (int i = st[u]; i < st[u + 1]; i++) { int v = g[i].to; if (lev[v] < 0 && g[g[i].back].c > 0) { lev[v] = lev[u] + 1; q[m++] = v; } } }
            if (lev[s] < 0) break;
            copy(st.begin(), st.end() - 1, it.begin()); path.clear(); int u = s;
            while (true) {
                if (u == t) {
                    ll f = INT64_MAX; for (int i : path) f = min(f, g[i].c);
                    int cut = -1; for (int k = 0; k < (int)path.size(); k++) { int i = path[k]; g[i].c -= f; g[g[i].back].c += f; if (cut < 0 && !g[i].c) cut = k; }
                    u = g[g[path[cut]].back].to; path.resize(cut); continue;
                }
                int& i = it[u]; while (i < st[u + 1] && !(g[i].c > 0 && lev[u] > 0 && lev[g[i].to] == lev[u] - 1)) i++;
                if (i < st[u + 1]) { path.push_back(i); u = g[i].to; }
                else { lev[u] = -1; if (u == s) break; int e = path.back(); path.pop_back(); u = g[g[e].back].to; it[u]++; }
            }
        }
        vector<ll> bal(N, 0);
        for (size_t e = 0; e < arcs.size(); e++) {
            const Arc& a = arcs[e]; const Half &x = g[pos[e]], &y = g[x.back];
            if (x.to != a.b || y.to != a.a || y.back != pos[e]) die("arc"); if (x.c < 0 || y.c < 0) die("capacity"); if (x.c + y.c != a.c + a.r) die("pair");
            ll f = a.c - x.c; bal[a.b] += f; bal[a.a] -= f;
        }
        for (int v = 0; v < N; v++) if (v != s && v != t && bal[v]) die("conservation");
        if (bal[t] < 0 || bal[s] != -bal[t]) die("value");
        return bal[t];
    }
};

// ---------- the list of shapes ----------
static vector<Tree> read_shapes(const char* fn) {
    vector<Tree> tr; ifstream f(fn); string l; while (getline(f, l)) if (!l.empty()) tr.push_back(read_tree(l));
    if (tr.empty()) die("no shapes");
    int n = tr[0].n, m = tr.size(); if (n > 24) die("n");
    __int128 nf = 1, df = 1, sum = 0; for (int i = 2; i <= n; i++) nf *= i;
    for (int i = 3; i <= 2 * n - 5; i += 2) df *= i;
    set<string> seen;
    for (int i = 0; i < m; i++) {
        if (tr[i].n != n) die("different n");
        auto c = shape_of(tr[i]);
        if (!seen.insert(c.first).second) die("isomorphic shapes");
        if (nf % c.second) die("aut");
        sum += nf / c.second;
    }
    if (sum != df) die("shape list incomplete");
    printf("n = %d: %d shapes, complete (sum n!/|Aut| = (2n-5)!!)\n", n, m); fflush(stdout);
    return tr;
}
