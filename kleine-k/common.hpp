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
struct Flow {
    int N; vector<int> head, nxt, to, lev, it; vector<ll> cap, cap0;
    Flow(int n) : N(n), head(n, -1) {}
    void arc(int a, int b, ll c, ll r) {
        to.push_back(b); cap.push_back(c); nxt.push_back(head[a]); head[a] = to.size() - 1;
        to.push_back(a); cap.push_back(r); nxt.push_back(head[b]); head[b] = to.size() - 1;
    }
    bool bfs(int s, int t) {
        lev.assign(N, -1); lev[s] = 0; vector<int> q{s};
        for (size_t i = 0; i < q.size(); i++) for (int e = head[q[i]]; e >= 0; e = nxt[e]) if (cap[e] > 0 && lev[to[e]] < 0) { lev[to[e]] = lev[q[i]] + 1; q.push_back(to[e]); }
        return lev[t] >= 0;
    }
    ll dfs(int u, int t, ll f) {
        if (u == t) return f; ll r = 0;
        for (int& e = it[u]; e >= 0; e = nxt[e]) if (cap[e] > 0 && lev[to[e]] == lev[u] + 1) {
            ll d = dfs(to[e], t, min(f - r, cap[e])); cap[e] -= d; cap[e ^ 1] += d; r += d; if (r == f) return r;
        }
        lev[u] = -1; return r;
    }
    ll run(int s, int t) {                      // value of a flow, re-checked: capacities, conservation, net amount into t
        cap0 = cap; while (bfs(s, t)) { it = head; dfs(s, t, INT64_MAX / 4); }
        vector<ll> bal(N, 0);
        for (size_t e = 0; e < to.size(); e += 2) {
            if (cap[e] < 0 || cap[e + 1] < 0) die("capacity"); if (cap[e] + cap[e + 1] != cap0[e] + cap0[e + 1]) die("pair");
            ll f = cap0[e] - cap[e]; bal[to[e]] += f; bal[to[e + 1]] -= f;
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
