// shared code of xexh.cpp and xrand.cpp (see xexh.cpp for the definitions)
#pragma once
// Exhaustive test of decompositions of the J★ gain for cherries of T that S does not have and S° != T°.
// All shapes of T (one labelled representative each), all S, exact 64-bit integers, Fitch over all 2^n colourings.
//   G      = Delta(T,S) - (1+2z) Delta(T°,S°)                        (J★)
//   X_f    = Delta(T,S) - Delta(T,U_f),  U_f = S° + cherry (i,j) on edge f of S°     (reduction to a common cherry)
//   R_*    = G - Gain(T,S*),  S* = T° + i on e1 + j on e2, e1/e2 the edges of T° whose splits are closest
//            (Robinson-Foulds) to the edges q1/q2 of S° where i/j hang in S     (S°=T° part + rest)
//   W1, Pos as in ../verstecktes-blatt (G = W1 + Pos)
// Range: k >= 1, a in {a0, a0+1, a0+2}, a0 smallest a >= 0 with n + 2a >= 3k + 3, k <= n.
// Usage: ./xexh n          output: counts of (pair, cherry) with a violation of each statement
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int n, NX;
struct Tr { vector<pair<int,int>> e; int nv; };   // unrooted, leaves 0..n-1, internal >= n

// ---------- trees ----------
vector<Tr> all_trees() {
    vector<Tr> cur; Tr t; t.nv = n + 1; t.e = {{0, n}, {1, n}, {2, n}}; cur.push_back(t);
    for (int l = 3; l < n; l++) {
        vector<Tr> nx;
        for (auto &t : cur) for (size_t k = 0; k < t.e.size(); k++) {
            Tr s = t; int v = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, l}); nx.push_back(s);
        }
        cur.swap(nx);
    }
    return cur;
}
vector<vector<int>> adj(const Tr &t) { vector<vector<int>> g(t.nv); for (auto [a, b] : t.e) { g[a].push_back(b); g[b].push_back(a); } return g; }
// remove leaves in mask, suppress degree-2 vertices, keep labels
Tr removeL(const Tr &t, int mask) {
    auto g = adj(t);
    vector<char> dead(t.nv, 0);
    for (int l = 0; l < n; l++) if (mask >> l & 1) dead[l] = 1;
    bool ch = true;
    while (ch) { ch = false;
        for (int v = n; v < t.nv; v++) if (!dead[v]) { int d = 0; for (int w : g[v]) if (!dead[w]) d++; if (d <= 1) { dead[v] = 1; ch = true; } } }
    // contract degree 2
    vector<vector<int>> h(t.nv);
    for (auto [a, b] : t.e) if (!dead[a] && !dead[b]) { h[a].push_back(b); h[b].push_back(a); }
    for (int v = n; v < t.nv; v++) if (!dead[v] && h[v].size() == 2) {
        int a = h[v][0], b = h[v][1];
        replace(h[a].begin(), h[a].end(), v, b); replace(h[b].begin(), h[b].end(), v, a); h[v].clear(); dead[v] = 1;
    }
    Tr r; r.nv = t.nv;
    for (int v = 0; v < t.nv; v++) if (!dead[v]) for (int w : h[v]) if (v < w) r.e.push_back({v, w});
    return r;
}
// side mask of edge (a,b): leaves on the side of b
int sideMask(const vector<vector<int>> &g, int a, int b) {
    int m = 0; vector<pair<int,int>> st = {{b, a}};
    while (!st.empty()) { auto [v, p] = st.back(); st.pop_back(); if (v < n) m |= 1 << v; for (int w : g[v]) if (w != p) st.push_back({w, v}); }
    return m;
}
int canonSplit(int m, int full) { int c = full ^ m; return min(m, c); }
// attach leaf l on edge index k (new internal vertex)
Tr attach(const Tr &t, int k, int l) { Tr s = t; int v = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, l}); return s; }
Tr attachCherry(const Tr &t, int k, int i, int j) { Tr s = t; int v = s.nv++, w = s.nv++; auto [a, b] = s.e[k]; s.e[k] = {a, v}; s.e.push_back({v, b}); s.e.push_back({v, w}); s.e.push_back({w, i}); s.e.push_back({w, j}); return s; }
set<int> splitsOf(const Tr &t, int leafmask) {
    auto g = adj(t); set<int> r;
    for (auto [a, b] : t.e) { int m = sideMask(g, a, b); int c = canonSplit(m, leafmask); if (__builtin_popcount(c) >= 2) r.insert(c); }
    return r;
}
// ---------- Fitch over all colourings ----------
void fitch(const Tr &t, vector<int8_t> &L) {
    auto g = adj(t);
    // root at leaf 0
    vector<int> order, par(t.nv, -1); vector<pair<int,int>> st = {{g[0][0], 0}};
    while (!st.empty()) { auto [v, p] = st.back(); st.pop_back(); par[v] = p; order.push_back(v); for (int w : g[v]) if (w != p) st.push_back({w, v}); }
    static vector<vector<uint8_t>> S; static vector<vector<int8_t>> C;
    S.assign(t.nv, vector<uint8_t>(NX)); C.assign(t.nv, vector<int8_t>(NX, 0));
    for (int l = 0; l < n; l++) for (int x = 0; x < NX; x++) S[l][x] = 1 << (x >> l & 1);
    for (int idx = (int)order.size() - 1; idx >= 0; idx--) {
        int v = order[idx]; if (v < n) continue;
        int c[2], q = 0; for (int w : g[v]) if (w != par[v]) c[q++] = w;
        auto &A = S[c[0]], &B = S[c[1]]; auto &CA = C[c[0]], &CB = C[c[1]]; auto &R = S[v]; auto &CR = C[v];
        for (int x = 0; x < NX; x++) { uint8_t I = A[x] & B[x]; R[x] = I ? I : (A[x] | B[x]); CR[x] = CA[x] + CB[x] + (I == 0); }
    }
    int r = g[0][0]; L.resize(NX);
    for (int x = 0; x < NX; x++) L[x] = C[r][x] + ((S[r][x] >> (x & 1) & 1) == 0);
}
// ---------- polynomials ----------
typedef vector<ll> P;
P polyOf(const vector<int8_t> &t, const vector<int> &w) { P p(n + 2, 0); for (int x = 0; x < NX; x++) p[t[x]] += w[x]; return p; }
ll binom(int a, int b) { if (b < 0 || b > a) return 0; ll r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }
vector<pair<int,int>> RANGE;
ll val(const P &p, int k, int a) { ll s = 0, pw = 1; for (int i = 0; i <= min(k, a); i++, pw *= 2) if (k - i < (int)p.size()) s += binom(a, i) * pw * p[k - i]; return s; }
vector<int8_t> minOut(const vector<int8_t> &L, int l) { vector<int8_t> r(NX); for (int x = 0; x < NX; x++) r[x] = min(L[x], L[x ^ (1 << l)]); return r; }

