#pragma once
#include "trees.h"
inline Tree doubled(const Tree &t, int c) { // leaves 0..c-1 become cherries {i, m+i}
    Tree u; int m = t.m, n = m + c; u.m = n; memset(u.nb, -1, sizeof u.nb);
    auto id = [&](int x) { return x < m ? x : x + c; };
    for (int v = 0; v < t.size(); v++) for (int k = 0; k < (v < m ? 1 : 3); k++) u.nb[id(v)][k] = id(t.nb[v][k]);
    int next = n + m - 2;
    for (int i = 0; i < c; i++) insert_leaf(u, m + i, next++, i, u.nb[i][0]);
    return u;
}
inline bool shares_edge(const Tree &t, const Tree &u) { // a common split with at least two leaves on both sides
    auto splits = [](const Tree &a) { int o[MAXM][3], c = a.post(0, o); vector<uint64_t> cl(2 * a.m, 0), r; for (int l = 0; l < a.m; l++) cl[l] = 1ull << l; for (int i = 0; i < c; i++) { cl[o[i][0]] = cl[o[i][1]] | cl[o[i][2]]; if (i < c - 1) r.push_back(cl[o[i][0]]); } sort(r.begin(), r.end()); return r; };
    auto a = splits(t), b = splits(u); vector<uint64_t> d; set_intersection(a.begin(), a.end(), b.begin(), b.end(), back_inserter(d)); return !d.empty();
}
