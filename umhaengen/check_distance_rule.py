"""Does some regrafting step that brings S closer to T (regrafting distance d) strictly lower E(S)?  All block patterns.

usage: check_distance_rule.py m n k     S and T are trees on m common blocks of total size n
E(S) = sum over A_k(T) of l(x,S) - l(x,T).  Uses nachbarweg/blocklib.py.
"""
import os
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nachbarweg"))
from blocklib import all_trees, edge_views, neighbours, shapes, split_index, splits, states, tree_cost, weights  # noqa: E402
from polys import compositions  # noqa: E402

m, n, k = map(int, sys.argv[1:4])
trees = all_trees(m)
N = len(trees)
ix = split_index(m)
CM = np.stack([tree_cost(t, states(m)) for t in trees])
SPR = np.array([sorted(neighbours(t, m)) for t in trees])


def patterns():
    """one pair (tree on blocks, block sizes) per isomorphism class of T"""
    for t in shapes(m):
        seen, ev = set(), list(edge_views(t))
        for sz in compositions(n, m):
            def canon(u):
                return str(sz[u]) if isinstance(u, int) else "(" + ",".join(sorted((canon(u[0]), canon(u[1])))) + ")"
            key = min("|".join(sorted((canon(a), canon(b)))) for a, b in ev)
            if key not in seen:
                seen.add(key)
                yield t, sz


def distances(ti):
    d = np.full(N, 99)
    d[ti] = 0
    r = 0
    while (d == 99).any():
        d[(d == 99) & (d[SPR] == r).any(1)] = r + 1
        r += 1
    return d


cnt, ex, dist, npat = Counter(), {}, {}, 0
for t, sz in patterns():
    npat += 1
    W, tc = weights(t, sz, [k])
    w = W[k]
    nz = np.nonzero(w)[0]
    assert w.sum() < 2**50
    E = np.rint(CM[:, nz].astype(float) @ w[nz].astype(float)).astype(np.int64) - int(tc @ w)
    ti = ix[splits(t, m)]
    if ti not in dist:
        dist[ti] = distances(ti)
    d = dist[ti]
    best = np.where(d[SPR] < d[:, None], E[SPR], 2**62).min(1)
    for r in range(1, d.max() + 1):
        at = d == r
        bad = at & (best >= E)
        cnt[f"d={r}"] += int(at.sum())
        cnt[f"d={r} fails"] += int(bad.sum())
        if bad.any() and r not in ex:
            s = int(np.argmax(bad))
            ex[r] = (t, sz, trees[s], int(E[s]), "best closer tree:", int(best[s]))
print(f"m={m} n={n} k={k}: {npat} patterns of T, {N - 1} trees S each; pairs by distance:", dict(cnt))
for r in ex:
    print("    first failure at distance", r, ex[r])
