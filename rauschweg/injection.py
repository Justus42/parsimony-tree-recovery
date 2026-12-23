"""Leaf step without S: rooted tree with p leaves, P_m = colourings with root message +1 and length m.
Is there an injection P_{m-1} -> P_m that only turns + into -? It would prove the leaf step for every S."""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from trees import message


def shapes(p, memo={1: [None]}):
    if p not in memo:
        memo[p] = [(x, y) for a in range(1, p // 2 + 1) for i, x in enumerate(shapes(a))
                   for j, y in enumerate(shapes(p - a)) if a < p - a or j >= i]
    return memo[p]


def label(t, counter):
    if t is None:
        return next(counter)
    return label(t[0], counter), label(t[1], counter)


for m, sizes in ((1, range(5, 9)), (2, range(8, 11)), (3, range(11, 12))):
    for p in sizes:
        idx = np.arange(1 << p)
        bad = 0
        for s in shapes(p):
            u, c = message(label(s, iter(range(p))), idx)
            P, Q = idx[(u == 1) & (c == m - 1)], idx[(u == 1) & (c == m)]
            G = csr_matrix((Q[None, :] & ~P[:, None]) == 0)
            bad += (maximum_bipartite_matching(G, perm_type="column") >= 0).sum() < len(P)
        print(f"m={m} p={p}: rooted shapes {len(shapes(p))}, no injection for {bad}", flush=True)
