"""P+ on eight single leaves: which pairs have R = 1 (F = 1, not positive in higher orders)?  Expected: only (2,2,2,2)."""
import itertools

import numpy as np

from blocks8 import all_trees, canon, edges, sankoff

m, trees = 8, all_trees(8)
P = np.array(list(itertools.product((1, -1), repeat=m)), dtype=np.int8)
L = np.stack([sankoff(t, P) for t in trees])
shapes = {}
for a, t in enumerate(trees):
    shapes.setdefault(canon(edges(t, m), m, [0] * m), a)


def cherries(t):
    adj = edges(t, m)
    return {(i, j) for i in range(m) for j in range(i) if adj[i][0] == adj[j][0]}


found = other = 0
for a in shapes.values():
    D = np.stack([((L - L[a]) * (L[a] == k)).sum(1) for k in range(5)], 1)
    R = np.cumsum(D, 1)[:, 1:] // 2
    for b in np.flatnonzero((R == [1, 0, 0, 0]).all(1)):
        found += 1
        other += len(cherries(trees[a]) & cherries(trees[b])) != 4
print('shapes %d, pairs with R = 1: %d, of these not four common cherries: %d' % (len(shapes), found, other))
