"""Intermediate claims of the neighbour-tree route, tested on all block patterns.
usage: check_moves.py m n k      E(S) = sum over A_k(T) of s - t, S and T trees on m blocks of total size n
 A  T and S without common T-cherry: for some T-cherry {i,j}, moving i next to j or j next to i does not raise E
 A' the same with the mean of the two moves
 B  S != T is no strict local minimum of E under NNI steps
 C  some regrafting step gives more common splits with T and does not raise E
 D  some regrafting step strictly lowers E
"""
import sys
from collections import Counter
from functools import lru_cache
import numpy as np
from blocklib import (all_trees, attach_next_to, cherries, edge_views, neighbours, remove, shapes, split_index,
                      splits, states, tree_cost, weights)
from polys import compositions

m, n, k = map(int, sys.argv[1:4])
trees = all_trees(m)
N = len(trees)
ix = split_index(m)
sp = [splits(t, m) for t in trees]
CM = np.stack([tree_cost(t, states(m)) for t in trees])
NNI = np.array([sorted(neighbours(t, m, "nni")) for t in trees])
SPR = np.array([sorted(neighbours(t, m)) for t in trees])
pos = {s: i for i, s in enumerate(sorted(set().union(*sp)))}
inc = np.zeros((N, len(pos)), np.int16)
for i, s in enumerate(sp):
    inc[i, [pos[x] for x in s]] = 1


@lru_cache(None)
def moved(i, j):
    return np.array([ix[splits(attach_next_to(remove(t, i), i, j), m)] for t in trees])


@lru_cache(None)
def has(i, j):
    a = (1 << i) | (1 << j)
    a = a if not a & 1 else ((1 << m) - 1) & ~a
    return np.array([a in s for s in sp])


def patterns():
    for t in shapes(m):
        seen, ev = set(), list(edge_views(t))
        for sz in compositions(n, m):
            def canon(u):
                return str(sz[u]) if isinstance(u, int) else "(" + ",".join(sorted((canon(u[0]), canon(u[1])))) + ")"
            key = min("|".join(sorted((canon(a), canon(b)))) for a, b in ev)
            if key not in seen:
                seen.add(key)
                yield t, sz


cnt, ex = Counter(), {}
npat = 0
for t, sz in patterns():
    npat += 1
    W, tc = weights(t, sz, [k])
    w = W[k]
    nz = np.nonzero(w)[0]
    assert w.sum() < 2**50
    E = np.rint(CM[:, nz].astype(float) @ w[nz].astype(float)).astype(np.int64) - int(tc @ w)
    ti = ix[splits(t, m)]
    assert E[ti] == 0
    other = np.arange(N) != ti

    def note(name, bad):
        cnt[name] += int(bad.sum())
        if bad.any() and name not in ex:
            s = int(np.argmax(bad))
            ex[name] = (t, sz, trees[s], int(E[s]))
    note("T loses or ties", (E <= 0) & other)
    ch = cherries(t, m)
    red = ~np.any([has(i, j) for i, j in ch], axis=0)
    gmin = np.max([E - np.minimum(E[moved(i, j)], E[moved(j, i)]) for i, j in ch], axis=0)
    gavg = np.max([2 * E - E[moved(i, j)] - E[moved(j, i)] for i, j in ch], axis=0)
    note("A fails", red & (gmin < 0))
    note("A' fails", red & (gavg < 0))
    note("B fails", other & (E[NNI].min(1) > E))
    com = inc @ inc[ti]
    e = E[SPR]
    note("C fails", other & (np.where(com[SPR] > com[:, None], e, 2**62).min(1) > E))
    note("D fails", other & (e.min(1) >= E))
print(f"m={m} n={n} k={k} patterns of T: {npat}, trees S each: {N - 1}, ", dict(cnt))
for a in ex:
    print("    first case,", a + ":", ex[a])
