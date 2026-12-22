"""Fallen claims A, B, C at n = 12, k = 3 with plain Fitch counting over all characters (no block formula)."""
from itertools import product
from blocklib import all_trees, attach_next_to, cherries, edge_views, remove, splits
import numpy as np

JOIN = np.array([[0, 0, 0, 0], [0, 1, 3, 1], [0, 3, 2, 2], [0, 1, 2, 3]])
CH = np.array([(1,) + b for b in product((1, 2), repeat=11)])


def score(t):
    def rec(u):
        if isinstance(u, int):
            return CH[:, u], 0
        (a, ca), (b, cb) = rec(u[0]), rec(u[1])
        return JOIN[a, b], ca + cb + ((a | b) == 3) * (a != 3) * (b != 3)
    return rec(t)[1]


def expand(t, sz):
    start = np.concatenate(([0], np.cumsum(sz)))

    def block(i):
        u = int(start[i])
        for j in range(u + 1, int(start[i + 1])):
            u = (u, j)
        return u

    def rec(u):
        return block(u) if isinstance(u, int) else (rec(u[0]), rec(u[1]))
    return rec(t)


def E(T, S, sz):
    t, s = score(expand(T, sz)), score(expand(S, sz))
    return int(2 * (s - t)[t == 3].sum())


def steps(S, m):
    """all regrafting neighbours: (tree, is a neighbour tree)"""
    me = splits(S, m)
    for a, b in edge_views(S):
        for prune, rest in ((a, b), (b, a)):
            if not isinstance(rest, int):
                for u, v in edge_views(rest):
                    new = ((u, prune), v)
                    d = len(me - splits(new, m))
                    if d:
                        yield new, d == 1


T = (((((((0, 2), 3), 4), 5), 6), 1))
sz = (2, 2, 2, 1, 1, 2, 2)
S = ((0, 6), (2, (1, (4, (3, 5)))))
e = E(T, S, sz)
print("A: T =", T, "sizes", sz, "S =", S, "E(S) =", e)
for i, j in cherries(T, 7):
    print("   T-cherry", (i, j), "E after either move:", E(T, attach_next_to(remove(S, i), i, j), sz),
          E(T, attach_next_to(remove(S, j), j, i), sz))
common = lambda U: len(splits(U, 7) & splits(T, 7))
print("C: smallest E over steps gaining a common split:", min(E(T, U, sz) for U, _ in steps(S, 7) if common(U) > common(S)),
      "| over all steps (claim D):", min(E(T, U, sz) for U, _ in steps(S, 7)))
sz = (1, 1, 2, 2, 2, 2, 2)
S = ((0, 6), (5, (4, (3, (2, 1)))))
print("B: sizes", sz, "S =", S, "E(S) =", E(T, S, sz), "smallest E over neighbour trees of S:",
      min(E(T, U, sz) for U, nni in steps(S, 7) if nni), "| over all steps:", min(E(T, U, sz) for U, _ in steps(S, 7)))
