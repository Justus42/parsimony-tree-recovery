"""Is there always an end (i,j),l of T with Br = F(T,S) - F(T-ij,S-ij) - 2w F(T-ijl,S-ijl) >= 0?  Single leaves only, exact.

usage: python3 ends.py n      (all shapes of T, all trees S != T; n = 7, 8)
"""
import sys

import numpy as np

from blocks import all_trees, changes, clusters, laurent, patterns, prove, quotient, shapes, weights


def ends(T, n):
    c = clusters(T, n)
    out = []
    for q in c:
        if len(q) == 2:
            for l in set(range(n)) - q:
                if q | {l} in c or any(len(d) == 2 and l in d and not d & q and d | q in c for d in c):
                    out.append((sorted(q), l))
    return out


def main():
    n = int(sys.argv[1])
    trees, X = all_trees(n), patterns(n)
    S = np.stack([changes(t, X) for t in trees]).astype(np.float64)
    known, pairs, none, every = {}, 0, 0, 0
    for a in shapes(trees, n):
        t, size = S[a].astype(np.int64), [1] * n
        R = quotient(S, S[a], weights(X, t, size, ())[0])
        good = []
        for q, l in ends(trees[a], n):
            R0 = quotient(S, S[a], weights(X, t, size, set(q))[0])
            R1 = quotient(S, S[a], weights(X, t, size, set(q) | {l})[0])
            # everything times u^(8-n): R - (1 + 2z) R0 - 2z R1
            B = np.zeros((len(trees), R.shape[1] + 1), dtype=np.int64)
            B[:, :R.shape[1]] += R
            B[:, :R0.shape[1]] -= R0
            B[:, 1:R0.shape[1] + 1] -= 2 * R0
            B[:, 1:R1.shape[1] + 1] -= 2 * R1
            rows, back = np.unique(B, axis=0, return_inverse=True)
            for row in map(tuple, rows.tolist()):
                if row not in known:
                    known[row] = prove(laurent(row, 8 - n)) is not None
            good.append(np.array([known[r] for r in map(tuple, rows.tolist())])[back.ravel()])
        good = np.delete(np.array(good), a, axis=1)
        pairs += good.shape[1]
        none += int((~good.any(axis=0)).sum())
        every += int(good.all(axis=0).sum())
    print('n = %d: %d pairs, no end with Br >= 0: %d, all ends with Br >= 0: %d' % (n, pairs, none, every))


if __name__ == '__main__':
    main()
