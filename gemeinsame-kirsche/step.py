"""J: F(T,S) - F(T-ij, S-ij) has only non-negative coefficients in w, for every cherry {i,j} of T made of two single leaves.
L: the same with a common cherry {i,j}: F[block i has 2 leaves] - F[block i absent], for every block i.

Exact, all orders in w, all pairs on m blocks, other block sizes 1 and 2.  usage: python3 step.py J|L m
"""
import itertools
import sys
import time

import numpy as np

from blocks import all_trees, changes, clusters, code, laurent, patterns, prove, quotient, shapes, weights


def main():
    kind, m = sys.argv[1], int(sys.argv[2])
    start = time.time()
    trees, X = all_trees(m), patterns(m)
    S = np.stack([changes(t, X) for t in trees]).astype(np.float64)
    seen, polys, cases, zero, base = set(), {}, 0, 0, 0
    for a in shapes(trees, m):
        T, t = trees[a], S[a].astype(np.int64)
        marks = [sorted(q) for q in clusters(T, m) if len(q) == 2] if kind == 'J' else [[i] for i in range(m)]
        for mark in marks:
            rest = [i for i in range(m) if i not in mark]
            for sizes in itertools.product((1, 2), repeat=len(rest)):
                size = [1 if kind == 'J' else 2] * m
                for i, d in zip(rest, sizes):
                    size[i] = d
                name = code(T, m, ['x' if i in mark else size[i] for i in range(m)])
                if name in seen:
                    continue
                seen.add(name)
                M, n = weights(X, t, size, ())
                R = quotient(S, S[a], M)
                M0, n0 = weights(X, t, size, set(mark))
                assert n0 == n - 2
                R0 = quotient(S, S[a], M0)
                # u^2 R0 = (1 + 2z) R0
                J = np.zeros((len(trees), max(R.shape[1], R0.shape[1] + 1)), dtype=np.int64)
                J[:, :R.shape[1]] += R
                J[:, :R0.shape[1]] -= R0
                J[:, 1:R0.shape[1] + 1] -= 2 * R0
                J = np.delete(J, a, axis=0)
                cases += len(J)
                base += int((~np.delete(R0, a, axis=0).any(axis=1)).sum())
                zero += int((~J.any(axis=1)).sum())
                for row in np.unique(J, axis=0):
                    polys.setdefault((n, tuple(int(x) for x in row)), (name, None))
    bad = []
    for (n, row), (name, _) in polys.items():
        if prove(laurent(row, 8 - n)) is None:
            bad.append((n, row, name))
    print('%s, m = %d: %d marked trees T, %d cases, %d different polynomials, slack 0 in %d, T-ij = S-ij in %d, NOT PROVED: %d  (%d s)'
          % (kind, m, len(seen), cases, len(polys), zero, base, len(bad), time.time() - start), flush=True)
    for b in bad[:8]:
        print('   n = %d, slack polynomial %s, T = %s' % b)


if __name__ == '__main__':
    main()
