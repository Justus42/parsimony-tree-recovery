"""Check the sharpened drift bound (Lemma 1 in BEWEIS.md): u - d >= n - 4v + 1 whenever v >= 1 and u >= 1.

1. The finite table: one inequality per pair of subtrees.   2. Brute force for all tree shapes with n <= N leaves (default 11).
usage: python3 check_drift.py [N]
"""
import itertools, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'nachbarweg'))
from blocklib import shapes, tree_cost  # noqa: E402

# K[flag][incoming][outgoing]; messages a, b, *; flag 1: the subtree has inner cost >= 1.  None: impossible
K = {0: {'a': dict(zip('ab*', (0, 2, None))), 'b': dict(zip('ab*', (2, 0, None))), '*': dict(zip('ab*', (1, 1, None)))},
     1: {'a': dict(zip('ab*', (-1, 2, -1))), 'b': dict(zip('ab*', (2, -1, -1))), '*': dict(zip('ab*', (0, 0, 0)))}}


def join(p, q): return q if p == '*' else p if q == '*' or p == q else '*'


def check_table():
    for m in 'ab*':                                            # a single leaf of colour r counts 0 / 1 / 2 for u / z / d
        for r in 'ab': assert K[0][m][r] >= (0 if m == r else 1 if m == '*' else 2)
    cases = 0
    for m, r1, r2, f1, f2 in itertools.product('ab*', 'ab*', 'ab*', (0, 1), (0, 1)):
        x, y = K[f1][join(m, r2)][r1], K[f2][join(m, r1)][r2]
        if x is None or y is None: continue
        c = int(r1 != r2 and '*' not in (r1, r2))
        bound = K[max(f1, f2, c)][m][join(r1, r2)]
        assert bound is not None and x + y <= 4 * c + bound, (m, r1, r2, f1, f2)
        cases += 1
    print('table: %d cases fine' % cases)


def brute(n):
    N = 1 << (n - 1)
    st = 1 + ((np.arange(N)[:, None] >> np.arange(n)) & 1).astype(np.int8)
    tight = set()
    for T in shapes(n):
        t = tree_cost(T, st).astype(int)
        u, d = np.zeros(N, int), np.zeros(N, int)
        for i in range(n):
            y = np.arange(N) ^ (1 << i)
            y = np.where(y >= N, (2 * N - 1) ^ y, y)           # colour swap: leaf n - 1 always has colour 0
            u += t[y] > t; d += t[y] < t
        ok = (t >= 1) & (u >= 1)
        e = (u - d - n + 4 * t)[ok]
        assert e.min() >= 1
        assert (u - d - n + 4 * t).min() >= 0
        tight |= set(t[ok][e == 1].tolist())
    print('n = %d: bound holds for all shapes and characters, equality for v in %s' % (n, sorted(tight)))


if __name__ == '__main__':
    check_table()
    for n in range(4, (int(sys.argv[1]) if len(sys.argv) > 1 else 11) + 1): brute(n)
