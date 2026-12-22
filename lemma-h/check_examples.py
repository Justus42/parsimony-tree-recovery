"""Recount the examples in versuche/lemma-h-verschaerfungen.md.  Row k of the joint table: how many x with l(x,T) = k have l(x,S) = s."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'nachbarweg'))
from blocklib import tree_cost  # noqa: E402

EX = [
    ('dominance', 12, 3, (0, ((8, (3, (4, ((2, 10), 9)))), ((7, (6, (5, 1))), 11))), (0, (((3, (4, 2)), 8), ((7, (6, (5, ((10, 9), 1)))), 11)))),
    ('T cherry, equal colours', 9, 2, (0, (2, ((8, 1), ((6, 4), ((3, 7), 5))))), (0, (2, ((5, (7, 3)), ((6, 4), (1, 8)))))),
    ('T cherry, different colours', 9, 2, (0, ((((((6, 4), 7), (2, 1)), 5), 8), 3)), (0, (3, (8, (5, ((6, 2), ((1, 4), 7))))))),
    ('S cherry, equal colours', 9, 2, (0, ((6, ((5, 1), 8)), (((3, 4), 2), 7))), (0, ((7, (2, ((5, 4), 3))), (6, (1, 8))))),
]


def flat(t): return [t] if isinstance(t, int) else flat(t[0]) + flat(t[1])


def cherries(t):
    out = []

    def rec(u):
        if isinstance(u, int): return
        if isinstance(u[0], int) and isinstance(u[1], int): out.append(u)
        rec(u[0]); rec(u[1])
    rec(t)
    top = t[1]                                                 # t = (0, top): leaf 0 may form a cherry too
    out += [(0, c) for c in top if isinstance(c, int)]
    return out


for name, n, k, T, S in EX:
    assert sorted(flat(T)) == sorted(flat(S)) == list(range(n))
    x = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1
    t, s = tree_cost(T, (x + 1).astype(np.int8)).astype(int), tree_cost(S, (x + 1).astype(np.int8)).astype(int)
    L = t == k
    row = np.bincount(s[L], minlength=n // 2 + 1)
    print('%s: n = %d, k = %d, row %s, total %d' % (name, n, k, row.tolist(), (s - k)[L].sum()))
    if 'cherry' in name:
        eq = 'equal' in name
        for a, b in cherries(T if name[0] == 'T' else S):
            G = L & ((x[:, a] == x[:, b]) == eq)
            print('   cherry %d,%d: group sum %d' % (a, b, (s - k)[G].sum()))
