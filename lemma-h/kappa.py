"""Exact lower bound for kappa, and why kappa cannot give conjecture M (see versuche/kappa.md).

usage: python3 kappa.py        about 1 s

Every character is counted with Sankoff's algorithm, no messages are used. l(x, S') and l(x, S'') differ by one TBR step:
cutting one edge splits both trees into the same two subtrees (checked below).
"""
from fractions import Fraction as Fr

import numpy as np

from mstar import lengths

CASES = [
    (6, (0, (3, (5, (4, (1, 2))))), (0, (((1, (2, 4)), 3), 5)), (0, ((1, (2, (4, 5))), 3))),
    (10, (0, ((8, (3, ((5, 7), 9))), (6, (4, (2, 1))))), (0, (((3, (9, 5)), 8), ((2, (7, (4, 6))), 1))), (0, (((3, 9), 8), ((2, ((7, (4, 6)), 5)), 1)))),
    (12, (0, ((7, 2), (((8, (4, (9, (((3, 5), 10), 1)))), 6), 11))), (0, ((5, 3), ((((4, ((7, ((2, 8), 11)), 6)), 9), 1), 10))),
     (0, (((((4, ((7, (2, 8)), 6)), 9), 1), 10), ((5, 3), 11)))),
]


# pairs for which the quotient |E[tau^2 D]| / E[D^2], D = l(x, S') - l(x, S''), is large
QUOTIENTS = [
    (8, (0, ((5, (4, (2, 6))), ((7, 1), 3))), (0, (((3, 5), ((6, 1), (2, 4))), 7)), (0, (7, ((2, 4), ((6, 1), (3, 5)))))),
    (10, (0, (7, ((3, ((8, (9, (1, (2, 4)))), 6)), 5))), (0, ((7, (8, 6)), ((9, 1), ((4, 2), (5, 3))))), (0, ((7, (8, 6)), ((5, 3), ((9, 1), (4, 2)))))),
    (12, (0, (10, (7, (11, ((((5, (8, (9, (4, 2)))), 1), 3), 6))))), (0, (10, (((7, ((3, ((1, 5), 6)), 11)), (2, 4)), (9, 8)))),
     (0, (10, ((7, ((3, ((1, 5), 6)), 11)), ((9, 8), (2, 4)))))),
]


def splits(tree, keep):
    """nontrivial splits of the tree restricted to the leaves in keep"""
    out = set()

    def rec(t):
        c = frozenset([t]) & keep if isinstance(t, int) else rec(t[0]) | rec(t[1])
        if 1 < len(c) < len(keep) - 1:
            out.add(min(c, keep - c, key=lambda s: (len(s), sorted(s))))
        return c
    rec(tree)
    return out


def clusters(tree):
    out = []

    def rec(t):
        c = frozenset([t]) if isinstance(t, int) else rec(t[0]) | rec(t[1])
        out.append(c)
        return c
    rec(tree)
    return out


def one_tbr(A, B, n):
    full = frozenset(range(n))
    other = set(clusters(B)) | {full - c for c in clusters(B)}
    return any(c != full and c in other and splits(A, c) == splits(B, c) and splits(A, full - c) == splits(B, full - c) for c in clusters(A))


def main():
    for n, T, S1, S2 in CASES + QUOTIENTS:
        assert one_tbr(S1, S2, n)
        N = 1 << n
        t, a, b = (lengths(x, n) for x in (T, S1, S2))
        total = int(t.sum())
        # N^2 tau^2 = (N t - total)^2
        e = Fr(sum(int(d) * int((a - b)[t == d].sum()) * int(d) for d in range(n)) * N - 2 * total * int((t * (a - b)).sum()), N * N)
        assert int((a - b).sum()) == 0
        d2 = Fr(int(((a - b) ** 2).sum()), N)
        # the neighbour pair (2, 2, 2, n - 6): E W^2 = 2 H(1) / 2^n = 4 X_{n-6}(1) / 2^n
        x = [0, 1]
        while len(x) <= max(n - 6, 1):
            x.append(x[-1] + 2 * x[-2])
        print("n = %d: |E[tau^2 (l(S') - l(S''))]| = %s = %.5f, E[(l(S') - l(S''))^2] = %.5f, quotient %.3f" % (n, abs(e), abs(e), d2, abs(e) / d2))
        if n > 8 and (n, T, S1, S2) in CASES:
            w2 = Fr(4 * x[n - 6], N)
            print("        neighbours (2,2,2,%d): E W^2 = %.5f, kappa / E W^2 is at least %.2f, conjecture M needs 17/18 = 0.944" % (n - 6, w2, abs(e) / w2))


if __name__ == "__main__":
    main()
