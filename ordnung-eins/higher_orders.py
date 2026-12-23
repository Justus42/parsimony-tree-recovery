"""Exact gains F(T,S) - F(T-ij,S-ij) in orders 0..3 for one pair whose common chain is made longer and longer.

Shows that "every cherry" fails in order 3, too (see BEWEIS.md, section 6).  All numbers are exact fractions.
"""
import os
import sys
from fractions import Fraction

ORDERS = 4  # orders 0..3, i.e. all splits with at most four changes in T

# pair with 26 leaves found in kirsche-gegensuche/ (pull request 127); cherries {0,24} and {1,25}
T26 = (23, (((((((((((((((((((((0, 24), 4), 7), 15), 8), 13), 3), 6), 14), 12), 18), 9), 5), 16), 10), 22), 17), 20), 19), 2),
            (((1, 25), 11), 21)))
S26 = (23, ((((15, (((3, (6, (14, (12, ((9, (5, (((22, (17, (20, 19))), 10), 16))), 18))))), 13), 8)), 7),
             ((((0, 24), (1, 25)), 4), (21, 11))), 2))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def drop(t, out):
    if isinstance(t, int):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def lengthen(t, new):
    """Puts the leaves `new` into the chain next to leaf 22, between 22 and 17 (consecutive in both trees)."""
    if isinstance(t, int):
        return t
    a, b = (lengthen(u, new) for u in t)
    if b == 22:                      # T: ((rest, 22), 17) -> new leaves directly above 22
        a, b = (a, 22), None
        for y in new:
            a = (a, y)
        return a
    if a == 22:                      # S: (22, (17, ...)) -> new leaves directly below 22
        for y in reversed(new):
            b = (y, b)
        return (22, b)
    return (a, b)


def few_changes(t, K):
    """All colourings (bit masks) with at most K changes, sorted by number of changes and root state (0, 1, 2 = both)."""
    if isinstance(t, int):
        return {(0, 0): [0], (0, 1): [1 << t]}
    A, B, out = few_changes(t[0], K), few_changes(t[1], K), {}
    for (i, p), xs in A.items():
        for (j, q), ys in B.items():
            m, c = (q, 0) if p == 2 else (p, 0) if q == 2 or p == q else (2, 1)
            if i + j + c <= K:
                out.setdefault((i + j + c, m), []).extend(x | y for x in xs for y in ys)
    return out


def total_length(t, xs):
    """Sum of Fitch lengths over all colourings in xs, all at once with long integers."""
    n = max(leaves(t)) + 1
    columns = [int("".join("1" if x >> y & 1 else "0" for x in xs), 2) for y in range(n)]
    full = (1 << len(xs)) - 1

    def go(t):
        if isinstance(t, int):
            return full & ~columns[t], columns[t], 0
        a0, a1, c = go(t[0])
        b0, b1, d = go(t[1])
        clash = full & ~(a0 & b0 | a1 & b1)
        return a0 & b0 | clash, a1 & b1 | clash, c + d + bin(clash).count("1")

    return go(t)[2]


def power(e, k):
    """[w^k] u^e for u^2 = 1 + 2 w u^3."""
    v = Fraction(1) if k == 0 else Fraction(e)
    for i in range(1, k):
        v *= 3 * k + e - 2 * i
    for i in range(2, k + 1):
        v /= i
    return v


def coefficients(T, S):
    n = len(leaves(T))
    D = [0] * (ORDERS + 1)
    for (t, _), xs in few_changes(T, ORDERS).items():
        if t:
            D[t] += total_length(S, xs) - t * len(xs)
    R, h = [], Fraction(0)
    for k in range(1, ORDERS + 1):
        h += Fraction(D[k], 2)
        R.append(h)
    return [sum(R[j] * power(3 * j + 8 - n, k - j) for j in range(k + 1)) for k in range(ORDERS)]


def gain(T, S, cherry):
    a, b = coefficients(T, S), coefficients(drop(T, cherry), drop(S, cherry))
    return [str(x - y) for x, y in zip(a, b)]


if __name__ == "__main__":
    sizes = [int(a) for a in sys.argv[1:]] or [26, 32, 38, 44, 50]
    for n in sizes:
        new = list(range(26, n))
        T, S = lengthen(T26, new), lengthen(S26, new)
        assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
        print(f"n = {n}: F = {[str(x) for x in coefficients(T, S)]}  gain {{0,24}}: {gain(T, S, {0, 24})}"
              f"  gain {{1,25}}: {gain(T, S, {1, 25})}", flush=True)
