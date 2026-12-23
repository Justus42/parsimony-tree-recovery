"""Exact checks of the formulas used in BERICHT.md (integers and fractions only)."""
import random
from fractions import Fraction
from math import comb

import numpy as np

from trees import (lengths, message, popcount, products, random_tree, shape_representatives,
                   walsh, weight)


def rooted_at(tree, leaf):
    """The tree with `leaf` removed, rooted at its former position."""
    def rec(t, above):
        if isinstance(t, int):
            return above if t == leaf else None
        a, b = t
        for x, y in ((a, b), (b, a)):
            r = rec(x, y if above is None else (y, above))
            if r is not None:
                return r
        return None

    return tree[1] if leaf == tree[0] else rec(tree[1], tree[0])


def poly_mul(a, b, top):
    out = [0] * (top + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= top:
                out[i + j] += x * y
    return out


def g_poly(m, top):
    """Colourings of a rooted tree with m leaves and message +1 or 0, counted by length (depends on m only)."""
    p, q = [1] + [0] * top, [0] * (top + 1)
    for _ in range(m - 1):
        p, q = [x + y for x, y in zip(p, q)], [0] + [2 * x for x in p[:-1]]
    return [x + y for x, y in zip(p, q)]


def side_branches(tree, i, j, n):
    """Sizes of the subtrees hanging off the path from leaf i to leaf j."""
    masks = []

    def rec(t):
        if isinstance(t, int):
            return 1 << t
        a, b = rec(t[0]), rec(t[1])
        masks.append((a, b, ((1 << n) - 1) ^ a ^ b))
        return a | b

    rec(tree[1])
    out = []
    for parts in masks:
        rest = [bin(m).count("1") for m in parts if not (m >> i) & 1 and not (m >> j) & 1]
        if len(rest) == 1:
            out.append(rest[0])
    return out


def check_sum(rng):
    """1. The sum of all c(B) is 2^n * sum_x w(x) W(x)."""
    for _ in range(60):
        n, k, a = rng.choice([(7, 1, 0), (8, 2, 1), (9, 2, 0), (9, 3, 2)])
        T, S = random_tree(n, rng), random_tree(n, rng)
        t, s = lengths(T, n), lengths(S, n)
        assert products(T, S, n, k, a).sum() == 2**n * (weight(t, k, a) * (s - t)).sum()


def check_leaf_step(rng):
    """2. g(all) - g(all minus i) = 2^n * [z^k](1+2z)^a (1-z)/2 * sum_y z^t'(y) (|r| - r*rho)."""
    for _ in range(40):
        n, k, a = rng.choice([(7, 1, 0), (8, 2, 1), (9, 2, 0)])
        T, S = random_tree(n, rng), random_tree(n, rng)
        c = products(T, S, n, k, a)
        idx = np.arange(1 << n)
        for i in range(n):
            left = c[(idx >> i) & 1 == 1].sum()
            y = idx[(idx >> i) & 1 == 0]
            r, cost = message(rooted_at(T, i), y)
            rho, _ = message(rooted_at(S, i), y)
            f = np.abs(r) - r * rho
            level = [(weight(cost, m, a) * f).sum() if m >= 0 else 0 for m in (k, k - 1)]
            assert 2 * left == 2**n * (level[0] - level[1])


def check_pairs(rng):
    """3. Product formulas for two-leaf coefficients."""
    for _ in range(40):
        n, k, a = rng.choice([(7, 1, 0), (8, 2, 1), (9, 2, 0), (10, 2, 1)])
        T = random_tree(n, rng)
        t = lengths(T, n)
        w_hat, t_hat = walsh(weight(t, k, a)), walsh(t)
        for i in range(n):
            for j in range(i):
                sizes = side_branches(T, i, j, n)
                poly = [2, -2] + [0] * (k - 1) if k else [2]
                lam = Fraction(-1, 2)
                for m in sizes:
                    poly = poly_mul(poly, g_poly(m, k), k)
                    lam *= Fraction(2, 3) + Fraction(1, 3) * Fraction(-1, 2)**m
                val = sum(comb(a, e) * 2**e * poly[k - e] for e in range(min(a, k) + 1))
                b = (1 << i) | (1 << j)
                assert w_hat[b] == val and Fraction(int(t_hat[b]), 2**n) == lam


def check_coins():
    """4. Coin form: number of colourings with k changes = decided + undecided endings."""
    for n in range(4, 12):
        for T in shape_representatives(n, tries=200)[:4]:
            cnt = np.bincount(lengths(T, n), minlength=n)
            for k in range(1, n):
                p, q = n - 1 - 2 * k, n - 2 * k
                a = comb(p + k, k) * 2**(k + 1) if p >= 0 else 0
                b = comb(q + k - 1, k - 1) * 2**k if q >= 0 else 0
                assert cnt[k] == a + b


def outside_range():
    """5. Few changes compared with n: the pair part C_2 is negative, so the noise path fails there."""
    n, k = 15, 1
    T = (0, (((((((2, 10), 8), 1), ((3, 4), 12)), 9), ((6, (13, 11)), (7, 14))), 5))
    S = (0, ((((((2, 10), (8, 1)), ((3, 4), 12)), 9), (((13, 11), 6), (7, 14))), 5))
    C = np.zeros(n + 1, np.int64)
    np.add.at(C, popcount(n), products(T, S, n, k, 0))
    print("n=15 k=1: C_2 * 2^30 =", C[2], " lead * 2^30 =", C.sum())
    assert C[2] < 0 < C.sum()


def pair_part(T, S, n, k):
    """C_2 * 2^n for a = 0 by the product formula, exact."""
    total = Fraction(0)
    for i in range(n):
        for j in range(i):
            poly = [2, -2] + [0] * (k - 1)
            lam = [Fraction(1, 2), Fraction(1, 2)]
            for which, tree in enumerate((T, S)):
                for m in side_branches(tree, i, j, n):
                    lam[which] *= Fraction(2, 3) + Fraction(1, 3) * Fraction(-1, 2)**m
                    if which == 0:
                        poly = poly_mul(poly, g_poly(m, k), k)
            total += poly[k] * (lam[0] - lam[1])
    return total


def outside_range_24():
    """6. The same for n = 24, k = 2 (too large for full enumeration, product formula only)."""
    T = (0, (((((12, 6), 17), 8), (((((((((13, (20, 15)), (4, 2)), 18), (1, (((19, 10), 14), 21))), 3), 5), 16),
                                    ((23, 7), 11)), 9)), 22))
    S = (0, (((((12, 6), 17), 8), (((((((((13, (20, 15)), (4, 2)), 18), (((19, 10), (14, 21)), 1)), 3), 5), 16),
                                    ((23, 7), 11)), 9)), 22))
    T15 = (0, (((((((2, 10), 8), 1), ((3, 4), 12)), 9), ((6, (13, 11)), (7, 14))), 5))
    S15 = (0, ((((((2, 10), (8, 1)), ((3, 4), 12)), 9), (((13, 11), 6), (7, 14))), 5))
    assert pair_part(T15, S15, 15, 1) * 2**15 == -17744  # agrees with full enumeration
    v = pair_part(T, S, 24, 2)
    print("n=24 k=2: C_2 * 2^24 =", v, "=", float(v))
    assert v < 0


if __name__ == "__main__":
    rng = random.Random(7)
    check_sum(rng)
    check_leaf_step(rng)
    check_pairs(rng)
    check_coins()
    print("formulas 1-4: all exact checks passed")
    outside_range()
    outside_range_24()
