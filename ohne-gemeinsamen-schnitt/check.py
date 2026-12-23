"""Independent recount (Sankoff's algorithm, all 2^n characters) of the pairs quoted in BERICHT.md.   python3 check.py"""
import random
from fractions import Fraction as Fr
from math import comb

import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def cost(t, n):
    """number of changes of every character; characters are the integers 0 .. 2^n - 1"""
    x = np.arange(1 << n)

    def rec(v):
        if isinstance(v, int):
            bit = (x >> v & 1).astype(np.int8)
            return 99 * bit, 99 * (1 - bit)
        (a0, a1), (b0, b1) = rec(v[0]), rec(v[1])
        a0, a1 = np.minimum(a0, a1 + 1), np.minimum(a1, a0 + 1)
        b0, b1 = np.minimum(b0, b1 + 1), np.minimum(b1, b0 + 1)
        return (a0 + b0).astype(np.int8), (a1 + b1).astype(np.int8)
    c0, c1 = rec(t)
    return np.minimum(c0, c1).astype(np.int64)


def splits(t, n):
    """nontrivial splits, each as the side without leaf n - 1"""
    full, out = frozenset(range(n)), set()

    def rec(v):
        s = frozenset([v]) if isinstance(v, int) else rec(v[0]) | rec(v[1])
        side = full - s if n - 1 in s else s
        if 2 <= len(side) <= n - 2:
            out.add(side)
        return s
    rec(t)
    return out


def in_class_b(T, S, n):
    """every common split has equal trees on at least one side"""
    A, B = splits(T, n), splits(S, n)
    d = A - B
    return bool(d) and all(all(not u <= c for u in d) or all(u <= c for u in d) for c in A & B)


def margin(T, S, k, n):
    """E, E/|A_k|, X"""
    t, s = cost(T, n), cost(S, n)
    d = [int((s - t)[t == j].sum()) for j in range(n)]
    h = np.cumsum(d).tolist()
    assert min(h) >= 0 and h[-1] == 0
    X = Fr(sum(j * v for j, v in enumerate(h)), sum(h)) - Fr(n - 5, 3)
    return d[k], Fr(d[k], int((t == k).sum())), X


def chain(order):
    t = order[0]
    for v in order[1:]:
        t = (t, v)
    return t


def size_a(n, k):
    return 2 ** k * (comb(n - 1 - k, k) + comb(n - k, k))


def far_leaf():
    for k in range(1, 6):
        n = 3 * k + 3
        T, S = chain(list(range(n))), chain(list(range(1, n)) + [0])
        assert not splits(T, n) & splits(S, n)
        E, q, X = margin(T, S, k, n)
        assert E == 2 ** k * (comb(2 * k + 2, k) - comb(2 * k + 2, k - 1)) and q == Fr(1, k + 2)
        print("far leaf n=%d k=%d: E=%d, E/|A_k|=%s, X=%.4f" % (n, k, E, q, X))
    for k in range(1, 400):
        assert (k + 2) * 2 ** k * (comb(2 * k + 2, k) - comb(2 * k + 2, k - 1)) == size_a(3 * k + 3, k)
    print("far leaf: formula E = |A_k|/(k+2) for k < 400")


PAIRS = [  # name, class, n, k, T, S, expected E, expected X to four digits
    ("smallest X, class A", "A", 12, 3, ((4, ((7, ((8, (10, 0)), 9)), 1)), ((2, (3, 5)), 6)),
     (4, (((9, ((3, ((0, ((2, 6), 10)), 5)), 8)), 7), 1)), 254, .6575),
    ("smallest X, class A", "A", 18, 5, ((((((2, ((10, ((1, 0), 13)), ((8, (5, 14)), 6))), 16), 3), 9), (12, 11)), (4, (15, 7))),
     ((4, ((((15, (13, 10)), 7), 1), 0)), ((9, (3, (2, 16))), (5, (14, (12, (11, (6, 8))))))), 17048, .6420),
    ("smallest E, class B", "B", 12, 3, ((5, ((((6, 7), (8, 2)), (3, 10)), (4, 0))), (9, 1)),
     ((5, ((4, 0), (((8, 2), (3, 10)), (7, 6)))), (1, 9)), 8, .1905),
]


def quoted():
    for name, cls, n, k, T, S, E0, X0 in PAIRS:
        T, S = (T, n - 1), (S, n - 1)
        assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
        assert in_class_b(T, S, n) if cls == "B" else not splits(T, n) & splits(S, n)
        E, q, X = margin(T, S, k, n)
        assert E == E0 and abs(float(X) - X0) < 6e-5, (E, float(X))
        print("%s n=%d k=%d: E=%d, E/|A_k|=%.4f, X=%.4f" % (name, n, k, E, q, X))


def random_tree(n, rng):
    a = list(range(n))
    while len(a) > 1:
        x, y = (a.pop(rng.randrange(len(a))) for _ in range(2))
        a.append((x, y))
    return a[0]


def random_pairs():
    rng = random.Random(1)
    for n, k, m in ((9, 2, 300), (12, 3, 300), (15, 4, 100), (18, 5, 12)):
        v = []
        while len(v) < m:
            T, S = random_tree(n, rng), random_tree(n, rng)
            if not splits(T, n) & splits(S, n):
                v.append(float(margin(T, S, k, n)[1]))
        print("random pairs without common split n=%d k=%d (%d pairs): E/|A_k| mean %.3f, smallest %.3f" % (n, k, m, sum(v) / m, min(v)))


if __name__ == "__main__":
    far_leaf()
    quoted()
    random_pairs()
