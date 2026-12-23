"""Direct counts over all 2^n characters against the formulas of BEWEIS.md (about 20 s).
Rooted trees are nested pairs of leaf numbers."""
import random
from fractions import Fraction as Fr
from itertools import product
import numpy as np
import junction as J
from model import REP, cls, evaluate

rng = random.Random(7)


def caterpillar(leaves):
    t = leaves[0]
    for x in leaves[1:]:
        t = (t, x)
    return t


def random_arm(leaves, groups):
    """(T, S): a path arm on the given leaves with `groups` swaps (nearest neighbour interchanges)"""
    leaves = list(leaves)
    parts = 1 + 2 * groups
    cut = sorted(rng.sample(range(1, len(leaves)), parts - 1)) if parts > 1 else []
    blocks = [caterpillar(leaves[a:b]) for a, b in zip([0] + cut, cut + [len(leaves)])]
    t = s = blocks[0]
    for g in range(groups):
        x, y = blocks[1 + 2 * g], blocks[2 + 2 * g]
        shape = [lambda p: ((p, x), y), lambda p: ((p, y), x), lambda p: (p, (x, y))]
        i, j = rng.sample(range(3), 2)
        t, s = shape[i](t), shape[j](s)
    return t, s


def table(t, n):
    return [evaluate(t, c) for c in product((1, -1), repeat=n)]


def F(T, S, n):
    """2^-n (e - delta) H(1) by formula (2) of ../dicht-am-weg/BEWEIS.md, trees rooted anywhere"""
    s1 = s2 = 0
    for (u, a), (v, b) in zip(table(T, n), table(S, n)):
        th = 3 * a - n
        s1 += th * (b - a)
        s2 += th * th * (b - a)
    return Fr(-(100 * s2 + 694 * s1), 1800 * 2**n)


def state(t, s, leaves, n):
    """exact (p, 3A) of an arm on some of the n leaves"""
    p, A = [Fr(0)] * 5, [Fr(0)] * 5
    for (u, a), (v, b) in zip(table(t, n), table(s, n)):
        c = cls(u, v)
        p[c] += Fr(1, 2**n)
        A[c] += Fr(3 * a - len(leaves), 2**n)
    return p + A


def feature(y):
    """alpha, gamma, zeta, beta, beta2 of Lemma 1 (theta here is t - n/3)"""
    p, A = y[:5], [v / 3 for v in y[5:]]
    return -2 * p[1] - p[2], -p[2], A[3] - A[2], -2 * A[1] - A[2], -A[2]


# 1. two arms glued at an edge
worst = 0
for _ in range(40):
    n = rng.randint(6, 10)
    m = rng.randint(3, n - 3)
    t1, s1 = random_arm(range(m), 1)
    t2, s2 = random_arm(range(m, n), 1)
    inter = F((t1, t2), (s1, s2), n) - F((t1, t2), (s1, t2), n) - F((t1, t2), (t1, s2), n)
    a, g, z, b, b2 = feature(state(t1, s1, range(m), n))
    a_, g_, z_, b_, b2_ = feature(state(t2, s2, range(m, n), n))
    # F has the coefficient 7/6 - delta instead of 7/6 of the formula in the text
    c = Fr(5, 12) - Fr(1, 400)
    assert inter == -z * z_ / 2 - (b2 * g_ + g * b2_ + b * a_ + a * b_) / 4 - c * (a * a_ + g * g_)
print("Lemma 1: 40 random pairs exact")

# 2. three arms at a free vertex or at a swap
for kind in (0, 1, 2, 3):
    T1, T0 = J.tensor(kind, True), J.tensor(kind, False)
    for _ in range(12):
        sizes = [rng.randint(3, 4 if kind < 2 else 3) for _ in range(3)]
        n = sum(sizes) + kind
        L, k = [], 0
        for m in sizes + [kind]:
            L.append(range(k, k + m))
            k += m
        arms = [random_arm(x, rng.choice((0, 1, 1))) for x in L[:3]]
        (t1, s1), (t2, s2), (t3, s3) = arms
        if kind:
            b = caterpillar(list(L[3]))

            def tt(x, y, z):
                return ((x, y), (z, b))

            def ts(x, y, z):
                return ((x, b), (y, z))
        else:
            def tt(x, y, z):
                return ((x, y), z)
            ts = tt
        whole = F(tt(t1, t2, t3), ts(s1, s2, s3), n)
        single = [F(tt(t1, t2, t3), tt(*[arms[j][1 if j == i else 0] for j in range(3)]), n) for i in range(3)]
        y = [np.array([float(v) for v in state(a[0], a[1], x, n)]) for a, x in zip(arms, L)]
        u = [np.array([float(v) for v in state(a[0], a[0], x, n)]) for a, x in zip(arms, L)]
        val = np.einsum("ijk,i,j,k", T1, *y)
        for i in range(3):
            val -= np.einsum("ijk,i,j,k", T0, *[y[j] if j == i else u[j] for j in range(3)])
        worst = max(worst, abs(float(whole - sum(single)) - val))
print("Lemma 2: 48 random branchings, largest difference %.1e" % worst)
assert worst < 1e-12
