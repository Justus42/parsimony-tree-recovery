"""Reproduces the failed ideas listed in ../versuche/freie-ideensuche.md. Exact arithmetic.

Run: python3 check_killed.py        (about 1 minute)"""
from fractions import Fraction
from math import comb

import numpy as np

from check_bv import unrooted_shape
from ptools import all_trees, bv_quotients, lead, nni_neighbours, profile, score, splits


def k1_colour_classes():
    # Is the number of colourings with a leaves of colour 1 and k changes the same for all trees? No, n = 6.
    n = 6
    pop = np.array([bin(i).count("1") for i in range(1 << n)])
    tables = set()
    for T in all_trees(n):
        t = score(T, n)
        tables.add(tuple(np.bincount(pop * (n + 1) + t, minlength=(n + 1) ** 2)))
    cat = (((((0, 1), 2), 3), 4), 5)
    snow = (((0, 1), (2, 3)), (4, 5))
    c = [int(((pop == 2) & (score(X, n) == 1)).sum()) for X in (cat, snow)]
    assert len(tables) > 1 and c == [2, 3]
    print("K1 fails: colourings with two leaves of colour 1 and one change: caterpillar %d, three cherries %d" % tuple(c))


def k2_symmetry():
    n = 7
    T = (((0, ((2, 3), 5)), (1, 4)), 6)
    S = ((((0, (1, (3, 5))), 2), 4), 6)
    t, s = score(T, n), score(S, n)
    p = np.bincount(t * 4 + s, minlength=16).reshape(4, 4)
    assert (p != p.T).any() and lead(T, S, n) != lead(S, T, n)
    print("K2 fails: #(t=1,s=2) = %d but #(t=2,s=1) = %d; leads %s and %s" % (p[1, 2], p[2, 1], lead(T, S, n), lead(S, T, n)))


def canon(t):
    if isinstance(t, int):
        return t
    a, b = canon(t[0]), canon(t[1])

    def mn(x):
        while not isinstance(x, int):
            x = x[0]
        return x

    return (a, b) if mn(a) < mn(b) else (b, a)


def k3_weight_tree_descent():
    # S fixed. G(T) = sum of l(x,S) over colourings with l(x,T) = k. Trees T != S without a better neighbour?
    for n, k in ((8, 2), (8, 1), (9, 2)):
        trees = [(canon(T[0]), n - 1) for T in all_trees(n)]
        idx = {T: i for i, T in enumerate(trees)}
        lev = np.stack([(score(T, n) == k) for T in trees]).astype(np.float32)
        nb = np.array([[idx[(canon(X[0]), n - 1)] for X in nni_neighbours(T)] for T in trees])
        reps = {}
        for i, T in enumerate(trees):
            reps.setdefault(unrooted_shape(T, n), i)
        counts, unique_min = [], True
        for i in reps.values():
            G = lev @ score(trees[i], n).astype(np.float32)
            stuck = (G[nb].min(axis=1) >= G) & (np.arange(len(trees)) != i)
            unique_min &= bool((G > G[i]).sum() == len(trees) - 1)
            counts.append(int(stuck.sum()))
        if (n, k) == (8, 2):
            assert not unique_min
            print("positive control passed: at (8,2), outside the range, S is not always the only minimum")
        else:
            assert unique_min and min(counts) > 0
            print("K3 fails at (n,k) = (%d,%d): trees T != S without a better neighbour, per shape of S: %s" % (n, k, counts))


def common_blocks(T, S, n):
    """Number of maximal common pendant subtrees (same leaves and same inner splits)."""
    full = (1 << n) - 1

    def clusters(tree):
        out = set()

        def rec(t):
            m = (1 << t) if isinstance(t, int) else 0
            if not isinstance(t, int):
                for c in t:
                    m |= rec(c)
            out.add(m)
            out.add(full ^ m)
            return m

        rec(tree)
        return out - {0, full}

    cT, cS = clusters(T), clusters(S)

    def inner(cl, m):
        return {min(c, full ^ c) for c in cl if c & m == c and bin(c).count("1") >= 2}

    com = [m for m in cT & cS if inner(cT, m) == inner(cS, m)]
    maxi = sorted((m for m in com if not any(m & o == m and m != o for o in com)), key=lambda m: -bin(m).count("1"))
    cover = cnt = 0
    for m in maxi:
        if m & cover == 0:
            cover |= m
            cnt += 1
    assert cover == full
    return cnt


def k4_cone(n=9):
    # All polynomials R = H/(2z) for n = 9 have three coefficients. Which pairs span the cone of all of them?
    trees = all_trees(n)
    reps = {}
    for T in trees:
        reps.setdefault(unrooted_shape(T, n), T)
        if len(reps) == 6:
            break
    pts = {}
    mats = []
    for T in reps.values():
        t = score(T, n)
        mats.append((T, np.stack([(t <= j) for j in (1, 2, 3)]).astype(np.float32),
                     np.array([float((t * (t <= j)).sum()) for j in (1, 2, 3)])))
    for a in range(0, len(trees), 40000):
        blk = np.stack([score(S, n) for S in trees[a:a + 40000]]).astype(np.float32)
        for T, L, base in mats:
            H = np.rint(blk @ L.T - base[None, :]).astype(np.int64)
            uniq, first = np.unique(H, axis=0, return_index=True)
            for row, i in zip(uniq, first):
                if row[0] > 0:
                    r = tuple(int(v) // 2 for v in row)
                    pts.setdefault((Fraction(r[1], r[0]), Fraction(r[2], r[0])), (r, T, trees[a + i]))
    P = sorted(pts)

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    def half(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out

    hull = half(P)[:-1] + half(P[::-1])[:-1]
    print("K4: n = 9 has %d different rays R, the cone has %d extreme rays:" % (len(P), len(hull)))
    for p in hull:
        r, T, S = pts[p]
        print("   R = %-14s common blocks %d, splits of T missing in S %d" % (r, common_blocks(T, S, n), len(splits(T, n) - splits(S, n))))
    assert max(common_blocks(pts[p][1], pts[p][2], n) for p in hull) >= 7


def k5_average_of_repairs():
    # T has the cherry {10,9}. In S the two leaves are three edges apart, so both repairs give the same tree.
    n = 11
    T = (0, (2, (3, ((8, 1), (5, (6, (((10, 9), 7), 4)))))))
    S = (0, (((2, (10, (9, (4, 7)))), 1), ((3, (5, 6)), 8)))
    rep = (0, (((2, ((10, 9), (4, 7))), 1), ((3, (5, 6)), 8)))
    om = [a - b for a, b in zip(lead(T, S, n), lead(T, rep, n))]
    a, k = 2, 4                                   # n + 2a = 3k + 3
    val = sum(om[i] * comb(a, k - i) * 2 ** (k - i) for i in range(len(om)) if 0 <= k - i <= a)
    assert om == [0, 2, 8, -10, 0, 0] and val == -8
    print("K5 fails: Delta(T,S) - Delta(T,repaired) =", om, "and [z^4](1+2z)^2 of it is", val, "at n + 2a = 3k + 3")


def k6_relative_log_concavity():
    n = 11
    T = ((((0, 1), (((2, ((((4, 7), 8), 5), 9)), 3), 6)), 10))
    S = ((((0, 7), 1), (((2, (((8, 5), 4), 9)), 3), 6)), 10)
    T, S = (T[0], T[1]), S
    h = profile(T, S, n)
    q = bv_quotients(h, n)
    assert q[1][1] > q[0][1]
    print("K6 fails: h =", h, "quotients", [(j, str(v)) for j, v in q], "are not decreasing")


def remark_common_leaf():
    # Section 4: adding one common leaf (at different places in T and S) can raise h_j by far more than the factor 2.
    import random
    from ptools import _insert_at, _positions, rand_tree, spr_random
    rng, m, worst = random.Random(5), 10, {}
    for it in range(300):
        A = rand_tree(m, rng)
        B = rand_tree(m, rng) if it % 2 else spr_random(spr_random(A, rng), rng)
        if splits(A, m) == splits(B, m):
            continue
        h = profile(A, B, m)
        A2 = (_insert_at(A[0], rng.choice(_positions(A[0])), m), m - 1)
        B2 = (_insert_at(B[0], rng.choice(_positions(B[0])), m), m - 1)
        h2 = profile(A2, B2, m + 1)
        for j in (1, 2, 3):
            if h[j] > 0:
                worst[j] = max(worst.get(j, 0), Fraction(h2[j], 2 * h[j]))
    assert worst[2] > 1
    print("remark: largest h_j(with common leaf) / (2 h_j) for 10 leaves, j = 1, 2, 3:", [round(float(worst[j]), 2) for j in (1, 2, 3)])


if __name__ == "__main__":
    k1_colour_classes()
    k2_symmetry()
    k3_weight_tree_descent()
    k4_cone()
    k5_average_of_repairs()
    k6_relative_log_concavity()
    remark_common_leaf()
