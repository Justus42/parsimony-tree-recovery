"""Exact integer checks for versuche/rand-3k3.md (blocks and trees as in nachbarweg/blocklib.py).

usage: python3 check_edge.py          counterexamples, about 1 s
       python3 check_edge.py table    sharper form of conjecture M for 5 and 6 blocks, about 3 s
"""
import itertools
import os
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nachbarweg"))
from blocklib import (XY, all_trees, attach_next_to, cherries, cherry_masks, remove, shapes, splits, states, tree_cost)  # noqa: E402


def level_scores(T, trees, sizes, ks=None):
    """For every tree S the list over j of sum of s - t over the characters with t = j (Python integers)."""
    m, st = len(sizes), states(len(sizes))
    t = tree_cost(T, st).astype(int)
    parts = [(XY(p)[0], XY(p)[0], XY(p)[1]) for p in sizes]
    top = max(ks) + 1 if ks else sum(sizes) // 2 + 2
    W = np.zeros((1, top), dtype=object)
    W[0, 0] = 1
    for tr in parts:
        out = []
        for pol in tr:
            N = np.zeros_like(W)
            for i, v in enumerate(pol):
                if v and i < top:
                    N[:, i:] += v * W[:, :top - i]
            out.append(N)
        W = np.stack(out, 1).reshape(-1, top)
    res = []
    for S in trees:
        w = tree_cost(S, st).astype(int) - t
        row = [0] * top
        for i in np.nonzero(w)[0]:
            for c in range(top - t[i]):
                row[c + t[i]] += int(w[i]) * W[i, c]
        res.append(row)
    return res


def h_of(row):
    h, c = [], 0
    for v in row:
        c += v
        h.append(c)
    assert c == 0
    while h and h[-1] == 0:
        h.pop()
    return h


def excess_mean(h, n):
    return Fr(sum(j * v for j, v in enumerate(h)), sum(h)) - Fr(n - 5, 3)


def sturm_real_roots(p):
    """number of distinct real roots of the integer polynomial p (coefficients from low to high)"""
    def trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    def rem(a, b):
        a = a[:]
        while len(a) >= len(b):
            f = a[-1] / b[-1]
            for i in range(len(b)):
                a[len(a) - len(b) + i] -= f * b[i]
            a.pop()
        return trim(a)
    seq = [[Fr(v) for v in p], [Fr(i * v) for i, v in enumerate(p)][1:]]
    while True:
        r = [-v for v in rem(seq[-2], seq[-1])]
        if not r:
            break
        seq.append(r)
    signs = lambda s: sum(a * b < 0 for a, b in zip(s, s[1:]))
    squarefree = len(seq[-1]) == 1
    return signs([q[-1] * (-1) ** (len(q) - 1) for q in seq]) - signs([q[-1] for q in seq]), squarefree


def cherry_moves(T, S, m):
    return [(attach_next_to(remove(S, j), j, i), attach_next_to(remove(S, i), i, j)) for i, j in cherries(T, m)]


def counterexamples():
    T, S, sz = (((((0, 2), 3), 4), 5), 1), ((3, 5), (0, (4, (2, 1)))), [3, 4, 2, 3, 3, 2]
    h = h_of(level_scores(T, [S], sz)[0])
    real, sqf = sturm_real_roots(h[1:])
    assert sqf and real < len(h) - 2
    print("1. H =", h, "has", real, "real roots besides 0, degree would allow", len(h) - 2)

    T, S, sz = (((4, 1), 2), (0, (3, (5, 6)))), ((5, (0, 2)), (3, (4, (6, 1)))), [1, 2, 1, 1, 2, 1, 2]
    h = h_of(level_scores(T, [S], sz)[0])
    g = h[next(i for i, v in enumerate(h) if v):]
    N = len(g) - 1
    q = min(Fr(g[j] ** 2 * j * (N - j), g[j - 1] * g[j + 1] * (j + 1) * (N - j + 1)) for j in range(1, N))
    assert q < 1
    print("2. Newton's inequalities fail: H =", h, "smallest quotient", q)

    print("3. cherry step at the edge n = 3k + 3: change of the sum over t = k, best cherry (negative = tree gets better)")
    cases = [("mean of both moves", (((3, (5, (0, 4))), ((6, 7), 1)), 2), (((2, 1), 5), (3, (0, (6, (4, 7))))), [2, 0, 1, 1, 2, 1, 2, 2]),
             ("better of both moves", ((2, (4, (7, (1, (0, (3, 6)))))), 5), ((3, (5, (7, (4, (0, 1))))), (2, 6)), [0, 1, 2, 2, 1, 2, 2, 1])]
    for name, T, S, sz in cases:
        m = len(sz)
        assert not cherry_masks(T, m) & cherry_masks(S, m)
        for k in (5, 8, 12, 20, 40):
            n = 3 * k + 3
            z = [p or n - sum(sz) for p in sz]
            mv = cherry_moves(T, S, m)
            rows = level_scores(T, [S] + [x for p in mv for x in p], z, [k])
            e = [r[k] for r in rows]
            pairs = list(zip(e[1::2], e[2::2]))
            best = min((Fr(a + b, 2) if name.startswith("mean") else Fr(min(a, b))) - e[0] for a, b in pairs)
            print("   %-20s k = %2d: excess of S %.4g, best change / excess %+.5f" % (name, k, e[0], float(best / e[0])))


def neighbour_minimum(n):
    mu = lambda p: Fr(sum(i * v for i, v in enumerate(XY(p)[0])), sum(XY(p)[0]))
    return min((1 + mu(a) + mu(b) + mu(c) + mu(n - a - b - c) - Fr(n - 5, 3), (a, b, c, n - a - b - c))
               for a in range(1, n) for b in range(a, n) for c in range(b, n) if n - a - b - c >= c)


def table_job(a):
    T, sizes = a
    m, n = len(sizes), sum(sizes)
    trees = [S for S in all_trees(m) if splits(S, m) != splits(T, m) and not cherry_masks(S, m) & cherry_masks(T, m)]
    st, best = states(m), None
    t = tree_cost(T, st).astype(np.int64)
    A, B = np.ones(1, dtype=np.int64), np.zeros(1, dtype=np.int64)      # value and derivative at z = 1 of the block product
    for p in sizes:
        v = [np.array([sum(q), sum(i * x for i, x in enumerate(q))], dtype=np.int64) for q in (XY(p)[0], XY(p)[0], XY(p)[1])]
        A, B = (np.stack([A * x[0] for x in v], 1).reshape(-1), np.stack([B * x[0] + A * x[1] for x in v], 1).reshape(-1))
    for S in trees:
        s = tree_cost(S, st).astype(np.int64)
        w = (s - t) ** 2
        # H(1) = (1/2) sum W^2, H'(1) = (1/6) sum W^2 (2t + s - 3/2) with total lengths t, s
        h0, h1 = int(w @ A), int((w * (4 * t + 2 * s - 3)) @ A + 6 * (w @ B))
        q = Fr(h1, 6 * h0) - Fr(n - 5, 3)
        if best is None or q < best[0]:
            best = (q, T, S, sizes)
    return n, best


def table():
    for m, sizes in ((5, range(1, 7)), (6, range(1, 4))):
        R = {}
        with Pool() as pool:
            for n, b in pool.imap_unordered(table_job, [(T, z) for T in shapes(m) for z in itertools.product(sizes, repeat=m)], chunksize=16):
                if b and (n not in R or b[0] < R[n][0]):
                    R[n] = b
        for n in sorted(R):
            if n >= 8:
                nb = neighbour_minimum(n)
                assert R[n][0] >= nb[0]
                print("m = %d n = %2d: smallest mean(H) - (n-5)/3 = %.5f, neighbours %.5f at %s" % (m, n, R[n][0], nb[0], nb[1]), flush=True)


if __name__ == "__main__":
    table() if sys.argv[1:] == ["table"] else counterexamples()
