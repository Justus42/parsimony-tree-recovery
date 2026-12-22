"""Zeros of H(z) (Lemma H) near the segment [1/2, 1]: hill climbing over pairs of trees on m blocks. A hint, not a proof.

usage: python3 search_zeros.py m max_leaves seconds
Prints the smallest distance of a zero from the segment. Integer coefficients are exact, zeros by mpmath with 60 digits for the final pair.
"""
import os
import random
import sys
import time
from multiprocessing import Pool

import mpmath
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", d) for d in ("lemma-h", "nachbarweg")]
from blocklib import XY, splits  # noqa: E402
from search_edge import cost, random_tree, regrafts  # noqa: E402


def h_poly(T, S, sizes, st):
    """coefficients of H as Python integers"""
    K = sum(sizes) // 2 + 2
    t = cost(T, st).astype(int)
    w = cost(S, st).astype(int) - t
    use = np.nonzero(w)[0]
    P = [[1] + [0] * (K - 1) for _ in use]
    dtype = np.int64 if sum(sizes) <= 55 else object
    W = np.zeros((len(use), K), dtype=dtype)
    W[:, 0] = 1
    for i, p in enumerate(sizes):
        X, Y = XY(p)
        N = np.zeros_like(W)
        for star in (False, True):
            rows = np.nonzero((st[use, i] == 2) == star)[0]
            for c, v in enumerate(Y if star else X):
                if v and c < K:
                    N[rows, c:] += v * W[rows, :K - c]
        W = N
    D = [0] * K
    for c in range(K):
        for d in set(t[use]):
            if c >= d:
                r = t[use] == d
                D[c] += int((W[r, c - d] * w[use][r]).sum())
    h, a = [], 0
    for v in D:
        a += v
        h.append(a)
    assert a == 0 and min(h) >= 0
    while h and h[-1] == 0:
        h.pop()
    return h


def distance(z):
    x = min(max(z.real, .5), 1.)
    return abs(z - x)


def quick(h):
    lo = next(i for i, v in enumerate(h) if v)
    g = [float(v) for v in h[lo:]]
    return min((distance(z) for z in np.roots(g[::-1])), default=9.)


def climb(a):
    m, cap, seconds, seed = a
    rng, best, end = random.Random(seed), (99,), time.time() + seconds
    st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
    while time.time() < end:
        T, S, z = random_tree(m, rng), random_tree(m, rng), [rng.choice([1, 1, 2, 3, 4, 6]) for _ in range(m)]
        if splits(T, m) == splits(S, m) or sum(z) > cap:
            continue
        c, stale = quick(h_poly(T, S, z, st)), 0
        while stale < 60 and time.time() < end:
            T1, S1, y, r = T, S, z[:], rng.random()
            if r < .35:
                S1 = rng.choice(list(regrafts(S)))
            elif r < .6:
                T1 = rng.choice(list(regrafts(T)))
            else:
                i = rng.randrange(m)
                y[i] = max(1, y[i] + rng.choice([-2, -1, 1, 2, 5]))
            if splits(T1, m) == splits(S1, m) or sum(y) > cap:
                stale += 1
                continue
            d = quick(h_poly(T1, S1, y, st))
            if d <= c + 1e-12:
                stale = 0 if d < c - 1e-7 else stale + 1
                T, S, z, c = T1, S1, y, d
            else:
                stale += 1
        best = min(best, (c, T, S, z), key=lambda r: r[0])
    return best


if __name__ == "__main__":
    m, cap, seconds = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    with Pool(4) as p:
        c, T, S, z = min(p.map(climb, [(m, cap, seconds, s) for s in range(4)]), key=lambda r: r[0])
    st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
    h = h_poly(T, S, z, st)
    lo = next(i for i, v in enumerate(h) if v)
    mpmath.mp.dps = 60
    roots = mpmath.polyroots([mpmath.mpf(v) for v in h[lo:]][::-1], maxsteps=500, extraprec=400)
    near = min(roots, key=lambda r: distance(complex(r)))
    print("m = %d, at most %d leaves: smallest distance %.4f, zero %s, n = %d" % (m, cap, distance(complex(near)), mpmath.nstr(near, 6), sum(z)), T, S, z, flush=True)
