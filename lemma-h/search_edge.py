"""Hill climbing over pairs of trees on m blocks, for versuche/rand-3k3.md. Floating point, a hint and not a proof.

usage: python3 search_edge.py MODE m seconds
  M        smallest mean(H) - (n-5)/3                                        (one block infinite, the others 1 to 3 leaves)
  regraft  smallest gain in F(S) = E[W^2 (2t+s-n+7/2)] by the best single regrafting of S, T and S without common cherry
  mean     the same for the best cherry of T, averaged over its two moves
  better   the same for the best cherry of T and the better of its two moves
  lc       smallest h_j^2 / (h_(j-1) h_(j+1)), at most 44 leaves (all numbers below 2^53, so exact until the last division)
"""
import os
import random
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nachbarweg"))
from blocklib import XY, attach_next_to, cherries, cherry_masks, edge_views, remove, splits  # noqa: E402
from mean_of_h import block  # noqa: E402

JOIN = np.array([[0, 2, 0], [2, 1, 1], [0, 1, 2]], dtype=np.int8)      # messages 0 = a, 1 = b, 2 = *
COST = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], dtype=np.int8)


def random_tree(m, rng):
    t = (0, 1)
    for i in range(2, m):
        a, b = rng.choice(list(edge_views(t)))
        t = ((a, i), b)
    return t


def regrafts(t):
    for a, b in edge_views(t):
        for x, y in ((a, b), (b, a)):
            if not isinstance(y, int):
                for u, v in edge_views(y):
                    yield ((u, x), v)


def cost(t, st):
    def rec(u):
        if isinstance(u, int):
            return st[:, u], 0
        (a, x), (b, y) = rec(u[0]), rec(u[1])
        return JOIN[a, b], x + y + COST[a, b]
    return np.asarray(rec(t)[1], float)


def functional(T, sizes, st):
    p, e = np.ones(len(st)), np.zeros(len(st))
    for i, d in enumerate(sizes):
        P, Q = block(d)
        p *= np.array(P)[st[:, i]]
        e += np.array(Q)[st[:, i]]
    t = cost(T, st)

    def F(S):
        s = cost(S, st)
        return float(((s - t) ** 2 * (2 * t + s + 3.5 + e)) @ p), float((s - t) ** 2 @ p)
    return F


def value(mode, T, S, sizes, st):
    m = len(sizes)
    if splits(T, m) == splits(S, m):
        return None
    if mode == "lc":
        return log_concavity(T, S, sizes, st)
    if 0 not in sizes or cherry_masks(S, m) & cherry_masks(T, m):
        return None
    F = functional(T, sizes, st)
    f, w = F(S)
    if mode == "M":
        return f / w / 3
    if mode == "regraft":
        seen = {splits(x, m): x for x in regrafts(S)}
        return f - min(F(x)[0] for x in seen.values())
    gains = [(f - F(attach_next_to(remove(S, j), j, i))[0], f - F(attach_next_to(remove(S, i), i, j))[0]) for i, j in cherries(T, m)]
    return max(sum(g) / 2 if mode == "mean" else max(g) for g in gains)


def log_concavity(T, S, sizes, st):
    if sum(sizes) > 44:
        return None
    K = sum(sizes) // 2 + 2
    W = np.zeros((1, K))
    W[0, 0] = 1
    for p in sizes:
        parts = []
        for pol in (XY(p)[0], XY(p)[0], XY(p)[1]):
            M = np.zeros_like(W)
            for i, v in enumerate(pol):
                if v and i < K:
                    M[:, i:] += v * W[:, :K - i]
            parts.append(M)
        W = np.stack(parts, 1).reshape(-1, K)
    t = cost(T, st).astype(int)
    w, D = cost(S, st) - t, np.zeros(K)
    for c in range(t.max() + 1):
        D[c:] += (w[t == c] @ W[t == c])[:K - c]
    h = np.cumsum(D)
    pos = np.nonzero(h > .5)[0]
    g = h[pos[0]:pos[-1] + 1]
    if (g < .5).any():
        return -1.
    return float((g[1:-1] ** 2 / (g[:-2] * g[2:])).min()) if len(g) > 2 else 9.


def climb(a):
    mode, m, seconds, seed = a
    rng, best, end = random.Random(seed), (99,), time.time() + seconds
    st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
    pool = [1, 1, 2, 3, 5] if mode == "lc" else [1, 2, 2]
    while time.time() < end:
        T, S, sizes = random_tree(m, rng), random_tree(m, rng), [rng.choice(pool) for _ in range(m)]
        if mode != "lc":
            sizes[rng.randrange(m)] = 0
        c, stale = value(mode, T, S, sizes, st), 0
        if c is None:
            continue
        while stale < 100 and time.time() < end:
            T1, S1, z, r = T, S, sizes[:], rng.random()
            if r < .4:
                S1 = rng.choice(list(regrafts(S)))
            elif r < .7:
                T1 = rng.choice(list(regrafts(T)))
            elif r < .85:
                i = rng.randrange(m)
                z[i] = max(1, z[i] + rng.choice([-2, -1, 1, 2])) if mode == "lc" else rng.choice([1, 2, 3]) if z[i] else 0
            else:
                i, j = rng.sample(range(m), 2)
                z[i], z[j] = z[j], z[i]
            d = value(mode, T1, S1, z, st)
            if d is not None and d <= c + 1e-12:
                stale = 0 if d < c - 1e-9 else stale + 1
                T, S, sizes, c = T1, S1, z, d
            else:
                stale += 1
        best = min(best, (c, T, S, sizes), key=lambda r: r[0])
    return best


if __name__ == "__main__":
    mode, m, seconds = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    with Pool(4) as p:
        print(mode, m, min(p.map(climb, [(mode, m, seconds, s) for s in range(4)]), key=lambda r: r[0]), flush=True)
