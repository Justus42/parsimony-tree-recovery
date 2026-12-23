"""Hill climb for a counterexample to the noise path (floating point, a hint only).
Minimises F'(r)/(r * scale) over r in [0.02, 1]. usage: search.py n k a seconds seed"""
import random
import sys
import time

import numpy as np

from trees import lengths, move_leaf, popcount, random_tree, walsh, weight

R = np.linspace(0.02, 1, 50)


def value(T, S, n, k, a):
    t = lengths(T, n)
    W = lengths(S, n) - t
    if not W.any():
        return None
    w = weight(t, k, a)
    d = np.arange(n + 1)
    c = walsh(w).astype(float) * walsh(W)
    C = np.bincount(popcount(n), weights=c, minlength=n + 1)
    slope = (d * C * R[:, None] ** np.maximum(d - 1, 0)).sum(1) / R
    return slope.min() / (w.sum() * np.abs(W).sum())


def main():
    n, k, a, seconds, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed)
    end = time.time() + seconds
    best, evals = (9.0,), 0
    while time.time() < end:
        T = random_tree(n, rng)
        S = random_tree(n, rng) if rng.random() < .3 else move_leaf(T, n, rng)
        v = value(T, S, n, k, a)
        idle = 0
        while v is not None and idle < 60 and time.time() < end:
            u = rng.random()
            T2 = move_leaf(T, n, rng) if u < .6 else T
            S2 = move_leaf(S, n, rng) if u > .4 else S
            v2 = value(T2, S2, n, k, a)
            evals += 1
            if v2 is not None and v2 < v - 1e-12:
                T, S, v, idle = T2, S2, v2, 0
            else:
                idle += 1
        if v is not None and v < best[0]:
            best = (v, T, S)
    print(f"n={n} k={k} a={a}: smallest normalised slope {best[0]:.4f}, evaluations {evals}, pair {best[1]} | {best[2]}",
          flush=True)


if __name__ == "__main__":
    main()
