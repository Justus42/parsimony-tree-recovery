"""sample_ul.py n pairs seed   (U) and (L) for random distant tree pairs, all k at once

Joint histogram of (l(f,T), l(f,T')) over all characters f. T: caterpillar of cherries,
balanced, or random; T': random leaf order on the same kinds of trees, or T after a few random
subtree moves. For each k with n >= 3k+3 the smallest c/N and P/c are kept.
"""
import random
import sys
import numpy as np
from blocks import *

n, pairs, seed = map(int, sys.argv[1:4])
rng = random.Random(seed)
f = np.arange(0, 1 << n, 2, dtype=np.uint32)
base = np.array([1 + ((f >> i) & 1) for i in range(n)], np.uint8)


def tree(kind, order):
    if kind == "cherries":
        c = [(order[i], order[i + 1]) for i in range(0, n - 1, 2)] + ([order[-1]] if n % 2 else [])
        t = c[0]
        for x in c[1:]:
            t = (t, x)
        return t
    if kind == "balanced":
        lv = list(order)
        while len(lv) > 2:
            lv = [tuple(lv[i:i + 2]) if len(lv[i:i + 2]) == 2 else lv[i] for i in range(0, len(lv), 2)]
        return tuple(lv)
    t = ((order[0], order[1]), order[2])
    for x in order[3:]:
        a, b = rng.choice(list(edge_views(t)))
        t = ((a, x), b)
    return t


def prune(t, x):
    if t == x:
        return None
    if isinstance(t, int):
        return t
    a, b = prune(t[0], x), prune(t[1], x)
    return b if a is None else a if b is None else (a, b)


def moved(t):
    for _ in range(rng.randint(2, 5)):
        x = rng.choice([a for a, b in edge_views(t) if not isinstance(b, int)])
        r = prune(t, x)
        if isinstance(r, int) or r is None:
            continue
        a, b = rng.choice(list(edge_views(r)))
        t = ((a, x), b)
    return t


best = {}
for i in range(pairs):
    kind = ["cherries", "balanced", "random"][i % 3]
    T = tree(kind, list(range(n)))
    if i // 3 % 2:
        U = moved(T)
    else:
        o = list(range(n)); rng.shuffle(o)
        U = tree(rng.choice(["cherries", "balanced", "random"]), o)
    if splits(T) == splits(U):
        continue
    a, b = change_counts(T, base).astype(int), change_counts(U, base).astype(int)
    H = 2 * np.bincount(a * 32 + b, minlength=1024).reshape(32, 32)
    v = np.arange(32)
    for k in range(2, (n - 3) // 3 + 1):
        P = int((H[k] * np.maximum(v - k, 0)).sum()); N = int((H[k] * np.maximum(k - v, 0)).sum())
        c = int(H[:k, k:].sum())
        q = best.setdefault(k, [0, 0, 0, 0, (9e9,), (9e9,)])
        q[0] += 1; q[1] += P <= c; q[2] += c < N; q[3] += P <= N
        if N and c / N < q[4][0]:
            q[4] = (c / N, kind, i // 3 % 2, P, c, N)
        if c and P / c < q[5][0]:
            q[5] = (P / c, kind, i // 3 % 2, P, c, N)
for k, q in best.items():
    print(f"n={n} k={k} (n=3k{n - 3 * k:+d}) pairs={q[0]} U fails={q[1]} L fails={q[2]} T not better={q[3]} | min c/N={q[4]} | min P/c={q[5]}")
