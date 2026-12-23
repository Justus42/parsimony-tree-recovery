"""Idea 2: is there a mixture w of level preserving moves of T with
   sum_m w_m (K_m h - h)(x) >= (k - s(x)) + delta   for all x with l(x,T)=k ?
Summing over the level gives mean(s) - k >= delta. Moves flip whole leaf sets, not single leaves.
Stage A: h = s only, w >= 0. Stage B: h ranges over s, s^2 and leaf counts of S and T, weights of any sign."""
import sys, random
import numpy as np
from scipy.optimize import linprog
from lib import *


def kernels(A, k):
    n, x = A.n, A.x
    lev = A.len == k
    E = len(A.edges)

    def by_masks(masks):
        def K(f):
            out = np.zeros(len(x))
            for m in masks:
                y = A.flip(m)
                out += np.where(lev[y], f[y], f)
            return out / len(masks)
        return K
    split = [A.mask[d] for d, u in A.edges]
    leaf = [1 << i for i in range(n)]
    two = lambda l: [a ^ b for i, a in enumerate(l) for b in l[:i]]

    def orbit(f):
        return sum(A.orbit_mean(e, f) for e in range(E)) / E

    def clade(f):
        out = np.zeros(len(x)); c = 0
        for v in range(len(A.mask)):
            if A.kids[v]:
                out += np.where(A.un[v], f[A.flip(A.mask[v])], f); c += 1
        return out / c
    return {'orbit': orbit, 'clade': clade, 'side': by_masks(split), 'sidepair': by_masks(two(split)),
            'leaf': by_masks(leaf), 'leafpair': by_masks(two(leaf))}


def counts(B):
    up = sum((B.len[B.flip(1 << i)] > B.len).astype(float) for i in range(B.n))
    dn = sum((B.len[B.flip(1 << i)] < B.len).astype(float) for i in range(B.n))
    return up, dn


def run(T, S, n, k, stage):
    A, B = Tree(T, n), Tree(S, n)
    s = B.len.astype(float); lev = A.len == k
    Ks = kernels(A, k)
    hs = [s]
    if stage == 'B':
        hs = [s, s * s, *counts(B)]
    F = [(K(h) - h)[lev] for K in Ks.values() for h in hs]
    M = np.round(np.stack(F, 1), 12)
    rows = np.unique(np.column_stack([M, s[lev]]), axis=0)
    M, r = rows[:, :-1], rows[:, -1]
    # maximise delta with M w - delta >= k - s
    c = np.zeros(M.shape[1] + 1); c[-1] = -1
    b = [(0, None) if stage == 'A' else (None, None)] * M.shape[1] + [(-k - 5, None)]
    res = linprog(c, A_ub=np.column_stack([-M, np.ones(len(M))]), b_ub=r - k, bounds=b, method='highs')
    mean = (s[lev] - k).mean()
    return (res.x[-1] if res.x is not None else None), mean


if __name__ == '__main__':
    n, k, cnt, stage, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    rng = random.Random(seed)
    ok = {'nni': [0, 0, -9.], 'random': [0, 0, -9.]}
    for _ in range(cnt):
        T = random_tree(n, rng)
        for name, S in (('nni', rng.choice(nnis(T))), ('random', random_tree(n, rng))):
            if splits(S, n) == splits(T, n):
                continue
            d, mean = run(T, S, n, k, stage)
            o = ok[name]; o[1] += 1; o[0] += d is not None and d > 1e-9
            if d is not None: o[2] = max(o[2], d / mean if mean > 0 else d)
    print(n, k, stage, {q: f'{v[0]} of {v[1]} feasible, best delta/mean {v[2]:.3f}' for q, v in ok.items()})
