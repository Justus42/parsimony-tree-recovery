"""Idea 6: does the simplest explicit rule already work? x sends its weight to all sinks within two leaves, in proportion to their
capacity. Load(y)/capacity(y) must be <= 1. Also brute force control of the n/4, n/3 lemma (localmax.py)."""
import random
from lib import *


def masks(A, r):
    l = [1 << i for i in range(A.n)]
    out = l if r == 1 else l + [a ^ b for i, a in enumerate(l) for b in l[:i]]
    return [A.flip(m) for m in out] + [A.x]


def load(T, S, n, k):
    A, B = Tree(T, n), Tree(S, n); t, s = A.len.astype(int), B.len.astype(int)
    w = lambda h: np.abs(2 * s - 2 * h - 1) * ((t <= h) != (s <= h))
    a, b, M = w(k - 1), w(k), masks(A, 2)
    N = sum(b[m] for m in M); assert (N[a > 0] > 0).all()
    c = np.where(a > 0, a / np.maximum(N, 1), 0)
    return sum(c[m] for m in M)[b > 0].max(), b.sum() / a.sum()


rng = random.Random(2)
for n, k, cnt in ((9, 2, 60), (12, 3, 30), (15, 4, 6)):
    for name in ('nni', 'random'):
        v = []
        for _ in range(cnt):
            T = random_tree(n, rng); S = rng.choice(nnis(T)) if name == 'nni' else random_tree(n, rng)
            if splits(S, n) != splits(T, n): v.append(load(T, S, n, k))
        print(n, k, name, 'pairs', len(v), 'rule works for', sum(x[0] <= 1 + 1e-9 for x in v), 'worst load', round(max(v)[0], 3))
for n in (6, 7, 8, 9, 10):
    lo = [n, n]
    for _ in range(1500):
        A = Tree(random_tree(n, rng), n)
        for r in (1, 2):
            top = np.max([A.len[m] for m in masks(A, r)], axis=0)
            lo[r - 1] = min(lo[r - 1], int(A.len[top == A.len].min()))
    print('n', n, 'smallest t without a raising change of <=1, <=2 leaves:', lo)
