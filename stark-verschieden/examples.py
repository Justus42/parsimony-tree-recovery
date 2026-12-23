"""Examples for BEWEIS.md: overlap q(T,S), excess e, margin of T, P*, spread of X and Y.

Usage: python3 examples.py        (about two minutes, 4 GB)
"""
import random
from fractions import Fraction as Fr
from math import comb
import numpy as np
from check_steps import Tree, U, balanced, beta, caterpillar, random_tree


class Lengths:
    """lengths of all characters with x_{n-1} = first colour (the other half is symmetric)"""

    def __init__(self, adj, n):
        self.adj, self.n, self.N = adj, n, 1 << (n - 1)
        u, c = self.msg(n - 1, adj[n - 1][0])
        self.t = c + (u == -1)

    def msg(self, v, w):
        if w < self.n:
            block = np.repeat(np.array([1, -1], dtype=np.int8), 1 << w)
            return np.tile(block, self.N >> (w + 1)), np.zeros(1, dtype=np.int8)
        (a, ca), (b, cb) = [self.msg(w, u) for u in self.adj[w] if u != v]
        conflict = a * b == -1
        s = np.sign(a + b).astype(np.int8)
        s[conflict] = 0
        return s, (ca + cb + conflict).astype(np.int8)


def all_influences(adj, n):
    """matrix I_ij in floating point, all pairs"""
    size = {}

    def sz(v, w):
        stack = [(v, w)]
        while stack:
            a, b = stack[-1]
            if (a, b) in size:
                stack.pop()
            elif b < n:
                size[(a, b)] = 1
                stack.pop()
            else:
                ch = [(b, u) for u in adj[b] if u != a]
                missing = [e for e in ch if e not in size]
                if missing:
                    stack += missing
                else:
                    size[(a, b)] = sum(size[e] for e in ch)
                    stack.pop()
        return size[(v, w)]

    b = [0.0] + [float(beta(d)) for d in range(1, 64)]
    I = np.zeros((n, n))
    for i in range(n):
        stack = [(i, adj[i][0], 1.0)]
        while stack:
            v, w, r = stack.pop()
            if w < n:
                I[i, w] = r
                continue
            c = [u for u in adj[w] if u != v]
            for u, other in (c, c[::-1]):
                stack.append((w, u, r * b[min(63, sz(w, other))]))
    return I


def overlap(A, B, n):
    return np.minimum(all_influences(A, n), all_influences(B, n)).sum() / n


def analyse(name, A, B, n):
    t, s = Lengths(A, n).t, Lengths(B, n).t
    W = s.astype(np.int64) - t
    K = n // 2 + 1
    cnt = 2 * np.bincount(t, minlength=K)
    delta = [2 * int(v) for v in np.rint(np.bincount(t, weights=W, minlength=K))]
    H, acc = [], 0
    for d in delta:
        acc += d
        H.append(acc)
    e = Fr(sum(j * h for j, h in enumerate(H)), sum(H)) - Fr(n - 5, 3)
    k = (n - 3) // 3
    ok = True
    for a in range(0, 40):
        for kk in range(1, (n + 2 * a - 3) // 3 + 1):
            c = sum(comb(a, kk - j) * 2 ** (kk - j) * d for j, d in enumerate(delta) if 0 <= kk - j <= a)
            ok &= c > 0
    print("%-42s n=%2d k=%d  q=%.3f  e=%.3f  margin/|A_k|=%.3f  P* for a<40: %s"
          % (name, n, k, overlap(A, B, n), float(e), delta[k] / cnt[k], ok))


def grid(r, c):
    return [i * c + j for j in range(c) for i in range(r)]


if __name__ == "__main__":
    rng = random.Random(3)
    print("exact counts over all characters")
    for r, c in ((3, 3), (3, 4), (4, 4), (4, 5), (4, 6)):
        n = r * c
        analyse("caterpillar, rows against columns", caterpillar(list(range(n))), caterpillar(grid(r, c)), n)
    for n in (12, 16, 21, 24):
        order = list(range(n))
        rng.shuffle(order)
        analyse("balanced against shuffled balanced", balanced(list(range(n))), balanced(order), n)
        analyse("random against random", random_tree(n, rng), random_tree(n, rng), n)
    for n in (12, 18, 24):
        o = list(range(n))
        o[1], o[2] = o[2], o[1]
        analyse("contrast: one neighbour swap", caterpillar(list(range(n))), caterpillar(o), n)
    print("\noverlap q for larger trees (floating point)")
    for n in (16, 64, 256, 1024):
        order = list(range(n))
        rng.shuffle(order)
        r = int(n**0.5)
        base = caterpillar(list(range(n)))
        print("n=%4d  rows/columns %.4f   caterpillar/random %.4f   balanced/shuffled %.4f   sum of I per leaf: %.2f %.2f %.2f" % (
            n, overlap(base, caterpillar(grid(r, r)), n), overlap(base, random_tree(n, rng), n),
            overlap(balanced(list(range(n))), balanced(order), n),
            all_influences(base, n).sum() / n, all_influences(balanced(order), n).sum() / n, all_influences(random_tree(n, rng), n).sum() / n))
    print("\nspread of X = UW and Y = UX for random pairs, divided by sqrt(n)")
    for n in (8, 10, 12, 14, 16):
        sx, sy = [], []
        for _ in range(6):
            T, S = Tree(random_tree(n, rng), n), Tree(random_tree(n, rng), n)
            X = U((S.t - T.t).astype(float), T, n)
            Y = U(X, T, n)
            sx.append(X.std() / n**0.5)
            sy.append(Y.std() / n**0.5)
        print("n=%2d  X: largest %.3f   Y: largest %.3f" % (n, max(sx), max(sy)))
