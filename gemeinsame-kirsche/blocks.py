"""Trees on m blocks, all block messages at once.

A tree is a nested pair, rooted at block 0.  A block sends 1, -1 or 0 (undecided or absent).  tables(m) gives, for every
tree S and every pattern in {1,-1,0}^m, the number of changes of S between the blocks.
A block with one leaf sends 1, -1 with weight 1.  A block with two leaves sends 1, -1 with weight 1 and 0 with weight 2z.
An absent block sends 0 with weight 1.
"""
import itertools
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'viele-tausche'))
from nonneg import prove  # noqa: E402


def insert(t, leaf):
    out = [(t, leaf)]
    if isinstance(t, tuple):
        out += [(a, t[1]) for a in insert(t[0], leaf)] + [(t[0], b) for b in insert(t[1], leaf)]
    return out


def all_trees(m):
    trees = [1]
    for leaf in range(2, m):
        trees = [s for t in trees for s in insert(t, leaf)]
    return trees


def patterns(m):
    return np.array(list(itertools.product((1, -1, 0), repeat=m)), dtype=np.int8).T


def changes(t, X):
    cost = np.zeros(X.shape[1], dtype=np.int8)

    def walk(t):
        nonlocal cost
        if not isinstance(t, tuple):
            return X[t]
        a, b = walk(t[0]), walk(t[1])
        cost = cost + (a * b == -1)
        return np.sign(a + b)
    r = walk(t)
    return (cost + (r * X[0] == -1)).astype(np.int8)


def clusters(t, m):
    """Leaf sets of all edges, both sides."""
    out = set()

    def rec(t):
        q = frozenset([t]) if not isinstance(t, tuple) else rec(t[0]) | rec(t[1])
        out.add(q)
        return q
    rec(t)
    full = frozenset(range(m))
    return out | {full - q for q in out}


def code(t, m, label):
    """Canonical name of the unrooted tree whose leaves carry labels."""
    adj, new = {}, [m]

    def rec(t):
        if not isinstance(t, tuple):
            return t
        a, b = rec(t[0]), rec(t[1])
        v = new[0]
        new[0] += 1
        for x in (a, b):
            adj.setdefault(v, []).append(x)
            adj.setdefault(x, []).append(v)
        return v
    v = rec(t)
    adj.setdefault(v, []).append(0)
    adj.setdefault(0, []).append(v)

    def name(v, p):
        if v < m:
            return str(label[v])
        return '(' + ','.join(sorted(name(x, v) for x in adj[v] if x != p)) + ')'
    return min(str(label[i]) + name(adj[i][0], i) for i in range(m))


def shapes(trees, m):
    seen = {}
    for i, t in enumerate(trees):
        seen.setdefault(code(t, m, [0] * m), i)
    return sorted(seen.values())


def weights(X, t, size, absent):
    """Matrix pattern x k: weight of the patterns with t = k changes in T, for block sizes 1, 2 and absent blocks."""
    m = len(size)
    w = np.ones(X.shape[1])
    stars = np.zeros(X.shape[1], dtype=np.int64)
    for i in range(m):
        zero = X[i] == 0
        if i in absent:
            w *= zero
        elif size[i] == 1:
            w *= ~zero
        else:
            w *= np.where(zero, 2, 1)
            stars += zero
    total = t + stars
    n = sum(size[i] for i in range(m) if i not in absent)
    M = np.zeros((X.shape[1], n // 2 + 2))
    M[np.arange(X.shape[1]), np.minimum(total, n // 2 + 1)] = w
    assert not M[:, -1].any()
    return M[:, :-1], n


def quotient(S, t, M):
    """Rows R(T,S) = Delta / (2z(1-z)), coefficients of z^0, z^1, ...; one row per tree S."""
    D = np.rint(S @ M - t @ M).astype(np.int64)
    H = np.cumsum(D, axis=1)
    assert not H[:, 0].any() and not H[:, -1].any() and not (H % 2).any()
    return H[:, 1:-1] // 2 if H.shape[1] > 2 else np.zeros((len(H), 1), dtype=np.int64)


def laurent(R, shift):
    """u^shift * R(z) with z = (u^2-1)/2, times a power of 2, as {exponent: integer}."""
    from math import comb
    F, top = {}, len(R) - 1
    for j, c in enumerate(R):
        if c:
            for i in range(j + 1):
                e = 2 * i + shift
                F[e] = F.get(e, 0) + int(c) * comb(j, i) * (-1) ** (j - i) * 2 ** (top - j)
    return F
