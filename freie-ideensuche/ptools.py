"""Shared tools: trees as nested tuples of leaf numbers 0..n-1, parsimony scores of all 2^n colourings.

Two independent scorers: `score` (Fitch, set intersection/union) and `score_sankoff` (cost per root colour).
A tree is any nesting; the top tuple may have two or three children (an unrooted binary tree written at an
edge or at an inner node)."""
import functools
import random
from fractions import Fraction

import numpy as np


@functools.lru_cache(None)
def _cols(n):
    idx = np.arange(1 << n, dtype=np.int64)
    return [((idx >> i) & 1).astype(np.int8) for i in range(n)]


def score(tree, n):
    """Fitch: number of changes for every colouring, as an int64 array of length 2^n."""
    cols = _cols(n)
    sc = np.zeros(1 << n, dtype=np.int64)

    def rec(t):
        if isinstance(t, int):
            c = cols[t]
            return 1 - c, c
        a0, a1 = rec(t[0])
        for ch in t[1:]:
            b0, b1 = rec(ch)
            i0, i1 = a0 & b0, a1 & b1
            emp = 1 - (i0 | i1)
            sc[...] += emp
            a0, a1 = i0 | (emp & (a0 | b0)), i1 | (emp & (a1 | b1))
        return a0, a1

    rec(tree)
    return sc


def score_sankoff(tree, n):
    """Sankoff: cheapest cost with root colour 0 and 1, then the minimum. Independent of `score`."""
    cols = _cols(n)
    big = 10 ** 6

    def rec(t):
        if isinstance(t, int):
            c = cols[t].astype(np.int64)
            return c * big, (1 - c) * big
        c0 = np.zeros(1 << n, dtype=np.int64)
        c1 = np.zeros(1 << n, dtype=np.int64)
        for ch in t:
            d0, d1 = rec(ch)
            c0 += np.minimum(d0, d1 + 1)
            c1 += np.minimum(d1, d0 + 1)
        return c0, c1

    c0, c1 = rec(tree)
    return np.minimum(c0, c1)


def leaves(t):
    return [t] if isinstance(t, int) else [x for c in t for x in leaves(c)]


def splits(tree, n):
    """Set of non-trivial splits, each as the bit mask of the side without leaf n-1."""
    full = (1 << n) - 1
    out = set()

    def rec(t):
        if isinstance(t, int):
            return 1 << t
        m = 0
        for c in t:
            m |= rec(c)
        mm = m if not (m >> (n - 1)) & 1 else full ^ m
        if 2 <= bin(mm).count("1") <= n - 2:
            out.add(mm)
        return m

    rec(tree)
    return frozenset(out)


def all_trees(n):
    """All (2n-5)!! unrooted binary trees on leaves 0..n-1, written as (subtree, n-1)."""

    def insert(t, leaf):
        yield (t, leaf)
        if not isinstance(t, int):
            a, b = t
            for x in insert(a, leaf):
                yield (x, b)
            for x in insert(b, leaf):
                yield (a, x)

    trees = [(0, 1)]
    for leaf in range(2, n - 1):
        trees = [x for t in trees for x in insert(t, leaf)]
    return [(t, n - 1) for t in trees]


def _positions(t):
    acc = []

    def rec(t, path):
        acc.append(path)
        if not isinstance(t, int):
            rec(t[0], path + (0,))
            rec(t[1], path + (1,))

    rec(t, ())
    return acc


def _insert_at(t, path, sub):
    if not path:
        return (t, sub)
    a = list(t)
    a[path[0]] = _insert_at(t[path[0]], path[1:], sub)
    return tuple(a)


def rand_tree(n, rng=random):
    t = (0, 1)
    for leaf in range(2, n - 1):
        t = _insert_at(t, rng.choice(_positions(t)), leaf)
    return (t, n - 1)


def spr_random(tree, rng=random):
    """One random subtree-prune-and-regraft move on a tree written as (subtree, n-1)."""
    t, root = tree
    pos = [p for p in _positions(t) if p]
    p = rng.choice(pos)

    def get(t, p):
        for i in p:
            t = t[i]
        return t

    def remove(t, p):
        if len(p) == 1:
            return t[1 - p[0]]
        a = list(t)
        a[p[0]] = remove(t[p[0]], p[1:])
        return tuple(a)

    sub = get(t, p)
    rest = remove(t, p)
    return (_insert_at(rest, rng.choice(_positions(rest)), sub), root)


def nni_neighbours(tree):
    """All nearest-neighbour interchanges of a tree written as (subtree, n-1)."""
    t, root = tree

    def rec(t):
        if isinstance(t, int):
            return
        a, b = t
        for x in rec(a):
            yield (x, b)
        for x in rec(b):
            yield (a, x)
        if not isinstance(a, int):
            c, d = a
            yield ((b, d), c)
            yield ((c, b), d)
        if not isinstance(b, int):
            c, d = b
            yield ((a, d), c)
            yield ((c, a), d)

    return [(x, root) for x in rec(t)]


def lead(T, S, n):
    """D_k = sum over colourings with l(x,T) = k of l(x,S) - l(x,T), for k = 0..n//2."""
    t, s = score(T, n), score(S, n)
    return [int(v) for v in np.bincount(t, weights=(s - t), minlength=n // 2 + 1).round()]


def profile(T, S, n):
    """h_j = D_0 + ... + D_j, the coefficients of H = Delta/(1-z)."""
    out, acc = [], 0
    for d in lead(T, S, n):
        acc += d
        out.append(acc)
    return out


def P(m, _cache={}):
    """P_m(z) = sum_j C(m-j-1, j) (2z)^j as a coefficient list; P_1 = P_2 = 1."""
    if m not in _cache:
        if m <= 0:
            _cache[m] = [0]
        elif m <= 2:
            _cache[m] = [1]
        else:
            a, b = P(m - 1), P(m - 2)
            r = [0] * max(len(a), len(b) + 1)
            for i, x in enumerate(a):
                r[i] += x
            for i, x in enumerate(b):
                r[i + 1] += 2 * x
            _cache[m] = r
    return _cache[m]


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def bv_quotients(h, n, extended=True):
    """List of (j, q_j) with q_j = (j+1) h_{j+1} / ((n-5-2j) h_j) for 3j <= n-6 (or n-5 if extended)."""
    top = (n - 5) // 3 if extended else (n - 6) // 3
    out = []
    for j in range(1, top + 1):
        if h[j] > 0 and j + 1 < len(h):
            out.append((j, Fraction((j + 1) * h[j + 1], (n - 5 - 2 * j) * h[j])))
    return out
