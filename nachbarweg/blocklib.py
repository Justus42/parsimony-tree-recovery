"""Tree pairs on m blocks (pendant rooted subtrees), exact integer arithmetic.

A block with p leaves sends Fitch message a, b or * to the rest of the tree.  The number of
characters on it with message a (same for b) resp. * and c changes is the coefficient of z^c in
X_p resp. Y_p, where w^p = Y_p + X_p w and w^2 = w + 2z.  Messages are coded 1 = a, 2 = b, 3 = *.
Trees are nested pairs, unrooted: (u, v) is the tree with an edge joining the roots of u and v.
"""
from functools import lru_cache
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def edge_views(t):
    def walk(d, u):
        yield d, u
        if not isinstance(d, int):
            yield from walk(d[0], (d[1], u))
            yield from walk(d[1], (d[0], u))
    yield from walk(t[0], t[1])
    if not isinstance(t[1], int):
        yield from walk(t[1][0], (t[1][1], t[0]))
        yield from walk(t[1][1], (t[1][0], t[0]))


@lru_cache(None)
def all_trees(m):
    if m == 2:
        return ((0, 1),)
    return tuple(((a, m - 1), b) for t in all_trees(m - 1) for a, b in edge_views(t))


def splits(t, m):
    full = (1 << m) - 1
    out = set()

    def mask(u):
        s = 1 << u if isinstance(u, int) else mask(u[0]) | mask(u[1])
        c = full & ~s if s & 1 else s
        if 1 < bin(c).count("1") < m - 1:
            out.add(c)
        return s
    mask(t)
    return frozenset(out)


JOIN = np.array([[0, 0, 0, 0], [0, 1, 3, 1], [0, 3, 2, 2], [0, 1, 2, 3]], dtype=np.int8)
COST = np.zeros((4, 4), dtype=np.int8)
COST[1, 2] = COST[2, 1] = 1


@lru_cache(None)
def states(m):
    """3^m x m array of block messages."""
    g = np.indices((3,) * m).reshape(m, -1).T + 1
    return g.astype(np.int8)


def tree_cost(t, st):
    def rec(u):
        if isinstance(u, int):
            return st[:, u], 0
        (a, ca), (b, cb) = rec(u[0]), rec(u[1])
        return JOIN[a, b], ca + cb + COST[a, b]
    m, c = rec(t)
    return np.asarray(c, dtype=np.int8)


@lru_cache(None)
def XY(p):
    """coefficient lists of X_p, Y_p"""
    if p == 1:
        return (1,), (0,)
    x, y = XY(p - 1)            # w^p = y w + x (w + 2z)
    n = max(len(x) + 1, len(y))
    X = [0] * n
    Y = [0] * n
    for i, v in enumerate(x):
        X[i] += v
        Y[i + 1] += 2 * v
    for i, v in enumerate(y):
        X[i] += v
    while len(X) > 1 and X[-1] == 0 and Y[-1] == 0:
        X.pop(); Y.pop()
    return tuple(X), tuple(Y)


def weights(t, sizes, ks):
    """W[k] = vector over states: number of characters with T-score k in that state."""
    m = len(sizes)
    st = states(m)
    K = max(ks)
    # prod over blocks as polynomials up to degree K
    W = np.zeros((1, K + 1), dtype=np.int64)
    W[0, 0] = 1
    for p in sizes:
        X, Y = XY(p)
        parts = []
        for pol in (X, X, Y):
            N = np.zeros_like(W)
            for i, v in enumerate(pol):
                if v and i <= K:
                    N[:, i:] += v * W[:, :K + 1 - i]
            parts.append(N)
        W = np.stack(parts, 1).reshape(-1, K + 1)
    tc = tree_cost(t, st).astype(int)
    out = {}
    for k in ks:
        idx = k - tc
        v = np.where(idx >= 0, W[np.arange(len(tc)), np.maximum(idx, 0)], 0)
        out[k] = v
    return out, tc


@lru_cache(None)
def cost_matrix(m):
    st = states(m)
    return np.stack([tree_cost(t, st) for t in all_trees(m)])


@lru_cache(None)
def split_index(m):
    return {splits(t, m): i for i, t in enumerate(all_trees(m))}


@lru_cache(None)
def shapes(m):
    """unlabelled unrooted shapes"""
    def canon(u):
        return "o" if isinstance(u, int) else "(" + "".join(sorted((canon(u[0]), canon(u[1])))) + ")"
    seen = {}
    for t in all_trees(m) if m <= 7 else (((a, m - 1), b) for s in shapes(m - 1) for a, b in edge_views(s)):
        key = min("".join(sorted((canon(a), canon(b)))) for a, b in edge_views(t))
        seen.setdefault(key, t)
    return tuple(seen.values())


def excess(t, sizes, ks):
    """dict k -> vector over all trees S on the blocks of sum_{A_k(T)} s - t"""
    M = cost_matrix(len(sizes))
    W, tc = weights(t, sizes, ks)
    return {k: M.astype(np.int64) @ W[k] - int(tc @ W[k]) for k in ks}


def remove(t, i):
    if isinstance(t, int):
        return None if t == i else t
    a, b = remove(t[0], i), remove(t[1], i)
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def attach_next_to(t, i, j):
    """insert leaf i next to leaf j"""
    if isinstance(t, int):
        return (t, i) if t == j else t
    return (attach_next_to(t[0], i, j), attach_next_to(t[1], i, j))


def cherries(t, m):
    return [tuple(b for b in range(m) if s >> b & 1) for s in cherry_masks(t, m)]


def cherry_masks(t, m):
    full = (1 << m) - 1
    r = set()
    for s in splits(t, m):
        for c in (s, full & ~s):
            if bin(c).count("1") == 2:
                r.add(c)
    return r


def neighbours(t, m, kind="spr"):
    """indices of SPR (or NNI) neighbours of t"""
    ix = split_index(m)
    me = splits(t, m)
    out = set()
    for a, b in edge_views(t):
        for prune, rest in ((a, b), (b, a)):
            if isinstance(rest, int):
                continue
            for u, v in edge_views(rest):
                s = splits(((u, prune), v), m)
                if s != me and (kind == "spr" or len(me - s) == 1):
                    out.add(ix[s])
    return out
