"""Exact, independent check of the numbers quoted in BERICHT.md (plain Fitch counts, integers and Fractions only).

Trees are nested pairs with integer leaves. t = l(x,T), s = l(x,S), A(T,S;k,a) = [z^k](1+2z)^a sum_x z^t (s-t).
"""

import itertools
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb

import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def lengths(t, order):
    """Fitch length of every colouring; bit p of the index is the colour of leaf order[p]."""
    pos = {l: p for p, l in enumerate(order)}
    idx = np.arange(1 << len(order))

    def f(u):
        if isinstance(u, int):
            return np.where(idx >> pos[u] & 1, 2, 1).astype(np.int8), np.zeros(len(idx), np.int16)
        (a, c), (b, d) = f(u[0]), f(u[1])
        i = a & b
        return np.where(i > 0, i, a | b), c + d + (i == 0)

    return f(t)[1]


def level_sums(T, S):
    """D_0, D_1, ... : D_k = sum of s - t over all colourings with t = k."""
    order = sorted(leaves(T))
    t, s = lengths(T, order), lengths(S, order)
    return [int((s - t)[t == k].sum()) for k in range(len(order) + 1)]


def value(D, k, a):
    return sum(comb(a, e) * 2**e * D[k - e] for e in range(min(a, k) + 1) if k - e < len(D))


def drop(t, out):
    if isinstance(t, int):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def cherry_gap(T, S, i, j, k, a):
    """Left minus right side of (I) for the cherry {i,j} of T."""
    A = lambda out, k: value(level_sums(drop(T, out), drop(S, out)), k, a)
    parts = A((), k), A((i,), k), A((j,), k), A((i, j), k - 1)
    return parts, parts[0] - Fr(parts[1] + parts[2], 2) - 2 * parts[3]


# ---- quartet bound -------------------------------------------------------------------------------------------------
def neighbours(t):
    """Unrooted tree as adjacency lists; leaves keep their labels, inner nodes are strings."""
    adj, c = {}, itertools.count()

    def f(u):
        if isinstance(u, int):
            adj[u] = []
            return u
        v = f"v{next(c)}"
        adj[v] = []
        for w in map(f, u):
            adj[v].append(w)
            adj[w].append(v)
        return v

    r = f(t)
    x, y = adj.pop(r)
    adj[x][adj[x].index(r)] = y
    adj[y][adj[y].index(r)] = x
    return adj


def harmonic(adj, v, parent):
    """Random leaf behind the edge parent -> v: walk away from the edge, each branching is fair."""
    if isinstance(v, int):
        return {v: Fr(1)}
    out = {}
    for w in adj[v]:
        if w != parent:
            for l, p in harmonic(adj, w, v).items():
                out[l] = out.get(l, 0) + p / 2
    return out


def poly_mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


@lru_cache(None)
def P(m):
    if m <= 2:
        return [1]
    a, b = P(m - 1), [0] + [2 * c for c in P(m - 2)]
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def quartet_split(adj_dist, q):
    a, b, c, d = q
    s = [
        (adj_dist[a][b] + adj_dist[c][d], 1),
        (adj_dist[a][c] + adj_dist[b][d], 2),
        (adj_dist[a][d] + adj_dist[b][c], 3),
    ]
    return min(s)[1]


def distances(adj):
    out = {}
    for l in adj:
        if isinstance(l, int):
            d, todo = {l: 0}, [l]
            for v in todo:
                for w in adj[v]:
                    if w not in d:
                        d[w] = d[v] + 1
                        todo.append(w)
            out[l] = d
    return out


def quartet_bound(T, S, k, a):
    """sum over inner edges e of T of A(T,NNI_e;k,a) * P_e[S resolves a,b,c,d differently]."""
    adj, dS, total = neighbours(T), distances(neighbours(S)), Fr(0)
    for u in adj:
        for v in adj[u]:
            if isinstance(u, int) or isinstance(v, int) or u > v:
                continue
            parts = [harmonic(adj, w, u) for w in adj[u] if w != v] + [harmonic(adj, w, v) for w in adj[v] if w != u]
            g = [0, 2, -2]
            for m in parts:
                g = poly_mul(g, P(len(m)))
            wrong = sum(
                pa * pb * pc * pd
                for (la, pa), (lb, pb), (lc, pc), (ld, pd) in itertools.product(*(m.items() for m in parts))
                if quartet_split(dS, (la, lb, lc, ld)) != 1
            )
            total += value(g, k, a) * wrong
    return total


# ---- sharper bound with constant 1: apply (I) down to quartets, averaging over the cherries of T ---------------------
def recursion_bound(T, S, k, a):
    @lru_cache(None)
    def W(X):
        """Polynomial lower bound obtained for (T|X, S|X)."""
        if len(X) < 4:
            return ()
        out = set(leaves(T)) - X
        t, s = drop(T, out), drop(S, out)
        if len(X) == 4:
            dT, dS, q = distances(neighbours(t)), distances(neighbours(s)), tuple(sorted(X))
            return (0, 4, -4) if quartet_split(dT, q) != quartet_split(dS, q) else ()
        d = distances(neighbours(t))
        ch = [(i, j) for i, j in itertools.combinations(sorted(X), 2) if d[i][j] == 2]
        r = [Fr(0)] * (len(X) + 3)
        for i, j in ch:
            for Y, w, sh in ((X - {i}, Fr(1, 2), 0), (X - {j}, Fr(1, 2), 0), (X - {i, j}, 2, 1)):
                for e, c in enumerate(W(frozenset(Y))):
                    r[e + sh] += w * c / len(ch)
        return tuple(r)

    return value(list(W(frozenset(leaves(T)))), k, a)


if __name__ == "__main__":
    print("1. inequality (I) is false (cherry {i,j} of T, value of T, T-i, T-j at k and of T-ij at k-1, gap)")
    T = ((1, (7, ((8, (((4, 0), 3), ((5, 2), 6))), 9))), (10, 11))
    S = ((1, ((((4, ((((3, (8, 9)), 6), 0), 2)), 5), 11), 10)), 7)
    print("   n=12 k=3 a=0", *cherry_gap(T, S, 10, 11, 3, 0))
    S1 = ((1, (((4, ((((3, (8, 9)), 6), 0), 2)), 5), (11, 10))), 7)
    print("   value of S and of S with 10, 11 joined:", value(level_sums(T, S), 3, 0), value(level_sums(T, S1), 3, 0))
    T = ((7, ((((0, (5, 4)), (((8, 9), 2), 3)), 1), 6)), 10)
    S = ((((((3, 6), 1), 2), 0), 9), (5, ((4, (((10, 7), 11), 12)), 8)))
    print("   n=13 k=4 a=1", *cherry_gap((T, (11, 12)), S, 11, 12, 4, 1))

    print("2. quartet bound: value / bound")
    for T, S, k, a in [
        (
            (14, (4, (8, (((3, (((5, (2, ((1, (12, 10)), 9))), 6), 7)), 11), 13)))),
            ((2, (5, (6, (7, (((13, ((12, (1, 9)), 10)), 11), 3))))), (14, (4, 8))),
            4,
            0,
        ),
        (
            ((6, (2, ((11, ((8, 12), 7)), 4))), ((((9, (10, 5)), 13), 3), 1)),
            ((1, (3, ((12, (11, 7)), 8))), (6, ((((10, (9, 13)), 5), 4), 2))),
            5,
            2,
        ),
        (
            ((3, ((9, ((10, 4), 8)), 11)), (6, (1, (2, (7, 5))))),
            (6, ((9, 11), (3, (10, ((8, (7, (5, (2, 1)))), 4))))),
            3,
            0,
        ),
        (((6, 4), ((1, (((7, 2), 3), 5)), 8)), ((4, ((7, (2, (5, 3))), 6)), (1, 8)), 6, 6),
    ]:
        T, S = (0, T), (0, S)  # the search programs print the trees rooted at leaf 0
        v, b = value(level_sums(T, S), k, a), quartet_bound(T, S, k, a)
        print(f"   n={len(leaves(T))} k={k} a={a}: {v} / {float(b):.4f} = {float(v / b):.5f}")

    print("3. sharper bound with constant 1 is false: value, bound")
    for T, S, k, a in [
        ((((0, 8), (7, 2)), ((1, 6), ((5, 4), 3))), ((3, (4, 5)), (((8, 0), (6, 1)), (2, 7))), 2, 0),
        (
            ((((((((0, 2), (7, 4)), (5, 6)), (11, 1)), (8, 12)), 3), 9), 10),
            (2, (0, (((4, 7), (5, 6)), (((8, 12), (3, (10, 9))), (11, 1))))),
            4,
            1,
        ),
    ]:
        v, b = value(level_sums(T, S), k, a), recursion_bound(T, S, k, a)
        print(f"   n={len(leaves(T))} k={k} a={a}: {v}, {float(b):.5f}")
