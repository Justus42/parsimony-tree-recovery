"""Exact check of the table in section 6 of ordnung-eins/BEWEIS.md (pull request 130), own method.

A split with t(x) = k is the sum of k edges of T and of no fewer, so all splits with t <= 4 are found as sums of at
most four edge splits.  Lengths in S come from Fitch's rule on arrays.  Order j of F needs D_1..D_{j+1}.
usage: table.py n [n ...]
"""
import sys
from fractions import Fraction
from itertools import combinations
from math import comb

import numpy as np

# pair with 26 leaves as printed in ordnung-eins/higher_orders.py
T26 = (23, (((((((((((((((((((((0, 24), 4), 7), 15), 8), 13), 3), 6), 14), 12), 18), 9), 5), 16), 10), 22), 17), 20), 19), 2),
            (((1, 25), 11), 21)))
S26 = (23, ((((15, (((3, (6, (14, (12, ((9, (5, (((22, (17, (20, 19))), 10), 16))), 18))))), 13), 8)), 7),
             ((((0, 24), (1, 25)), 4), (21, 11))), 2))


def graph(t):
    adj = {}
    def go(t):
        v = t if isinstance(t, int) else ("i", len(adj))
        adj[v] = set()
        if not isinstance(t, int):
            for u in map(go, t):
                adj[v].add(u), adj[u].add(v)
        return v
    a, b = go(t[0]), go(t[1])
    adj[a].add(b), adj[b].add(a)
    return adj


def lengthen(adj, new):
    """New leaves on the edge between the neighbours of leaves 22 and 17, the first one next to 22."""
    (a,), (b,) = adj[22], adj[17]
    assert b in adj[a]
    for y in new:
        w = ("new", y)
        adj[a].remove(b), adj[b].remove(a)
        adj[w], adj[y] = {a, b, y}, {w}
        adj[a].add(w), adj[b].add(w)
        a = w


def drop(adj, y):
    adj = {v: set(us) for v, us in adj.items()}
    (p,) = adj.pop(y)
    a, b = adj.pop(p) - {y}
    adj[a].remove(p), adj[b].remove(p)
    adj[a].add(b), adj[b].add(a)
    return adj


def postorder(adj, root):
    out, stack = [], [(next(iter(adj[root])), root)]
    while stack:
        v, p = stack.pop()
        kids = [u for u in adj[v] if u != p]
        out.append((v, kids))
        stack += [(u, v) for u in kids]
    return out[::-1]


def splits(adj, bit, root):
    m = {}
    for v, kids in postorder(adj, root):
        m[v] = m[kids[0]] | m[kids[1]] if kids else 1 << bit[v]
    return sorted(m.values())


def lengths(adj, bit, root, x):
    f, c = {}, np.zeros(len(x), np.uint8)
    for v, kids in postorder(adj, root):
        if not kids:
            f[v] = np.where(x >> np.uint64(bit[v]) & np.uint64(1), np.uint8(2), np.uint8(1))
        else:
            a, b = f.pop(kids[0]), f.pop(kids[1])
            i = a & b
            c += i == 0
            f[v] = np.where(i == 0, a | b, i)
            last = v
    return c + ((f[last] & 1) == 0)        # the root leaf has colour 0


def D(T, S):
    leaves = sorted(v for v in T if isinstance(v, int))
    assert leaves == sorted(v for v in S if isinstance(v, int))
    n, root = len(leaves), 23
    bit = {y: i for i, y in enumerate([y for y in leaves if y != root])}
    e = np.array(splits(T, bit, root), np.uint64)
    assert len(e) == 2 * n - 3
    pairs = np.array(list(combinations(range(len(e)), 2)))
    two = e[pairs[:, 0]] ^ e[pairs[:, 1]]
    three = np.concatenate([two[pairs[:, 0] > i] ^ e[i] for i in range(len(e))])
    four = np.concatenate([two[pairs[:, 0] > j] ^ x for (i, j), x in zip(pairs, two)])
    old, out = np.zeros(1, np.uint64), [0]
    for k, x in enumerate((e, two, three, four), 1):
        x = np.setdiff1d(x, old)
        assert len(x) == Fraction(2 * n - 3 * k, k) * comb(n - k - 1, k - 1) * 2 ** (k - 1)   # known count
        assert (lengths(T, bit, root, x) == k).all()
        out.append(int(lengths(S, bit, root, x).astype(np.int64).sum()) - k * len(x))
        old = np.union1d(old, x)
    return n, out


def mul(a, b):
    return [sum((a[i] * b[k - i] for i in range(k + 1)), Fraction(0)) for k in range(4)]


def F(T, S):
    """Orders 0..3 of F = R u^(8-n), series u by iterating u = (1 + 2 w u^3) / u."""
    n, d = D(T, S)
    one = [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]
    def inv(a):
        b = []
        for k in range(4):
            b.append((one[k] - sum(a[i] * b[k - i] for i in range(1, k + 1))) / a[0])
        return b
    u = one
    for _ in range(12):                    # Newton for u^2 = 1 + 2 w u^3, gains at least one order per step
        rhs = [one[k] + (2 * mul(u, mul(u, u))[k - 1] if k else 0) for k in range(4)]
        q = mul(rhs, inv(u))
        u = [(a + b) / 2 for a, b in zip(u, q)]
    assert mul(u, u) == [one[k] + (2 * mul(u, mul(u, u))[k - 1] if k else 0) for k in range(4)] and u[1] == 1
    R = [Fraction(sum(d[1:k + 2])) for k in range(4)]
    z = [Fraction(0)] + mul(u, mul(u, u))[:3]
    val, p = [Fraction(0)] * 4, one
    for r in R:
        val, p = [a + r * b for a, b in zip(val, p)], mul(p, z)
    w = inv(u) if n > 8 else u
    for _ in range(abs(8 - n)):
        val = mul(val, w)
    return val


for n in map(int, sys.argv[1:]):
    T, S = graph(T26), graph(S26)
    lengthen(T, range(26, n)), lengthen(S, range(26, n))
    f = F(T, S)
    line = f"n = {n}: F = {[str(x) for x in f]}"
    for i, j in ((0, 24), (1, 25)):
        g = F(drop(drop(T, i), j), drop(drop(S, i), j))
        line += f"  gain {{{i},{j}}}: {[str(a - b) for a, b in zip(f, g)]}"
    print(line, flush=True)
