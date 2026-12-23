"""Exact tables for pairs of binary trees with n <= 21 leaves (all colourings modulo global flip).

Tree = nested tuples, rooted at the last leaf n-1: the tuple covers leaves 0..n-2.
Colouring x = integer, bit i = colour of leaf i, bit n-1 is always 0.
"""
import random
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def random_tree(n, rng):
    """Uniform random binary tree with leaves 0..n-1 (leaf n-1 is the root leaf)."""
    t = 0
    for i in range(1, n - 1):
        k = rng.randrange(2 * i - 1)

        def ins(u):
            nonlocal k
            if k == 0:
                k -= 1
                return (u, i)
            k -= 1
            if isinstance(u, int):
                return u
            a = ins(u[0]) if k >= 0 else u[0]
            b = ins(u[1]) if k >= 0 else u[1]
            return (a, b)
        t = ins(t)
    return t


def relabel(t, p):
    return p[t] if isinstance(t, int) else (relabel(t[0], p), relabel(t[1], p))


def nnis(t):
    """All rooted-form neighbours by one nearest neighbour interchange."""
    if isinstance(t, int):
        return []
    a, b = t
    out = [(x, b) for x in nnis(a)] + [(a, x) for x in nnis(b)]
    if not isinstance(a, int):
        out += [((a[0], b), a[1]), ((a[1], b), a[0])]
    if not isinstance(b, int):
        out += [((b[0], a), b[1]), ((b[1], a), b[0])]
    return out


def splits(t, n):
    full = (1 << n) - 1
    out = set()

    def go(u):
        m = 1 << u if isinstance(u, int) else go(u[0]) | go(u[1])
        out.add(m)
        return m
    go(t)
    return frozenset(m if not m >> (n - 1) & 1 else full ^ m for m in out)


class Tree:
    """Directed edge messages of the Fitch algorithm for all colourings at once.

    state 1 = {0}, 2 = {1}, 3 = {0,1}. Directed edges: 'down' message of a node = clade below it,
    'up' message = everything else. union[d] marks where the message of d arises from a union.
    """

    def __init__(self, t, n):
        self.n, N = n, 1 << (n - 1)
        self.t = t
        x = np.arange(N, dtype=np.uint32)
        self.x = x
        self.full = (1 << n) - 1
        self.mask, self.msg, self.un, self.kids, self.cost = [], [], [], [], []

        def add(mask, msg, un, kids, cost):
            self.mask.append(mask); self.msg.append(msg); self.un.append(un)
            self.kids.append(kids); self.cost.append(cost)
            return len(self.mask) - 1

        def leaf(i):
            return add(1 << i, (1 + ((x >> i) & 1)).astype(np.uint8), None, (), np.zeros(N, np.uint8))

        def join(a, b):
            i = self.msg[a] & self.msg[b]
            u = i == 0
            return add(self.mask[a] | self.mask[b], np.where(u, 3, i).astype(np.uint8), u, (a, b),
                       self.cost[a] + self.cost[b] + u)
        self.edges = []  # pairs (down id, up id)

        def down(u):
            if isinstance(u, int):
                return (leaf(u), None, None)
            a, b = down(u[0]), down(u[1])
            return (join(a[0], b[0]), a, b)

        def up(node, upid):
            self.edges.append((node[0], upid))
            if node[1] is not None:
                a, b = node[1], node[2]
                up(a, join(upid, b[0]))
                up(b, join(upid, a[0]))
        r = down(t)
        up(r, leaf(n - 1))
        d, u = self.edges[0]
        self.len = (self.cost[d] + self.cost[u] + ((self.msg[d] & self.msg[u]) == 0)).astype(np.int16)

    def flip(self, mask):
        """x -> x xor mask, normalised so that bit n-1 is 0."""
        if mask >> (self.n - 1) & 1:
            mask ^= self.full
        return self.x ^ np.uint32(mask)

    def inside(self, d):
        """Directed edges of the rooted subtree behind d that come from a join, d included."""
        out = [d] if self.kids[d] else []
        for c in self.kids[d]:
            out += self.inside(c)
        return out

    def orbit_mean(self, e, f):
        """Mean of f over the Fitch orbit when T is rooted on edge e."""
        d, u = self.edges[e]
        f = f.astype(np.float64)   # means of integers over 2^j points, j <= 10: exact in double
        for v in self.inside(d) + self.inside(u):
            f = np.where(self.un[v], (f + f[self.flip(self.mask[v])]) / 2, f)
        return f
