"""Exact integer model for BEWEIS.md: pairs of trees built along a path from links.

A link carries w common blocks and two ports (left, right). In T it is a binary tree T_j on
{left port, blocks}, rooted at the right port, in S it is another such tree S_j. w = 1 is an
unchanged block, w = 2, 3 are rebuilt links (T_j != S_j).

Messages: +1, -1, 0 (0 = both colours equally good). For a rooted pair with n leaves the state is
  p[c]  = number of characters in class c,      A[c] = sum of theta over them, theta = 3 t - n,
where c is the class of (T-message, S-message) up to a global colour swap:
  0: (1,1)  1: (1,-1)  2: (1,0)  3: (0,1)  4: (0,0).
All numbers are integers; dividing by 2^n gives averages.
"""
import itertools
import numpy as np

MSG = (1, -1, 0)
PAIRS = [(u, v) for u in MSG for v in MSG]
REP = [(1, 1), (1, -1), (1, 0), (0, 1), (0, 0)]


def join(p, q):
    return (0, 1) if p * q == -1 else ((p or q), 0)


def cls(u, v):
    if u == -1 or (u == 0 and v == -1):
        u, v = -u, -v
    return REP.index((u, v))


def block(d):
    """list over messages of (count, sum theta, sum theta^2) for a block with d leaves"""
    dist = {(1, 0): 1, (-1, 0): 1}
    for _ in range(d - 1):
        new = {}
        for (m, t), c in dist.items():
            for x in (1, -1):
                k, e = join(m, x)
                new[(k, t + e)] = new.get((k, t + e), 0) + c
        dist = new
    out = []
    for m in MSG:
        th = [(3 * t - d, c) for (k, t), c in dist.items() if k == m]
        out.append(tuple(sum(c * h**i for h, c in th) for i in range(3)))
    return out


def trees(labels):
    """all rooted binary trees on the labels, as nested pairs"""
    if len(labels) == 1:
        return [labels[0]]
    out, first, rest = [], labels[0], labels[1:]
    for r in range(len(rest)):
        for side in itertools.combinations(rest, r):
            other = [x for x in rest if x not in side]
            for a in trees([first] + list(side)):
                for b in trees(other):
                    out.append((a, b))
    return out


def evaluate(tree, msgs):
    if isinstance(tree, int):
        return msgs[tree], 0
    a, c = evaluate(tree[0], msgs)
    b, d = evaluate(tree[1], msgs)
    u, e = join(a, b)
    return u, c + d + e


class Link:
    """all block sizes `sizes` for one pair of trees; label 0 is the left port"""

    tables = {}

    def __init__(self, tree_t, tree_s, sizes):
        self.tree_t, self.tree_s, self.sizes = tree_t, tree_s, tuple(sizes)
        self.n = sum(sizes)
        self.combos = []
        bl = [block(d) for d in sizes]
        for idx in itertools.product(range(3), repeat=len(sizes)):
            m = [1, 0, 0]
            for b, i in zip(bl, idx):
                x = b[i]
                m = [m[0] * x[0], m[1] * x[0] + m[0] * x[1], m[2] * x[0] + 2 * m[1] * x[1] + m[0] * x[2]]
            if any(m):
                self.combos.append((tuple(MSG[i] for i in idx), m))

    def _out(self, tree, port, ms):
        key = (tree, port, ms)
        if key not in Link.tables:
            Link.tables[key] = evaluate(tree, (port,) + ms)
        return Link.tables[key]

    def matrix(self):
        """10 x 10 integer matrix acting on (p, A); the class weights use one representative"""
        M = np.zeros((10, 10), dtype=np.int64)
        for c, (u, v) in enumerate(REP):
            for ms, m in self.combos:
                x, e = self._out(self.tree_t, u, ms)
                y, _ = self._out(self.tree_s, v, ms)
                k = cls(x, y)
                M[k, c] += m[0]
                M[5 + k, 5 + c] += m[0]
                M[5 + k, c] += m[1] + 3 * e * m[0]
        return M

    def moments(self, right):
        """integer rows (r0, r1, r2) with sum theta^i W_j = r_i . (p, A), where
        W_j = l(S_j) - l(T_j) with the S-message at the left port, and the right port carries an
        unchanged block with `right` leaves. The left second moment has coefficient r0[:5] = 0."""
        rows = np.zeros((3, 10), dtype=np.int64)
        rb = block(right)
        for c, (u, v) in enumerate(REP):
            for ms, m in self.combos:
                xs, es = self._out(self.tree_s, v, ms)
                xt, et = self._out(self.tree_t, v, ms)
                xu, eu = self._out(self.tree_t, u, ms)
                for i, r in enumerate(MSG):
                    b = rb[i]
                    w = es + join(xs, r)[1] - et - join(xt, r)[1]
                    if w == 0 or not any(b):
                        continue
                    s = 3 * (eu + join(xu, r)[1])
                    k0 = m[0] * b[0]
                    k1 = m[1] * b[0] + m[0] * b[1]
                    k2 = m[2] * b[0] + 2 * m[1] * b[1] + m[0] * b[2]
                    k2, k1 = k2 + 2 * s * k1 + s * s * k0, k1 + s * k0
                    rows[0, c] += w * k0
                    rows[1, c] += w * k1
                    rows[1, 5 + c] += w * k0
                    rows[2, c] += w * k2
                    rows[2, 5 + c] += 2 * w * k1
        assert not rows[0].any(), "left second moment does not cancel"
        return rows


def start(d):
    b = block(d)
    x = np.zeros(10, dtype=np.int64)
    x[0], x[4] = b[0][0] + b[1][0], b[2][0]
    x[5], x[9] = b[0][1] + b[1][1], b[2][1]
    return x


def all_links():
    """w = 1, 2, 3 with all trees and all block sizes in {1, 2, 3}"""
    one = [Link(trees([0, 1])[0], trees([0, 1])[0], (d,)) for d in (1, 2, 3)]
    built = []
    for w in (2, 3):
        tr = trees(list(range(w + 1)))
        for sizes in itertools.product((1, 2, 3), repeat=w):
            for a in tr:
                for b in tr:
                    if a != b:
                        built.append(Link(a, b, sizes))
    return one, built
