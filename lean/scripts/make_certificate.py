"""Find a certificate for `Parsimony.check` (Parsimony/StartTable.lean) and print a Lean file.

usage: make_certificate.py M [--info]      M = number of common subtrees

All pairs of trees with M leaves are treated at once, as in the checker: an integer holds one field of W bits for each
pair.  Nothing here has to be trusted: the kernel evaluates `check` with the certificate that this script prints.
"""
import itertools
import sys
from functools import lru_cache
from math import comb, perm

W = 512                                   # field width of the search, more than enough
RMAX = 5                                  # largest r that is tried


# ---------- the pairs of trees, as in the Lean lists `ordered`, `allTrees` and `pairs` ----------
def ordered(s, n):
    if n == 1:
        return [s]
    return [(a, b) for x in range(n // 2) for a in ordered(s, x + 1) for b in ordered(s + x + 1, n - x - 1)]


def splits(L):
    if not L:
        return [((), ())]
    return [q for p in splits(L[1:]) for q in (((L[0],) + p[0], p[1]), (p[0], (L[0],) + p[1]))]


def all_trees(L):
    if len(L) == 1:
        return [L[0]]
    return [(a, b) for p in splits(L[1:]) if p[1] for a in all_trees((L[0],) + p[0]) for b in all_trees(p[1])]


def same(a, b):
    if isinstance(a, int) or isinstance(b, int):
        return a == b
    return same(a[0], b[0]) and same(a[1], b[1]) or same(a[0], b[1]) and same(a[1], b[0])


def pairs(m):
    return [((1, a), b) for a in ordered(2, m - 2) for b in all_trees(tuple(range(1, m))) if not same((1, a), b)]


def cost(e, msg):
    def rec(u):
        if isinstance(u, int):
            return msg[u], 0
        (a, x), (b, y) = rec(u[0]), rec(u[1])
        return (0, x + y + 1) if a and b and a != b else (a or b, x + y)
    a, x = rec(e)
    return x + (1 if a and msg[0] and a != msg[0] else 0)


# ---------- polynomials: lists of packed integers; tables: lists, the first size is the highest bit of the index ----------
def add(a, b, c=1, s=0):
    r = a + [0] * max(0, len(b) + s - len(a))
    for i, x in enumerate(b):
        r[i + s] += c * x
    return r


def tadd(F, G, c=1, s=0):
    return [add(x, y, c, s) for x, y in zip(F, G)]


def halves(F):
    return F[:len(F) // 2], F[len(F) // 2:]


def sequence(a, b, n):
    out = [a, b]
    while len(out) < n:
        out.append(tadd(out[-1], out[-2], 2, 1))
    return out


def start(ps, m):
    def total(f, prefix):
        if f == 0:
            r = []
            for j, (T, S) in enumerate(ps):
                a, b = cost(T, prefix), cost(S, prefix)
                if a != b:
                    r = add(r, [(b - a) << (W * j)], 1, a)
            return [r]
        x = tadd(total(f - 1, prefix + (1,)), total(f - 1, prefix + (2,)))
        return x + tadd(x, total(f - 1, prefix + (0,)), 2, 1)
    F = total(m, ())
    for p in F:
        while p and p[-1] == 0:
            p.pop()
    return F


# ---------- one size: the rows of Parsimony/Rows.lean ----------
def cx(t, j):
    return 2 ** j * comb(t - 1 - j, j) if t >= 1 and 0 <= j < t else 0


def cy(t, j):
    return int(j == 0) if t == 0 else 2 * cx(t - 1, j - 1) if j >= 1 else 0


def asc(n, k):
    return perm(n + k - 1, k)


@lru_cache(None)
def rows(N, I):
    small = [(0, k) for k in range(N // 3)] + [(1, k) for k in range((N + 1) // 3)]
    small += [(3 * k + 3 - N, k) for k in range((N + 1) // 3, N)]
    out = [([cy(t, k - i) for i in range(I)] + [cx(t, k - i) for i in range(I)], int(k > 0)) for t, k in small]
    tail = []
    for s in range(2 * I + 2):
        y = [2 ** (I - i) * asc(N + 3 + 2 * s, i) * perm(N + s, i + 1) * asc(s + 4 + 2 * i, 2 * (I - i)) for i in range(I)]
        x = [2 ** (I - i) * asc(N + 3 + 2 * s, i) * perm(N + s, i) * asc(s + 3 + 2 * i, 2 * (I - i) + 1) for i in range(I)]
        tail.append(y + x)
    q = 0
    while tail:
        out.append((tail[0], int(q == 0)))
        q += 1
        tail = [[v - u for u, v in zip(a, b)] for a, b in zip(tail, tail[1:])]
    return out, max(sum(r) for r, _ in out)


class Search:
    def __init__(self, m):
        self.m, self.ps = m, pairs(m)
        self.J = len(self.ps)
        self.H = sum(1 << (W * j + W - 1) for j in range(self.J))
        self.O = sum(1 << (W * j) for j in range(self.J))
        self.bits = self.D = 0
        self.leaves = []

    def leaf(self, f0, f1, N, d, b):
        I = max(d + 1, 1)
        if I > N:
            return None
        rs, S = rows(N, I)
        v = f0 + [0] * (I - len(f0)) + f1 + [0] * (I - len(f1))
        for r, strict in rs:
            x = sum(p * q for p, q in zip(r, v) if p) - strict * self.O
            if (x + self.H) & self.H != self.H or (x + self.H) >> (W * self.J):
                return None
        return 300 + 2 * I * len(rs), ("leaf", N, I, (b * S + 1).bit_length())

    def claim(self, F, f, N, d, b):
        """The cheapest certificate found, as (cost, certificate), or None."""
        if f == 1:
            return self.leaf(F[0], F[1], N, d, b)
        a, b1 = halves(F)
        a0, a1 = halves(a)
        c0, c1 = halves(b1)
        starts = ((a, b1), (a0 + c0, a1 + c1))
        lists = [sequence(x, y, 2 * RMAX) for x, y in starts]
        ds, bs = [d, d], [b, b]
        for e in range(2, 2 * RMAX):
            ds.append(ds[-2] + 1)
            bs.append(bs[-1] + 2 * bs[-2])
        best, slices, cost_slices = None, ([], []), 0
        for r in range(1, RMAX + 1):
            for e in (2 * r - 2, 2 * r - 1):
                for i in (0, 1):
                    c = self.claim(lists[i][e], f - 1, N + e, ds[e], bs[e])
                    if c is None:
                        return best
                    cost_slices += c[0]
                    slices[i].append(c[1])
            if best and cost_slices >= best[0]:
                break
            p = sequence(a, b1, 2 * r + 1)[2 * r]
            q = sequence(*halves(p), 2 * r + 2)
            G = tadd(q[2 * r], a0, -4 ** r, 2 * r) + tadd(q[2 * r + 1], a1, -4 ** r, 2 * r)
            g = self.claim(G, f - 1, N + 4 * r, d + 2 * r, b * 2 ** (4 * r + 2))
            if g and (best is None or cost_slices + g[0] < best[0]):
                best = cost_slices + g[0], ("step", r, g[1], list(slices[0]), list(slices[1]))
            if best:
                break
        return best

    def run(self):
        F = start(self.ps, self.m)
        self.d = max(len(p) for p in F) - 1
        c = self.claim(F, self.m, self.m, self.d, self.m * 4 ** self.m)
        assert c, "no certificate found"
        return c[1]


def leaves(c):
    if c[0] == "leaf":
        yield c
    else:
        yield from leaves(c[2])
        for x in c[3] + c[4]:
            yield from leaves(x)


def lean(c):
    if c[0] == "leaf":
        return ".leaf %d %d" % c[1:3]

    def lst(cs):
        return "(.cons (%s) %s)" % (lean(cs[0]), lst(cs[1:])) if cs else ".nil"
    return ".step %d (%s) %s %s" % (c[1], lean(c[2]), lst(c[3]), lst(c[4]))


if __name__ == "__main__":
    m = int(sys.argv[1])
    s = Search(m)
    c = s.run()
    L = list(leaves(c))
    D = max(max(x[2] for x in L), 2 * m + 1)
    w = max(x[3] for x in L)
    info = dict(pairs=s.J, d=s.d, D=D, w=w, leaves=len(L), tables=len({x[1:3] for x in L}))
    if "--info" in sys.argv:
        print(info)
        sys.exit()
    print(info, file=sys.stderr)
    print(lean(c))
