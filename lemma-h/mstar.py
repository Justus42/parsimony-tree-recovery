"""Counterexamples to conjecture M* of versuche/rand-3k3.md, exact, and self-tests of the formulas in versuche/m-stern.md.

usage: python3 mstar.py        everything, about 10 s
       python3 mstar.py big    one more line in part 4, about 1 min

excess(T, S) = H'(1)/H(1) - (n - 5)/3, with t = l(x, T), s = l(x, S), W = s - t, tau = t - E t, sigma = s - E s.
Two methods: `Pair` carries joint messages of T and S and moments of (W, t) from the leaves upwards;
`brute` runs Sankoff's algorithm on every character and knows nothing about messages.
"""
import random
import sys
from fractions import Fraction as Fr

import numpy as np


def half(d):
    return Fr(-1, 2) ** d


# ---- method 1: moments of (w, t) for each pair of messages ----
# state: {(message in T, message in S): [E 1, w, w^2, w^3, t, wt, w^2 t]}, uniform characters, normalised to total mass 1

def times(p, q):
    return [p[0] * q[0], p[1] * q[0] + p[0] * q[1], p[2] * q[0] + 2 * p[1] * q[1] + p[0] * q[2],
            p[3] * q[0] + 3 * p[2] * q[1] + 3 * p[1] * q[2] + p[0] * q[3], p[4] * q[0] + p[0] * q[4],
            p[5] * q[0] + p[1] * q[4] + p[4] * q[1] + p[0] * q[5],
            p[6] * q[0] + 2 * p[5] * q[1] + p[4] * q[2] + p[2] * q[4] + 2 * p[1] * q[5] + p[0] * q[6]]


def shift(v, i, k):
    """t grows by i, w grows by k"""
    m, w, w2, w3 = v[:4]
    t, wt, w2t = v[4] + i * m, v[5] + i * w, v[6] + i * w2
    return [m, w + k * m, w2 + 2 * k * w + k * k * m, w3 + 3 * k * w2 + 3 * k * k * w + k ** 3 * m, t, wt + k * t, w2t + 2 * k * wt + k * k * t]


def meet(a, b):
    return ((a + b > 0) - (a + b < 0), int(a * b < 0))


def add(R, key, v):
    R[key] = [x + y for x, y in zip(R[key], v)] if key in R else v


class Pair:
    """two rooted trees on the same n leaves"""

    def __init__(self, n, st):
        self.n, self.st = n, st

    def __mul__(self, other):
        """hang both pairs below a common root"""
        R = {}
        for (a, b), p in self.st.items():
            for (c, d), q in other.st.items():
                (x, i), (y, j) = meet(a, c), meet(b, d)
                add(R, (x, y), shift(times(p, q), i, j - i))
        return Pair(self.n + other.n, R)


LEAF = Pair(1, {(1, 1): [Fr(1, 2)] + [Fr(0)] * 6, (-1, -1): [Fr(1, 2)] + [Fr(0)] * 6})
CHERRY = LEAF * LEAF


def rearranged(T, S, blocks):
    """T, S: nested pairs over block numbers; every block is a common subtree"""
    def run(t, u):
        if isinstance(t, int):
            return u[t], 0
        (a, x), (b, y) = run(t[0], u), run(t[1], u)
        c, i = meet(a, b)
        return c, x + y + i
    R = {}

    def rec(i, u, v):
        if i == len(blocks):
            (a, x), (b, y) = run(T, u), run(S, u)
            add(R, (a, b), shift(v, x, y - x))
            return
        for (a, _), p in blocks[i].st.items():
            rec(i + 1, u + [a], times(v, p))
    rec(0, [], [Fr(1)] + [Fr(0)] * 6)
    return Pair(sum(b.n for b in blocks), R)


def excess(A, B):
    """excess of the unrooted pair in which an edge joins the roots of A and B"""
    P = A * B
    m = [sum(v[i] for v in P.st.values()) for i in range(7)]
    assert m[0] == 1 and m[1] == 0
    return m[6] / m[2] + m[3] / (3 * m[2]) - Fr(1, 2) - Fr(P.n - 5, 3)


# ---- neighbours: closed formula ----

def mean_X(d):
    return Fr(d, 3) * (1 - 2 * half(d)) / (1 - half(d)) - Fr(4, 9)


def neighbour_minimum(n):
    return min(1 + mean_X(a) + mean_X(b) + mean_X(c) + mean_X(n - a - b - c) - Fr(n - 5, 3)
               for a in range(1, n) for b in range(a, n) for c in range(b, n) if n - a - b - c >= c)


# ---- method 2: every character ----

def lengths(tree, n):
    x = np.arange(1 << n, dtype=np.int64)

    def rec(t):
        if isinstance(t, int):
            b = x >> t & 1
            return np.where(b == 0, 0, 99), np.where(b == 1, 0, 99)
        (a0, a1), (b0, b1) = rec(t[0]), rec(t[1])
        return np.minimum(a0, a1 + 1) + np.minimum(b0, b1 + 1), np.minimum(a1, a0 + 1) + np.minimum(b1, b0 + 1)
    return np.minimum(*rec(tree))


def brute(T, S, n):
    t, s = lengths(T, n), lengths(S, n)
    h, c = [], 0
    for j in range(int(t.max()) + 1):
        c += int((s - t)[t == j].sum())
        h.append(c)
    assert c == 0
    while h[-1] == 0:
        h.pop()
    return h, Fr(sum(j * v for j, v in enumerate(h)), sum(h)) - Fr(n - 5, 3)


# ---- the edge n = 3k + 3: only sum of z^t and of w z^t are needed, polynomials as big integers (Kronecker substitution) ----

def edge_ratio(blocks_T, blocks_S, sizes, n, power):
    """h_k / h_(k-1) at n = 3k + 3, exact, for the pair g doubled until it has n leaves (power = False: g joined with one block)"""
    B = 2 * n + 40                                      # bits per coefficient, signed values are kept as differences
    z = 1 << B

    def block(d):
        x0, x1 = 0, 1                                   # X_0, X_1
        for _ in range(d - 1):
            x0, x1 = x1, x1 + 2 * z * x0
        return {1: x1, -1: x1, 0: 2 * z * x0}

    def run(t, u):
        if isinstance(t, int):
            return u[t], 0
        (a, x), (b, y) = run(t[0], u), run(t[1], u)
        c, i = meet(a, b)
        return c, x + y + i
    A = {}                                              # (uT, uS): [sum z^t, sum over w > 0 of w z^t, the same for w < 0]

    def put(R, key, m, p, q):
        v = R.setdefault(key, [0, 0, 0])
        v[0] += m
        v[1] += p
        v[2] += q

    def rec(i, u, m):
        if i == len(sizes):
            (a, x), (b, y) = run(blocks_T, u), run(blocks_S, u)
            m <<= B * x
            put(A, (a, b), m, m * max(y - x, 0), m * max(x - y, 0))
            return
        for a, v in block(sizes[i]).items():
            if v:
                rec(i + 1, u + [a], m * v)
    rec(0, [], 1)

    def join(P, Q):
        R = {}
        for (a, b), p in P.items():
            for (c, d), q in Q.items():
                (x, i), (y, j) = meet(a, c), meet(b, d)
                m = p[0] * q[0]
                put(R, (x, y), m << B * i, (p[1] * q[0] + p[0] * q[1] + m * max(j - i, 0)) << B * i, (p[2] * q[0] + p[0] * q[2] + m * max(i - j, 0)) << B * i)
        return R
    size = sum(sizes)
    if power:
        while 2 * size < n:
            A, size = join(A, A), 2 * size
        assert 2 * size == n
        A = join(A, A)
    else:
        A = join(A, {(a, a): [v, 0, 0] for a, v in block(n - size).items()})
    plus, minus = sum(v[1] for v in A.values()), sum(v[2] for v in A.values())
    k, h, hs = (n - 3) // 3, 0, []
    for j in range(k + 1):
        h += (plus >> B * j & z - 1) - (minus >> B * j & z - 1)
        hs.append(h)
    return Fr(hs[k], hs[k - 1])


# ---- the examples ----

def main():
    end = rearranged(((0, 1), 2), ((0, 2), 1), [CHERRY] * 3)
    A = end
    for _ in range(4):
        A = A * LEAF
    a, b, c, d, e, f = (0, 1), (2, 3), (4, 5), (10, 11), (12, 13), (14, 15)

    def tree(x, y):
        for i in (6, 7, 8, 9):
            x = (x, i)
        return (x, y)
    h, q = brute(tree(((a, b), c), ((d, e), f)), tree(((a, c), b), ((d, f), e)), 16)
    assert q == excess(A, end)
    print("1. n = 16: H =", h)
    print("   excess %s = %.6f, smallest value of neighbours %s = %.6f, M* fails: %s" % (q, q, neighbour_minimum(16), neighbour_minimum(16), q < neighbour_minimum(16)))
    assert q < neighbour_minimum(16)

    print("2. a swap at both ends of a caterpillar with L cherries in between: excess minus smallest neighbour value")
    A, row = end, []
    for L in range(1, 14):
        A = A * CHERRY
        row.append("%d: %+.6f" % (A.n + 6, excess(A, end) - neighbour_minimum(A.n + 6)))
    print("   " + ", ".join(row))

    print("3. balanced: a swap at every end, doubled again and again (exact up to n = 3072, then floating point)")
    for name, g in (("((c,c),c) -> ((c,c'),c)", end), ("(c,(c,(c,c))) -> (c,((c,c),c))", rearranged((0, (1, (2, 3))), (0, ((1, 2), 3)), [CHERRY] * 4))):
        A, row, floating = g, [], False
        while A.n < 10 ** 6:
            if not floating and A.n > 1536:
                floating = True                       # centre t so that no digits are lost
                A.st = {k: [float(x) for x in shift(v, -Fr(A.n, 3), 0)] for k, v in A.st.items()}
            if floating:
                P = A * A
                m = [sum(v[i] for v in P.st.values()) for i in range(7)]
                row.append("%d: %.6f" % (P.n, m[6] / m[2] + m[3] / (3 * m[2]) - .5 + 5 / 3))
                A = P
            else:
                row.append("%d: %.6f" % (2 * A.n, excess(A, A)))
                A = A * A
        print("   %s: %s" % (name, ", ".join(row)))

    print("4. h_k / h_(k-1) - 1 at the edge n = 3k + 3, times n: neighbour (2,2,2,n-6) and the balanced pair of swaps ((c,c),c)")
    for n in (48, 192, 384, 768) + ((1536,) if sys.argv[1:] == ["big"] else ()):
        r = [edge_ratio(((0, 1), 2), ((0, 2), 1), [2, 2, 2], n, p) for p in (False, True)]
        assert min(r) > 1
        print("   n = %4d, k = %3d: %.6f  %.6f" % (n, (n - 3) // 3, float((r[0] - 1) * n), float((r[1] - 1) * n)))

    # self-tests of the identities in m-stern.md
    rng = random.Random(1)

    def rand_tree(n):
        L = list(range(n))
        rng.shuffle(L)
        while len(L) > 1:
            i, j = sorted(rng.sample(range(len(L)), 2))
            y = L.pop(j)
            L[i] = (L[i], y)
        return L[0]
    tests = 0
    while tests < 60:
        n = rng.randrange(5, 11)
        T, S = rand_tree(n), rand_tree(n)
        t, s = lengths(T, n), lengths(S, n)
        if (t == s).all():
            continue
        x = np.arange(1 << n)

        def msg(tr):
            if isinstance(tr, int):
                return 1 - 2 * (x >> tr & 1), 0
            (u, p), (v, r) = msg(tr[0]), msg(tr[1])
            return np.sign(u + v), p + r + u * v
        u, total = msg(T)
        assert (3 * t == n - abs(u) - total).all()                                              # (1)
        N, mu = 1 << n, Fr(n, 3) - Fr(2, 9) * (1 - half(n))
        assert Fr(int(t.sum()), N) == mu
        W2 = Fr(int(((s - t) ** 2).sum()), N)
        e = sum(Fr(int((t - s)[t == j].sum()), N) * (j - mu) ** 2 for j in range(n))
        assert brute(T, S, n)[1] == Fr(17, 18) + Fr(2, 9) * half(n) + e / W2                    # (2)
        tests += 1
    print("5. identities (1) and (2): %d random pairs, all exact" % tests)


if __name__ == "__main__":
    main()
