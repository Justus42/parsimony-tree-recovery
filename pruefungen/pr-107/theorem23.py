"""Theorem 2 (value at u = sqrt 3) and theorem 3 (bilinear state), by direct counting of all characters.  Exact integers.

Usage: python3 theorem23.py
"""
import random
from fractions import Fraction as Fr
import numpy as np
from trees import all_trees, length_and_message, patterns, random_tree, shift

rng = random.Random(23)


class Half:
    def __init__(self, T, S, n):
        self.T, self.S, self.n = T, S, n
        col = patterns(n)
        (self.t, self.u), (self.s, self.v) = length_and_message(T, col), length_and_message(S, col)
        self.D = Fr(int(((self.v - self.u) ** 2).sum()), 2 ** n)
        self.Q = Fr(int(((self.v ** 2 - self.u ** 2) ** 2).sum()), 2 ** n)
        self.p = Fr(int((self.u != 0).sum()), 2 ** n)
        assert self.p == Fr(2, 3) * (1 - Fr(-1, 2) ** n)
        assert self.D <= 2 * self.p and self.Q <= 2 * (1 - self.p) and self.Q <= self.D

    def table(self):
        """Joint counts of (t, s, u, v)."""
        keys, c = np.unique(np.stack([self.t, self.s, self.u, self.v]), axis=1, return_counts=True)
        return keys, c


def joined(A, B):
    """(t, s, count) of the pair A o B: the extra edge costs 1 when the two messages are opposite."""
    (a, ca), (b, cb) = A.table(), B.table()
    t = a[0][:, None] + b[0][None] + (a[2][:, None] * b[2][None] == -1)
    s = a[1][:, None] + b[1][None] + (a[3][:, None] * b[3][None] == -1)
    return t, s, ca[:, None] * cb[None]


def K(A, B):
    t, s, c = joined(A, B)
    w = s - t
    assert (w * c).sum() == 0 and -2 * (t * w * c).sum() == (w * w * c).sum()
    return Fr(int((w * w * c).sum()), 2 ** (A.n + B.n + 1))


def test(A, B, stats):
    KA, KB, J = K(A, Half(B.T, B.T, B.n)), K(Half(A.T, A.T, A.n), B), K(A, B)
    assert J == KA + KB - (A.D * B.D + A.Q * B.Q) / 16
    assert KA >= (B.p * A.D + B.p * (1 - B.p) * A.Q) / 8 and KB >= (A.p * B.D + A.p * (1 - A.p) * B.Q) / 8
    assert Fr(4, 9) * (KA + KB) <= J <= KA + KB
    stats[0] += 1
    if KA + KB:
        stats[1] = min(stats[1], J / (KA + KB))


# the join itself against counting on the whole tree
for _ in range(300):
    n, m = rng.randint(1, 6), rng.randint(1, 6)
    A = Half(random_tree(range(n), rng), random_tree(range(n), rng), n)
    B = Half(random_tree(range(m), rng), random_tree(range(m), rng), m)
    col = patterns(n + m)
    t = length_and_message((A.T, shift(B.T, n)), col)[0]
    s = length_and_message((A.S, shift(B.S, n)), col)[0]
    tt, ss, c = joined(A, B)
    direct = np.unique(np.stack([t, s]), axis=1, return_counts=True)
    dic = {}
    for x, y, z in zip(tt.ravel(), ss.ravel(), c.ravel()):
        dic[x, y] = dic.get((x, y), 0) + z
    assert dic == {(x, y): z for x, y, z in zip(*direct[0], direct[1])}
print("joining rule against whole trees: 300 pairs ok")

small = [Half(T, S, n) for n in (1, 2, 3, 4) for T in all_trees(n) for S in all_trees(n)]
stats = [0, Fr(9)]
for A in small:
    for B in small if len(small) < 60 else rng.sample(small, 60):
        test(A, B, stats)
print(f"theorem 2 (a) (b) (c), halves with 1 to 4 leaves: {stats[0]} pairs ok, smallest ratio {float(stats[1]):.4f}")
stats = [0, Fr(9)]
for _ in range(4000):
    n, m = rng.randint(3, 11), rng.randint(3, 11)
    test(Half(random_tree(range(n), rng), random_tree(range(n), rng), n),
         Half(random_tree(range(m), rng), random_tree(range(m), rng), m), stats)
print(f"theorem 2, random halves with 3 to 11 leaves: {stats[0]} pairs ok, smallest ratio {float(stats[1]):.4f}")

stats = [0, Fr(9)]
for n in range(3, 13):
    cat, rev = 0, n - 1
    for i in range(1, n):
        cat, rev = (cat, i), (rev, n - 1 - i)
    H = Half(cat, rev, n)
    test(H, H, stats)
print(f"theorem 2, reversed caterpillars up to 12 + 12 leaves: ok, smallest ratio {float(stats[1]):.4f}")


# corner argument: polynomials in (p, r) on [5/8, 3/4]^2 as Bernstein coefficients of degree (2, 2)
def mul(a, b):
    out = {}
    for (i, j), x in a.items():
        for (k, l), y in b.items():
            out[i + k, j + l] = out.get((i + k, j + l), 0) + x * y
    return out


def add(*ps):
    out = {}
    for p in ps:
        for k, x in p.items():
            out[k] = out.get(k, 0) + x
    return out


def num(c):
    return {(0, 0): Fr(c)}


def bernstein(f, deg):
    """f(x, y) on [0,1]^2 in monomials -> Bernstein coefficients."""
    from math import comb
    return [sum(c * Fr(comb(a, i) * comb(b, j), comb(deg, i) * comb(deg, j)) for (i, j), c in f.items() if i <= a and j <= b)
            for a in range(deg + 1) for b in range(deg + 1)]


p, r = {(0, 0): Fr(5, 8), (1, 0): Fr(1, 8)}, {(0, 0): Fr(5, 8), (0, 1): Fr(1, 8)}
minus = lambda x: mul(num(-1), x)
co = lambda x: add(num(1), minus(x))
corners = lambda x: [(num(0), num(0)), (mul(num(2), x), num(0)), (mul(num(2), x), mul(num(2), co(x))),
                     (mul(num(2), co(x)), mul(num(2), co(x)))]


def smallest(kappa):
    out = []
    for i, (D, Q) in enumerate(corners(p)):
        for j, (D1, Q1) in enumerate(corners(r)):
            lin = add(mul(r, D), mul(p, D1), mul(mul(r, co(r)), Q), mul(mul(p, co(p)), Q1))
            G = add(mul(num(2 * (1 - kappa)), lin), minus(mul(D, D1)), minus(mul(Q, Q1)))
            assert max(max(k) for k in G) <= 3
            out.append((min(bernstein(G, 3)), i, j))
    return sorted(out)


low = smallest(Fr(4, 9))
assert low[0][0] == 0 and low[0][1:] == (0, 0) and low[1][0] > 0
print("corner polynomials: 15 positive, one zero; smallest coefficient", low[1][0], "=", round(float(low[1][0]), 5))
print("control, 9/20 instead of 4/9 fails:", smallest(Fr(9, 20))[0][0] < 0)


# theorem 3: seven series determine the joined pair, bilinearly
def series(H):
    W, out = H.s - H.t, {}
    for name, mask, weight in (("x", H.u == 1, None), ("y", H.u == 0, None), ("q", (H.u == 1) & (H.v == -1), None),
                               ("a", (H.u == 1) & (H.v == 0), None), ("b", (H.u == 0) & (H.v == 1), None),
                               ("rx", H.u == 1, W), ("ry", H.u == 0, W)):
        out[name] = np.array([int((mask & (H.t == k)).sum() if weight is None else weight[mask & (H.t == k)].sum())
                              for k in range(H.n + 1)], dtype=object)
    return out


def classes(z):
    c = {(1, 1): z["x"] - z["q"] - z["a"], (1, -1): z["q"], (1, 0): z["a"], (0, 1): z["b"], (0, 0): z["y"] - 2 * z["b"]}
    c.update({(-1, -1): c[1, 1], (-1, 1): c[1, -1], (-1, 0): c[1, 0], (0, -1): c[0, 1]})
    return c


def join_series(A, B, na, nb):
    """State of the pair with a new root, and Delta after closing the edge.  Bilinear in A and B by construction."""
    size = na + nb + 1
    out = {k: np.array([0] * size, dtype=object) for k in ("x", "y", "q", "a", "b", "rx", "ry")}
    delta = np.array([0] * size, dtype=object)
    sign = lambda x: (x > 0) - (x < 0)
    R = lambda Z, u: Z["rx"] if u else Z["ry"]
    X = lambda Z, u: Z["x"] if u else Z["y"]

    def put(target, poly, e):
        target[e:e + len(poly)] += poly[:size - e]

    for (u, v), f in classes(A).items():
        for (g, h), k in classes(B).items():
            e, d, new = int(u * g == -1), int(v * h == -1) - int(u * g == -1), (sign(u + g), sign(v + h))
            prod = np.convolve(f, k)
            for name, hit in (("x", new[0] == 1), ("y", new[0] == 0), ("q", new == (1, -1)), ("a", new == (1, 0)), ("b", new == (0, 1))):
                if hit:
                    put(out[name], prod, e)
            put(delta, d * prod, e)
            if new[0] >= 0:
                put(out["rx" if new[0] else "ry"], d * prod, e)
    for u in (1, -1, 0):
        for g in (1, -1, 0):
            e = int(u * g == -1)
            prod = np.convolve(R(A, u), X(B, g)) + np.convolve(X(A, u), R(B, g))
            put(delta, prod, e)
            if sign(u + g) >= 0:
                put(out["rx" if sign(u + g) else "ry"], prod, e)
    return out, delta


for _ in range(400):
    n, m = rng.randint(1, 6), rng.randint(1, 6)
    A = Half(random_tree(range(n), rng), random_tree(range(n), rng), n)
    B = Half(random_tree(range(m), rng), random_tree(range(m), rng), m)
    whole = Half((A.T, shift(B.T, n)), (A.S, shift(B.S, n)), n + m)
    state, delta = join_series(series(A), series(B), n, m)
    truth = series(whole)
    assert all((state[k] == truth[k]).all() for k in truth)
    assert all(delta[k] == int((whole.s - whole.t)[whole.t == k].sum()) for k in range(n + m + 1))
print("theorem 3: seven series give state and Delta of the joined pair, 400 pairs ok")
