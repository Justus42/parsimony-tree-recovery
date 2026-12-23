"""Exact model for pairs of rooted binary trees (T side, S side) on the same leaves.

Messages: 1, -1 (one colour is better at the root) or 0 (tie).  t, s = number of changes on the T and S side,
W = s - t.  A state holds integer polynomials in z (coefficient lists indexed by t):
  X, Y : T message is 1 / is 0            q, a, b : (T,S) message is (1,-1) / (1,0) / (0,1)
  rx, ry : sum of W over T message 1 / over T message 0
Colourings are counted with multiplicity 1; the class (u,v) = (1,.) stands for one of the two colour-swapped halves.
"""
import itertools
from fractions import Fraction
from functools import lru_cache
import numpy as np

NAMES = ("X", "Y", "q", "a", "b", "rx", "ry")
CLASSES = [(u, v) for u in (1, -1, 0) for v in (1, -1, 0)]


def fit(u, v):
    return u if u == v else (u + v if u * v == 0 else 0)


def cost(u, v):
    return int(u * v == -1)


# ---------- direct counting ----------

def trees(leaves):
    """All rooted binary trees on a tuple of leaf labels."""
    if len(leaves) == 1:
        yield leaves[0]
        return
    first, rest = leaves[0], leaves[1:]
    for r in range(len(rest)):
        for c in itertools.combinations(rest, r):
            left = (first,) + c
            right = tuple(x for x in rest if x not in c)
            for A in trees(left):
                for B in trees(right):
                    yield (A, B)


def shape(tree):
    if isinstance(tree, int):
        return "o"
    return "(" + "".join(sorted((shape(tree[0]), shape(tree[1])))) + ")"


@lru_cache(None)
def colourings(n):
    x = np.arange(1 << n)
    return np.array([1 - 2 * ((x >> i) & 1) for i in range(n)], np.int64)


def evaluate(tree, col):
    """(changes, root message) for every colouring."""
    if isinstance(tree, int):
        return np.zeros(col.shape[1], np.int64), col[tree]
    t1, u1 = evaluate(tree[0], col)
    t2, u2 = evaluate(tree[1], col)
    p = u1 * u2
    return t1 + t2 + (p == -1), np.where(u1 == u2, u1, np.where(p == 0, u1 + u2, 0))


def state_from(tu, sv, n):
    t, u = tu
    W = sv[0] - t
    v = sv[1]
    K = n // 2 + 1

    def poly(mask, weight=None):
        if weight is None:
            return np.bincount(t[mask], minlength=K)[:K].astype(np.int64)
        up = np.bincount(t[mask], np.maximum(weight[mask], 0), K)[:K]
        down = np.bincount(t[mask], np.maximum(-weight[mask], 0), K)[:K]
        return (up - down).astype(np.int64)

    return np.array([poly(u == 1), poly(u == 0), poly((u == 1) & (v == -1)), poly((u == 1) & (v == 0)),
                     poly((u == 0) & (v == 1)), poly(u == 1, W), poly(u == 0, W)])


def state(T, S, n):
    c = colourings(n)
    return state_from(evaluate(T, c), evaluate(S, c), n)


def block(n):
    """State of an unchanged block with n leaves."""
    X, Y = [[0], [1], [1]], [[1], [0], [0, 2]]
    for d in range(3, n + 1):
        shifted = [0] + [2 * c for c in X[d - 2]]
        m = max(len(X[d - 1]), len(shifted))
        X.append([(X[d - 1][i] if i < len(X[d - 1]) else 0) + (shifted[i] if i < len(shifted) else 0) for i in range(m)])
        Y.append([0] + [2 * c for c in X[d - 1]])
    K = n // 2 + 1
    out = np.zeros((7, K), np.int64)
    for row, p in ((0, X[n]), (1, Y[n])):
        for i, c in enumerate(p[:K]):
            out[row, i] = c
    return out


# ---------- bilinear tables: joining two halves ----------

def class_vector(u, v):
    if u and v == u:
        return {"X": 1, "q": -1, "a": -1}
    if u and v == -u:
        return {"q": 1}
    if u:
        return {"a": 1}
    if v:
        return {"b": 1}
    return {"Y": 1, "b": -2}


def tables():
    """table[name][e, i, j]: coefficient of z^e * left[i] * right[j]; name 'D' closes both halves at an edge."""
    ix = {k: i for i, k in enumerate(NAMES)}
    tab = {k: np.zeros((2, 7, 7), np.int64) for k in NAMES + ("D",)}

    def add(name, left, right, e, c):
        for i, ci in left.items():
            for j, cj in right.items():
                tab[name][e, ix[i], ix[j]] += c * ci * cj

    for (u, v), (p, r) in itertools.product(CLASSES, repeat=2):
        A, B = class_vector(u, v), class_vector(p, r)
        j, nu, nv = cost(u, p), fit(u, p), fit(v, r)
        d = cost(v, r) - j
        for name, hit in (("X", nu == 1), ("Y", nu == 0), ("q", (nu, nv) == (1, -1)), ("a", (nu, nv) == (1, 0)),
                          ("b", (nu, nv) == (0, 1))):
            if hit:
                add(name, A, B, j, 1)
        if d:
            add("D", A, B, j, d)
            if nu >= 0:
                add("rx" if nu else "ry", A, B, j, d)
    for u, p in itertools.product((1, -1, 0), repeat=2):
        j, nu = cost(u, p), fit(u, p)
        for A, B in (({"rx" if u else "ry": 1}, {"X" if p else "Y": 1}), ({"X" if u else "Y": 1}, {"rx" if p else "ry": 1})):
            add("D", A, B, j, 1)
            if nu >= 0:
                add("rx" if nu else "ry", A, B, j, 1)
    return tab


TABLE = tables()


def combine(name, A, B):
    """Polynomial (python integers) for one entry of the joined state, or Delta for name 'D'."""
    A, B = [[int(c) for c in r] for r in A], [[int(c) for c in r] for r in B]
    out = [0] * (len(A[0]) + len(B[0]) + 1)
    for e, i, j in zip(*np.nonzero(TABLE[name])):
        c = int(TABLE[name][e, i, j])
        for k, x in enumerate(A[i]):
            if x:
                for l, y in enumerate(B[j]):
                    out[k + l + e] += c * x * y
    return out


def join(A, B, n):
    return np.array([(combine(k, A, B) + [0] * n)[: n // 2 + 1] for k in NAMES], dtype=object)


# ---------- F = R u^(8-n) ----------

@lru_cache(None)
def u_power(e, k):
    """[w^k] u^e for u^2 = 1 + 2 w u^3 (viele-tausche/BEWEIS.md, (2))."""
    if k == 0:
        return 1
    num, den = e, k
    for i in range(1, k):
        num *= 3 * k + e - 2 * i
        den *= i
    return Fraction(num, den)


def F_functional(n, m, kmax):
    """Numbers c_k with 2 [w^m] F = sum_k c_k [z^k] Delta  (k >= 1)."""
    return [0] + [sum(u_power(3 * j + 8 - n, m - j) for j in range(k - 1, m + 1)) for k in range(1, kmax + 1)]


def F_coefficient(delta, n, m):
    return sum(c * d for c, d in zip(F_functional(n, m, len(delta) - 1), delta)) / Fraction(2)


def at_sqrt3(delta, n):
    """(K, F0): K = E[W^2]/2 and F0 = 2^-n * excess e * H(1), from Delta = (1-z) H."""
    d1 = sum(k * c for k, c in enumerate(delta))
    d2 = sum(k * (k - 1) * c for k, c in enumerate(delta))
    H, H1 = -d1, Fraction(-d2, 2)
    return Fraction(H, 2 ** n), (H1 - Fraction(n - 5, 3) * H) / 2 ** n
