"""Reduced coordinates and all linear forms, exact.

x = (p1, p2, A1, A2, A3) / 2^n. The rest of (p, A) is fixed by n and x:
  M = P(u != 0) = 2/3 (1 - e),  Th = E theta = -2/3 (1 - e),  K = E[theta; u != 0] = -8/9 + e (k1 + k2 n),
with e = (-1/2)^n. So everything is linear in the vector y = (x, e, n e, 1) of length 8.
"""
from fractions import Fraction as Fr
import numpy as np
from links import links
from model import start

DELTA_NUM = 694       # f = -(100 E theta^2 W + 694 E theta W) / 1800, that is delta = 1/100


def dets(n):
    """(M, K, Th) * 2^n for a chain of n single leaves (they depend on n only)"""
    one = all_one()
    v = start(1).astype(object)
    for _ in range(n - 1):
        v = one @ v
    return [Fr(int(a), 2**n) for a in (v[0] + v[1] + v[2], v[5] + v[6] + v[7], sum(v[5:]))]


def all_one():
    from model import Link, trees
    t = trees([0, 1])[0]
    return Link(t, t, (1,)).matrix().astype(object)


def closed(n, k1, k2):
    e = Fr(-1, 2) ** n
    return [Fr(2, 3) * (1 - e), Fr(-8, 9) + e * (k1 + k2 * n), -Fr(2, 3) * (1 - e)]


def constants():
    """k1, k2 from n = 1, 2; checked for n up to 30 (4 consecutive values would do, see BEWEIS.md)"""
    a = [(dets(n)[1] + Fr(8, 9)) / Fr(-1, 2) ** n for n in (1, 2)]
    k2 = a[1] - a[0]
    k1 = a[0] - k2
    for n in range(1, 31):
        assert dets(n) == closed(n, k1, k2)
    return k1, k2


K1, K2 = constants()


def lift():
    """10 x 8 matrix: (p, A) / 2^n from y"""
    L = [[Fr(0)] * 8 for _ in range(10)]

    def add(row, vec, c=1):
        for i, v in enumerate(vec):
            L[row][i] += c * v

    x = [[Fr(int(i == j)) for j in range(8)] for i in range(5)]
    M = [Fr(0)] * 5 + [Fr(-2, 3), Fr(0), Fr(2, 3)]
    Th = [-v for v in M]
    K = [Fr(0)] * 5 + [K1, K2, Fr(-8, 9)]
    one = [Fr(0)] * 7 + [Fr(1)]
    add(0, M); add(0, x[0], -1); add(0, x[1], -1)
    add(1, x[0]); add(2, x[1]); add(3, x[1])
    add(4, one); add(4, M, -1); add(4, x[1], -1)
    add(5, K); add(5, x[2], -1); add(5, x[3], -1)
    add(6, x[2]); add(7, x[3]); add(8, x[4])
    add(9, Th); add(9, K, -1); add(9, x[4], -1)
    return L


SCALE = 36            # makes 36 * lift() integral
LIFT = np.array([[int(v * SCALE) for v in r] for r in lift()], dtype=object)
assert all((v * SCALE).denominator == 1 for r in lift() for v in r)
PICK = [1, 2, 6, 7, 8]


def forms(wmax):
    """maps: dict n -> array [:, 5, 8] of distinct integer maps, x_new = row . y / (36 * 2^n), n = added leaves
    funs: dict d -> (array of rows, array of exponents), f = row . y / (1800 * 36 * 2^exponent), d = leaves
    of the right block. Duplicates are removed."""
    LI = LIFT.astype(np.int64)
    maps, trip = {}, {}
    for w in range(1, wmax + 1):
        for sizes, a, M, mom in links(w):
            n = sum(sizes)
            maps.setdefault(n, []).append(np.unique((M[:, PICK] @ LI).reshape(len(M), -1), axis=0))
            if w > 1:
                g = -(100 * mom[:, :, 1] + DELTA_NUM * mom[:, :, 0]) @ LI
                g = np.delete(g, a, axis=0)
                trip.setdefault(n, []).append(np.unique(g.reshape(len(g), -1), axis=0))
    maps = {n: np.unique(np.vstack(v), axis=0).reshape(-1, 5, 8) for n, v in sorted(maps.items())}
    funs = {d: ([], []) for d in range(1, 6)}
    for n, v in sorted(trip.items()):
        f = np.unique(np.vstack(v), axis=0).reshape(-1, 3, 8)
        f = [None, f[:, 0], f[:, 1], f[:, 2]]
        f += [3 * f[2] + 2 * f[1], 3 * f[3] + 2 * f[2]]
        for d in range(1, 6):
            funs[d][0].append(f[d])
            funs[d][1].append(np.full(len(f[d]), n + d))
    return maps, {d: (np.vstack(a), np.concatenate(b)) for d, (a, b) in funs.items()}


def small_states(maps, nmax):
    """all reachable states with n <= nmax leaves: dict n -> integer array of rows x * 2^n"""
    S = {}
    for n in range(1, nmax + 1):
        L = [np.array([[int(start(n)[i]) for i in PICK]])] if n <= 3 else []
        for w in maps:
            if n - w in S:
                L.append(images(maps[w], S[n - w], n - w))
        S[n] = np.unique(np.vstack(L), axis=0)
    return S


def ymat(S, n):
    """rows y * 2^n as integers"""
    s = (-1) ** n
    return np.c_[S, np.tile([s, n * s, 2**n], (len(S), 1))]


def images(M, S, n):
    v = np.einsum("mij,sj->msi", M, ymat(S, n)).reshape(-1, 5)
    assert not (v % SCALE).any()
    return np.unique(v // SCALE, axis=0)
