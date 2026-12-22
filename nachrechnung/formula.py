"""The polynomial formula exactly as stated in ZIEL.md."""
from functools import lru_cache
from math import comb


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


@lru_cache(None)
def P(m):
    return tuple(comb(m - j - 1, j) * 2**j for j in range((m - 1) // 2 + 1))


@lru_cache(None)
def P2(a, b):
    return tuple(mul(P(a), P(b)))


def Q(sizes):
    a, b, c, d = sizes
    return mul(P2(a, b), P2(c, d))


def coeff(q, i):
    return q[i] if 0 <= i < len(q) else 0


def predicted(sizes, k):
    q = Q(sizes)
    return 2 * (coeff(q, k - 1) - coeff(q, k - 2))
