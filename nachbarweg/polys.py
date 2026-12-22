"""Integer polynomials in z as coefficient lists, and the counts X_d, Y_d of BEWEIS.md section 2."""
from functools import lru_cache
from math import comb


def add(a, b, s=1):
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(max(len(a), len(b)))]


def mul(*ps):
    r = [1]
    for p in ps:
        q = [0] * (len(r) + len(p) - 1)
        for i, x in enumerate(r):
            if x:
                for j, y in enumerate(p):
                    q[i + j] += x * y
        r = q
    return r


def X(d):
    return [comb(d - 1 - i, i) * 2**i for i in range((d - 1) // 2 + 1)]


def Y(d):
    return [0] + [2 * c for c in X(d - 1)] if d > 1 else [0]


def coef(p, j):
    return p[j] if 0 <= j < len(p) else 0


def growth(p, j):
    return coef(p, j) - coef(p, j - 1)


def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for a in range(min(n, mx), 0, -1):
        for r in partitions(n - a, a):
            yield (a,) + r


def compositions(n, m):
    if m == 1:
        yield (n,)
        return
    for a in range(1, n - m + 2):
        for r in compositions(n - a, m - 1):
            yield (a,) + r


@lru_cache(None)
def U(parts):
    """(U, delta, gamma) of BEWEIS.md section 6 for a tuple of part sizes"""
    if not parts:
        return [0], [1], [0]
    u, de, ga = U(parts[:-1])
    x, y = X(parts[-1]), Y(parts[-1])
    return add(mul(u, add(x, y)), mul(de, x)), add(mul(de, y), mul(ga, x)), add(mul(ga, y), mul([0, 1], de, x))


def regraft(B, d):
    """R with Delta = 2 z (1-z) R for moving a block of size B along a path with parts d[0..l]"""
    r = [0]
    for i in range(len(d) - 2):
        r = add(r, mul(X(d[i + 1]), X(sum(d[i + 2:])), U(tuple(d[:i + 1]))[0]))
    return mul(r, X(B))


def regraft_closed(B, d):
    """Delta itself, closed form of section 6"""
    A = sum(d)
    pi, de, ga = [1], [1], [0]
    for p in d:
        pi = mul(pi, X(p + 1))
        de, ga = add(mul(de, Y(p)), mul(ga, X(p))), add(mul(ga, Y(p)), mul([0, 1], de, X(p)))
    s = add(add(X(A + 1), mul([0, 2], X(A)), -1), add(pi, mul([2], ga), -1), -1)
    return mul(s, X(B))
