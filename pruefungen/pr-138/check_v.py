"""Exact check of V, M, P+, (R) for the vectors printed by pairs.cpp, for ALL K, not only up to a bound.

With A = 3K + 8 - n the formula [w^k]u^e = e/k! prod_{i<k}(3k+e-2i) gives, for j <= n - 5,
  G_K = sum_j r_j e_j K(K-1)..(K-j+1) prod_{l=j+1}^{n-5}(K+8-n+2l) / ((n-2) prod_{i=0}^{n-6}(3K+8-n+2i)),  e_j = 3j+8-n,
so V at K is a polynomial inequality N(K)D(K+1) >= N(K+1)D(K).  K < K0 is done one by one from the series itself,
K >= K0 by shifting: all coefficients in y = K - K0 must be >= 0.
Usage: python3 check_v.py file...
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from math import factorial


@lru_cache(None)
def series(e, k):
    """[w^k] u^e from u^2 = 1 + 2 w u^3 by Lagrange inversion."""
    if k == 0:
        return Fr(1)
    p = Fr(e, factorial(k))
    for i in range(1, k):
        p *= 3 * k + e - 2 * i
    return p


def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


@lru_cache(None)
def basis(n, K0, step):
    """Numerator pieces N_j and denominator D as polynomials in y, K = K0 + step + y."""
    s = K0 + step
    pieces = []
    for j in range(n // 2):
        p = [3 * j + 8 - n]
        if j > n - 5:
            pieces.append(None)
            continue
        for i in range(j):
            p = pmul(p, [s - i, 1])
        for l in range(j + 1, n - 4):
            p = pmul(p, [s + 8 - n + 2 * l, 1])
        pieces.append(p)
    d = [n - 2]
    for i in range(n - 5):
        d = pmul(d, [3 * s + 8 - n + 2 * i, 3])
    return pieces, d


@lru_cache(None)
def differences(n, K0):
    """Per j the coefficients (in y) of N_j(K) D(K+1) - N_j(K+1) D(K)."""
    a, d0 = basis(n, K0, 0)
    b, d1 = basis(n, K0, 1)
    return [None if p is None else [x - y for x, y in zip(pmul(p, d1), pmul(q, d0))] for p, q in zip(a, b)]


@lru_cache(None)
def small(n, K0, e):
    """Integer matrix: common multiple of G_K weights for K <= K0."""
    from math import lcm
    rows = [[series(3 * j + 8 - n, K - j) / series(e, K) if K >= j else Fr(0) for j in range(n // 2)] for K in range(K0 + 1)]
    m = 1
    for row in rows:
        for x in row:
            m = lcm(m, x.denominator)
    return [[int(x * m) for x in row] for row in rows]


def selftest():
    for n in range(6, 21):
        for s in (n, 2 * n, 40):
            pieces, d = basis(n, s, 0)
            for j, p in enumerate(pieces):
                if p is not None:
                    assert Fr(p[0], d[0]) == series(3 * j + 8 - n, s - j) / series(n - 2, s)


def tail(n, r):
    for K0 in (30, 60, 120, 240):
        diff = differences(n, K0)
        size = max(len(p) for p in diff if p)
        tot = [0] * size
        for c, p in zip(r, diff):
            if c:
                for i, x in enumerate(p):
                    tot[i] += c * x
        if min(tot) >= 0:
            return K0
    return None


def control():
    """r_j = C(n-5,j) 2^j cut off below (n-6)/3 must not pass, cut off above must pass."""
    from math import comb
    for n in (12, 15, 20):
        for J in range(n // 2 - 1):
            r = [comb(n - 5, j) * 2**j if j <= J else 0 for j in range(n // 2)]
            g = [sum(a * c for a, c in zip(row, r)) for row in small(n, 240, n - 2)]
            passed = tail(n, r) is not None and all(y <= x for x, y in zip(g, g[1:]))
            assert passed == (3 * J >= n - 6), (n, J, passed)


selftest()
control()
for name in sys.argv[1:]:
    bad, first, K0s, total = Counter(), {}, Counter(), Counter()
    for line in open(name):
        head, T, S = line.split("|")
        n, *r = map(int, head.split())
        total[n] += 1

        def note(what):
            bad[what] += 1
            first.setdefault(what, (n, r, T.strip(), S.strip()))
        K0 = tail(n, r)
        K0s[K0] += 1
        if K0 is None:
            note("V tail undecided")
            K0 = 240
        g = [sum(a * c for a, c in zip(row, r)) for row in small(n, K0, n - 2)]
        if any(y > x for x, y in zip(g, g[1:])):
            note("V")
        if min(g) <= 0:
            note("P+ (K <= K0)")
        if sum((3 * j + 8 - n) * c for j, c in enumerate(r)) <= 0:
            note("M strict")
        if sum((3 * j + 8 - n) * c for j, c in enumerate(r)) < 0:
            note("M with >=")
        if any((j + 1) * r[j + 1] > 2 * (n - 5 - j) * r[j] for j in range(len(r) - 1)):
            note("(R)")
        if any(b * b < a * c for a, b, c in zip(r, r[1:], r[2:])):
            note("log-concave")
        if any(r[k - 1] <= (r[k - 2] if k > 1 else 0) for k in range(1, (n - 3) // 3 + 1)):
            note("conjecture")
        for e in (n - 3, 2 * n):
            h = [sum(a * c for a, c in zip(row, r)) for row in small(n, 40, e)]
            if any(y > x for x, y in zip(h, h[1:])):
                note(f"V with exponent {'n-3' if e == n - 3 else '2n'}, K <= 40")
    print(name.split("/")[-1], dict(total), "tail start K0:", dict(K0s))
    for k, v in sorted(bad.items()):
        print("   violated:", k, v, "first:", first[k])
