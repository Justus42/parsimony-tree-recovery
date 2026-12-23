"""Exact joint table N[i][j] = #{colourings x : l(x,T)=i, l(x,S)=j} for T, S built from r copies of one block (b leaves,
arranged differently in T and S) on a common balanced skeleton.  Fitch messages, bivariate polynomials packed into one integer.
All 2^n colourings are counted (both of each complementary pair)."""
from gmpy2 import mpz  # only for speed, plain int gives the same
from functools import lru_cache
from itertools import product


def cat(xs):
    t = xs[0]
    for x in xs[1:]: t = (t, x)
    return t


def parse(s):                       # '1,7,2,5' = caterpillar in that order, otherwise nested brackets such as ((0,1),(2,3))
    return eval(s) if '(' in s else cat([int(v) for v in s.split(',')])


def leaves(t): return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def fitch(t, x):
    if isinstance(t, int): return 1 + x[t], 0
    a, i = fitch(t[0], x); b, j = fitch(t[1], x)
    return (a & b or a | b), i + j + (not a & b)


def table(T, S, r):
    b = len(leaves(T)); assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(b))
    n = b * r; m = n // 2 + 1; unit = n + 1
    base = {}
    for x in product((0, 1), repeat=b):
        p, i = fitch(T, x); q, j = fitch(S, x)
        base[p, q] = base.get((p, q), 0) + (mpz(1) << unit * (i + m * j))

    @lru_cache(None)
    def go(r):
        if r == 1: return base
        A, B, out = go(r // 2), go(r - r // 2), {}
        for (a, b), P in A.items():
            for (c, d), Q in B.items():
                I, J = a & c, b & d; key = (I or a | c, J or b | d)
                out[key] = out.get(key, 0) + (P * Q << unit * ((not I) + m * (not J)))
        return out
    v = int(sum(go(r).values())).to_bytes((unit * m * m + 7) // 8 + 8, 'little')
    # unpack digit by digit from the byte string
    N = [[0] * m for _ in range(m)]
    mask = (1 << unit) - 1
    for j in range(m):
        for i in range(m):
            p = unit * (i + m * j); N[i][j] = int.from_bytes(v[p // 8:(p + unit + 14) // 8], 'little') >> p % 8 & mask
    assert sum(map(sum, N)) == 1 << n and [sum(z) for z in N] == [sum(z[j] for z in N) for j in range(m)]
    return n, N
