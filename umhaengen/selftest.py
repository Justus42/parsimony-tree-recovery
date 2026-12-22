"""Exact and numerical cross-checks of every formula used in BEWEIS.md. Uses nachbarweg/polys.py for X, Y and formula (6)."""
import os
import random
import sys
from fractions import Fraction
from math import comb

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "nachbarweg"))
from polys import X, Y, add, coef, compositions, mul, partitions, regraft, regraft_closed  # noqa: E402

from balls import Cell, jadd, jconst, jmul, jneg  # noqa: E402
from kernel_check import ASTAR, D, Y1, ones_kernels  # noqa: E402


def strip(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def eq(a, b):
    return strip(a) == strip(b)


def phi(d):
    return regraft_closed(1, d)


def state(d):
    pi, de, ga = [1], [1], [0]
    for p in d:
        pi = mul(pi, X(p + 1))
        de, ga = add(mul(de, Y(p)), mul(ga, X(p))), add(mul(ga, Y(p)), mul([0, 1], de, X(p)))
    return pi, de, ga


def V(d):
    pi, de, ga = state(d)
    return add(add(pi, de, -1), ga, -1)


def exact():
    n = 0
    for A in range(1, 11):  # (6) = (7), every order of the parts
        for m in range(1, A + 1):
            for d in compositions(A, m):
                assert eq(mul([0, 2, -2], regraft(1, d)), phi(d)), d
                n += 1
    print("(6) = (7):", n, "ordered families")
    n = 0
    for A in range(0, 10):
        for r in partitions(A):
            for a in range(1, 6):
                for b in range(1, 6):
                    assert eq(add(phi((a, b) + r), phi((a + b,) + r), -1), mul([0, 2], X(a), X(b), V(r)))
                    n += 1
    print("merge formula:", n)
    n = 0
    for A in range(1, 11):
        for d in partitions(A):
            if d[0] >= 2:
                less = lambda j: tuple(x for x in (d[0] - j,) + d[1:] if x)  # noqa: E731
                assert eq(phi(d), add(phi(less(1)), mul([0, 2], phi(less(2)))))
                for B in range(2, 9):
                    rhs = phi((d[0] + B - 2,) + d[1:])
                    if B > 2:
                        rhs = add(rhs, mul([0, 0, 4], X(B - 2), phi(less(2))))
                    assert eq(mul(X(B), phi(d)), rhs), (B, d)
                    n += 1
    print("reductions in one part and in B:", n)


def series(num, k, extra):
    """[q^k] num(q) / (1+q)^extra, exact"""
    return sum(num[j] * (-1) ** (k - j) * comb(extra + k - j - 1, k - j) for j in range(min(k, len(num) - 1) + 1))


def bracket(d):
    return [1] * d


def q_polys(d):
    """prod N_{d+1}, and the H-part eta of prod(1 - N_d + N_d H), H^2 = -q/2"""
    pi, de, et = [Fraction(1)], [Fraction(1)], [Fraction(0)]
    for p in d:
        n = bracket(p)
        one_minus = add([1], n, -1)
        pi = mul(pi, bracket(p + 1))
        de, et = add(mul(de, one_minus), mul([0, Fraction(-1, 2)], et, n)), add(mul(et, one_minus), mul(de, n))
    return pi, et


def contour_formula():
    n = 0
    for k in range(1, 7):
        for d in partitions(3 * k + 1):
            if len(d) < 3:
                continue
            pi, et = q_polys(d)
            bw = mul([1, -1], add(mul([1, 1], pi), mul([0, 1], et)))
            val = (-2) ** k * series(add([1, 2], bw, -1), k, k + 3)
            assert val == coef(phi(d), k), (k, d)
            n += 1
        for A in range(3, 2 * k + 3):
            B = 3 * k + 3 - A
            pi, et = q_polys((1,) * A)
            num = add([1, 2] + [0] * (A - 1) + [-2, -1], mul([1, -1], add(mul([1, 1], pi), mul([0, 1], et))), -1)
            geo = [1] * (k + 1)  # 1/(1-q) up to q^k
            assert (-2) ** k * series(mul(num, geo), k, k + 4) == coef(mul(X(B), phi((1,) * A)), k), (A, B)
            n += 1
    print("coefficient formula in q:", n)


def G_plain(q, d):
    """G for parts d, plain floating point, None = infinitely large part"""
    H = np.sqrt(-q / 2)
    p = e1 = e2 = 1.0
    for x in d:
        n = 1 / (1 - q) if x is None else (1 - q**x) / (1 - q)
        p, e1, e2 = p * (1 + q * n), e1 * (1 - n + n * H), e2 * (1 - n - n * H)
    return (1 + 2 * q - (1 - q) * ((1 + q) * p + q * (e1 - e2) / (2 * H))) / (1 + q) ** 2


def enclosures(rng):
    n = 0
    for _ in range(300):
        y, r = rng.uniform(0, 0.55), 10 ** rng.uniform(-5, -2.7)
        c = Cell(-0.5 + 1j * y, r, D)
        q = -0.5 + 1j * y + r * rng.uniform(0, 1) * np.exp(1j * rng.uniform(0, 6.28))
        h = 1e-4
        for _ in range(10):
            d = [rng.randint(1, 30) for _ in range(rng.randint(1, 9))]
            st = [jconst(1.0)] * 3
            for x in d:
                i = min(x, D + 1) - 1
                st = [jmul(s, tuple(o[i] for o in F)) for s, F in zip(st, c.fac)]
            g = jadd(c.pre, jneg(jmul(c.c1, st[0])), jneg(jmul(c.c2, jadd(st[1], jneg(st[2])))))
            f0, fp, fm = G_plain(q, d), G_plain(q + h, d), G_plain(q - h, d)
            for true, enc, tol in ((f0, g[0], 1e-12), ((fp - fm) / (2 * h), g[1], 1e-4), ((fp - 2 * f0 + fm) / h**2, g[2], 1e-3)):
                assert abs(true - enc.c) <= enc.r + tol, (d, y, abs(true - enc.c), enc.r)
                n += 1
        for A, f in ones_kernels(c):
            a = A if A <= ASTAR else rng.randint(ASTAR + 1, 90)
            et = (-q / 2) ** ((a - 1) // 2) if a % 2 else 0
            t = 1 + 2 * q - 2 * q ** (a + 1) - q ** (a + 2) - (1 - q) * ((1 + q) ** (a + 1) + q * et)
            assert abs(t / ((1 - q) * (1 + q) ** 3) - f[0].c) <= f[0].r + 1e-12
            n += 1
    print("enclosures contain plain values:", n)


def sampled_minimum(rng):
    """plain floating point search for a small quotient in Lemma K; must stay above the constant claimed in kernel_check"""
    y = np.linspace(0.02, 0.54, 53)
    q = -0.5 + 1j * y
    best = {}
    for _ in range(6000):
        m = rng.randint(3, 12)
        top = rng.choice([2, 3, 6, 14])
        d = [rng.randint(1, top) for _ in range(m)]
        if m <= 4:
            d[0] = rng.choice([None, 15, 16, 25])
        at0 = 0.0 if None in d else -3 * (-0.5) ** sum(d)  # G(-1/2)
        assert abs(G_plain(complex(-0.5), d) - at0) < 1e-12
        v = float(((G_plain(q, d).real - np.where(y < Y1, at0, 0.0)) / y**2).min())  # the two cases of Lemma K
        key = min(m, 5)
        if key not in best or v < best[key][0]:
            best[key] = (v, sorted(d, key=lambda x: -(x or 99)))
    print("smallest sampled quotient in Lemma K by number of parts (5 = five or more):", {k: (round(v, 3), d) for k, (v, d) in sorted(best.items())})
    assert min(v for v, _ in best.values()) > 0.125


if __name__ == "__main__":
    rng = random.Random(1)
    exact()
    contour_formula()
    enclosures(rng)
    sampled_minimum(rng)
    print("OK")
