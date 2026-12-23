"""Exact checks for BERICHT.md: what the ordering principle V(e) contains. Standard library only.

V(e): G_K = F_K / [w^K]u^e does not increase with K.  y = j - (n-8)/3 is the shifted index of r_j.
"""
import random
import sys
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "ideen-andere-gebiete"))
from core import characters, fitch, leaves, r_vector, u_power  # noqa: E402

rng = random.Random(7)


def random_tree(items):
    items = list(items)
    while len(items) > 1:
        a = items.pop(rng.randrange(len(items)))
        b = items.pop(rng.randrange(len(items)))
        items.append((a, b))
    return items[0]


def top(n, e):
    """C_e = e^2/6 + 2e/3 + n/2 - 95/24."""
    return Fr(e * e, 6) + Fr(2 * e, 3) + Fr(n, 2) - Fr(95, 24)


def moments(r, n):
    """Sum of r, sum of r*y, and the 1/K order sum r*y*(C_e - 3/2 (y+1/6)^2) without the C_e part."""
    y = [j - Fr(n - 8, 3) for j in range(len(r))]
    return sum(r), sum(a * b for a, b in zip(r, y)), sum(a * b * Fr(3, 2) * (b + Fr(1, 6)) ** 2 for a, b in zip(r, y))


def first_order(r, n, e):
    """Positive multiple of lim K (G_K - lim G)."""
    _, m1, m3 = moments(r, n)
    return top(n, e) * m1 - m3


def kernel(n, e, K, j):
    """[w^(K-j)]u^(3j+8-n) / [w^K]u^e, by stable products (floating point)."""
    a = 3 * j + 8 - n
    p = a / e
    for i in range(j):
        p *= K - i
    top_factors = [3 * K + 8 - n - 2 * i for i in range(1, K - j)]
    low_factors = [3 * K + e - 2 * i for i in range(1, K)]
    for i, d in enumerate(low_factors):
        p *= (top_factors[i] if i < len(top_factors) else 1) / d
    return p


def ratio_grows():
    """b_(K+1)/b_K grows with e: exact form of the inequality used in the proof."""
    for K in range(1, 60):
        for e in range(1, 60):
            left = sum(Fr(1, (e + K + 2 + 2 * i) * (e + K + 3 + 2 * i)) for i in range(K - 1))
            assert left < Fr(1, e + 3 * K + 1)
            assert u_power(e + 1, K + 1) * u_power(e, K) > u_power(e, K + 1) * u_power(e + 1, K)
    print("b_(K+1)/b_K grows with e: ok (K, e < 60)")


def expansion():
    """K (G_K - L) tends to the claimed first order term."""
    worst = 0
    for n in (8, 9, 11, 14):
        for e in (n - 2, 2 * n):
            for j in range(n // 2 - 1):
                y = j - (n - 8) / 3
                limit = (3 * y / e) * 3 ** ((8 - n - e) / 2)
                claimed = limit * float(top(n, e) - Fr(3, 2) * (Fr(3 * j - n + 8, 3) + Fr(1, 6)) ** 2)
                got = [K * (kernel(n, e, K, j) - limit) for K in (4000, 8000)]
                value = 2 * got[1] - got[0]
                if y:
                    worst = max(worst, abs(value - claimed) / abs(claimed))
    print(f"1/K term of G_K: largest relative deviation after extrapolation {worst:.1e}")
    assert worst < 1e-3


def first_step():
    """r_1 <= (2n-7) r_0, i.e. V(e) at K = 0 for e >= n+1; the sharper (R) wants 2n-10."""
    best = 0
    for n in (6, 7, 8, 9, 10):
        for _ in range(40):
            T, S = random_tree(range(n)), random_tree(range(n))
            r = r_vector(T, S)
            if r[0]:
                assert r[1] <= (2 * n - 7) * r[0]
                best = max(best, Fr(r[1], r[0]) - (2 * n - 10))
            # the counting step: every inner edge of T has at most 2n-8 partners with length 2
            names = sorted(leaves(T))
            full = (1 << n) - 1
            edges = set()

            def collect(t):
                if isinstance(t, int):
                    m = 1 << names.index(t)
                else:
                    m = collect(t[0]) | collect(t[1])
                if m != full:
                    edges.add(min(m, full ^ m))
                return m

            collect(T)
            length = {}
            for c in characters(names):
                m = sum(1 << i for i, x in enumerate(names) if c[x] == 1)
                length[min(m, full ^ m)] = fitch(T, c)[1]
            assert len(edges) == 2 * n - 3 and all(length[f] == 1 for f in edges)
            for f in edges:
                partners = sum(length[min(f ^ g, full ^ f ^ g)] == 2 for g in edges if g != f)
                small = min(bin(f).count("1"), n - bin(f).count("1"))
                assert partners == (2 * n - 8 if small > 1 else 2 * n - 6)
    print("r_1 <= (2n-7) r_0: ok; largest r_1/r_0 - (2n-10) in the sample:", best)


def bound():
    """V(e) for large K forces mean(j) >= (n-8)/3 - n^3/(3e^2); check the algebra on arbitrary r >= 0."""
    for _ in range(20000):
        n = rng.randrange(9, 40)
        J = n // 2 - 2
        r = [rng.choice((0, 1, rng.randrange(1, 1000))) for _ in range(J + 1)]
        if not any(r):
            continue
        e = rng.choice((n - 2, 2 * n, n * n))
        s, m1, _ = moments(r, n)
        if first_order(r, n, e) >= 0:
            assert Fr(m1, 1) / s >= -Fr(n**3, 3 * e * e)
    print("consequence for the mean: ok on 20000 arbitrary vectors")


def upper_bounds_do_not_suffice():
    """r = (1, 2(n-5), 0, ...) satisfies (R) and is log-concave, but every V(e), e >= n-2, fails."""
    for n in range(12, 60):
        r = [1, 2 * (n - 5)]
        assert all(first_order(r, n, e) < 0 for e in range(n - 2, 6 * n))
        assert all(top(n, e) > Fr(n * n, 6) for e in range(n - 2, 6 * n))
    n, r = 12, [1, 14]
    g = [sum(r[j] * u_power(3 * j + 8 - n, K - j) for j in range(min(K + 1, 2))) / u_power(n - 2, K) for K in range(400)]
    first = next(K for K in range(399) if g[K + 1] > g[K])
    print(f"growth bounds alone: ok; n = 12, r = (1, 14), e = 10: G increases from K = {first} on")


def how_much():
    """Binomial shapes r_j = C(N,j) x^j with N = largest index: smallest mean minus (n-8)/3 allowed by V."""
    print("  n   smallest mean of j minus (n-8)/3 allowed by the 1/K term of V(n-2), V(2n), V(n^2)")
    for n in (12, 20, 40, 80, 160):
        N, row = n // 2 - 2, []
        for e in (n - 2, 2 * n, n * n):
            lo, hi = Fr(1, 100), Fr(100)
            for _ in range(60):
                x = (lo + hi) / 2
                x = Fr(x.numerator * 2**64 // x.denominator, 2**64)
                r = [comb(N, j) * x**j for j in range(N + 1)]
                if first_order(r, n, e) >= 0:
                    hi = x
                else:
                    lo = x
            r = [comb(N, j) * hi**j for j in range(N + 1)]
            s, m1, _ = moments(r, n)
            row.append(float(m1 / s))
        print(f"{n:4d}   " + "  ".join(f"{v:.7f}" for v in row) + f"   n * first = {n * row[0]:.3f}")


if __name__ == "__main__":
    for test in (ratio_grows, expansion, first_step, bound, upper_bounds_do_not_suffice, how_much):
        test()
