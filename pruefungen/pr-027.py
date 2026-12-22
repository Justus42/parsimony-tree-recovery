"""Independent check of formulas (3), (4) and sections 3, 4 of umhaengen/BEWEIS.md (pull request 27). Standard library only.

1. exact: the q-coefficient formulas, with rational power series, against [z^k] for random part sizes, k <= 30
2. floating point, plausibility only: the right side of (4) by quadrature is below the exact coefficient
3. exact: [z^k] Phi > 0 for random and extreme part sizes at A = 3k+1, k = 20..120
4. exact: the constants of section 4 for k = 20..400
"""
import cmath
import random
from fractions import Fraction as Fr
from math import comb, pi


def mul(a, b, L):
    r = [0] * L
    for i, x in enumerate(a[:L]):
        if x:
            for j, y in enumerate(b[:L - i]):
                r[i + j] += x * y
    return r


def X(d, L):
    return [(comb(d - 1 - i, i) << i) if d >= 1 and d - 1 - i >= i else 0 for i in range(L)]


def Y(d, L):
    return [1] + [0] * (L - 1) if d == 0 else [0] + [2 * c for c in X(d - 1, L - 1)] if d > 1 else [0] * L


def phi(ds, L):
    A, Pi, de, ga = sum(ds), [1], [1], [0]
    for d in ds:
        x, y = X(d, L), Y(d, L)
        Pi = mul(Pi, X(d + 1, L), L)
        a, b, c, e = mul(de, y, L), mul(ga, x, L), mul(ga, y, L), mul(de, x, L)
        de, ga = [p + q for p, q in zip(a, b)], [p + q for p, q in zip(c, [0] + e)]
    return [p - 2 * q - r + 2 * s for p, q, r, s in zip(X(A + 1, L), [0] + X(A, L), Pi + [0] * L, ga)]


def pmul(*fs, L):
    r = [Fr(1)] + [Fr(0)] * (L - 1)
    for f in fs:
        r = mul(r, f, L)
    return r


def eta(ds, L):
    """coefficient of H in prod(1 - N_d + N_d H) with H^2 = -q/2, as a power series in q"""
    de, et = [Fr(1)] + [Fr(0)] * (L - 1), [Fr(0)] * L
    for d in ds:
        N = [Fr(int(i < d)) for i in range(L)]
        a = [Fr(int(i == 0)) - N[i] for i in range(L)]
        h = [Fr(0)] + [Fr(-1, 2) * c for c in mul(et, N, L)[:-1]]
        de, et = [p + q for p, q in zip(mul(de, a, L), h)], [p + q for p, q in zip(mul(et, a, L), mul(de, N, L))]
    return et


def inv1p(e, L):
    return [Fr((-1) ** j * comb(e + j - 1, j)) for j in range(L)]


def by_formula_3(ds, k):
    L = k + 1
    P = pmul(*[[Fr(int(i <= d)) for i in range(L)] for d in ds], L=L)
    e = [Fr(0)] + eta(ds, L)[:-1]
    br = [p + q for p, q in zip(mul([1, 1], P, L), e)]
    w = mul([1, -1], br, L)
    g = [(1 if i == 0 else 2 if i == 1 else 0) - w[i] for i in range(L)]
    return (-2) ** k * mul(g, inv1p(k + 3, L), L)[k]     # 1/((1+q)^2 (1+q)^(k+1)), residue takes q^k


def by_F(A, k):
    L = k + 1
    t = [Fr(0)] * (L + A + 3)
    t[0] += 1; t[1] += 2; t[A + 1] -= 2; t[A + 2] -= 1
    e = [Fr(0)] * (L + A + 3)
    if A % 2:
        e[(A - 1) // 2 + 1] = Fr(-1, 2) ** ((A - 1) // 2)
    b = [Fr(comb(A + 1, i)) + e[i] for i in range(L)]
    w = mul([1, -1], b, L)
    t = [t[i] - w[i] for i in range(L)]
    return (-2) ** k * mul(mul(t, [Fr(1)] * L, L), inv1p(k + 4, L), L)[k]


def wq(q, ds):
    H = cmath.sqrt(-q / 2)
    P = a = b = 1
    for d in ds:
        N = (1 - q ** d) / (1 - q)
        P, a, b = P * (1 + q * N), a * (1 - N + N * H), b * (1 - N - N * H)
    return (1 - q) * ((1 + q) * P + q * (a - b) / (2 * H))


def quad4(ds, k, n=1500):
    f = lambda q: wq(q, ds) / (1 + q) ** 2
    s = 0.0
    for j in range(n):
        y = -0.54 + 1.08 * (j + 0.5) / n
        q = complex(-0.5, y)
        s += (((1 + 2 * q) / (1 + q) ** 2 - f(q)).real) * (1 + 4 * y * y) ** (-k - 1) * 1.08 / n
    R = 0.0
    p = [complex(-0.5, 0.54), complex(0.1, 0.55), complex(0.5, 0)]
    for a, b in zip(p, p[1:]):
        for j in range(n):
            q = a + (b - a) * (j + 0.5) / n
            R += 2 * abs(f(q)) * abs(4 * q * (1 + q)) ** (-k - 1) * abs(b - a) / n
    return 2.0 ** k * 4.0 ** (k + 1) / (2 * pi) * (s - R)


def sizes(rng, A):
    style = rng.randrange(4)
    top = [2, 4, A, 1][style]
    d, r = [], A
    while r:
        x = min(r, rng.randint(1, top)); d.append(x); r -= x
    return d if len(d) >= 3 else sizes(rng, A)


def main():
    rng = random.Random(27)
    n = 0
    for k in list(range(1, 13)) + [20, 30]:
        for _ in range(25 if k < 13 else 4):
            d = sizes(rng, 3 * k + 1)
            assert by_formula_3(d, k) == phi(d, k + 1)[k], (k, d); n += 1
        for A in range(3, min(2 * k + 3, 12)):
            B = 3 * k + 3 - A
            assert by_F(A, k) == mul(X(B, k + 1), phi([1] * A, k + 1), k + 1)[k], (k, A); n += 1
    print("1. formula (3) and F_A, exact:", n)
    m, worst = 0, 9.0
    for k in (20, 25, 40):
        for d in [[3 * k - 3, 2, 2], [k, k, k + 1], [16, 3, 3 * k - 18], [3 * k - 5, 2, 2, 2]] + [x for x in (sizes(rng, 3 * k + 1) for _ in range(40)) if len(x) < 16][:15]:
            lo, ex = quad4(d, k), phi(d, k + 1)[k]
            assert 0 < lo <= ex, (k, d, lo, ex); m += 1; worst = min(worst, lo / ex)
    print("2. right side of (4) positive and below the exact value:", m, "cases, smallest quotient %.3f" % worst)
    c = 0
    for k in range(20, 121, 5):
        A = 3 * k + 1
        fam = [[A - 4, 2, 2], [A - 2, 1, 1], [A - 3, 2, 1], [k, k, k + 1], [A - 6, 2, 2, 2], [1] * A, [2] * (A // 2) + [1] * (A % 2), [2] + [1] * (A - 2), [7] + [1] * (A - 7)]
        for d in fam + [sizes(rng, A) for _ in range(12)]:
            assert phi(d, k + 1)[k] > 0, (k, d); c += 1
    print("3. exact positive coefficients, k = 20..120:", c)
    pm = pa = None
    for k in range(20, 401):
        P = 2 ** (k + 1) * comb(2 * k + 1, k) // (k + 2)
        assert P == phi([3 * k + 1], k + 1)[k] + 2 ** k * (comb(2 * k + 1, k) - comb(2 * k + 1, k - 1)) if k < 25 else True
        mk = 1
        while 3 ** mk * 2 ** (3 * k + 1) >= 4 ** mk * P: mk += 1
        ak = 1
        while 6 * 2 ** (3 * k + 1) >= 2 ** ak * P: ak += 1
        if pm: assert mk <= pm + 1 and ak <= pa + 1
        assert ak < 2 * k + 3 and mk > 5
        if k == 20: print("4. m(20) =", mk, " a(20) =", ak)
        pm, pa = mk, ak
    print("   steps of at most 1 up to k = 400: m =", pm, " a =", pa)
    print("OK")


if __name__ == "__main__":
    main()
