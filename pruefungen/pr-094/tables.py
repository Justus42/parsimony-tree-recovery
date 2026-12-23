"""Tables for groups.cpp.  Everything is divided by nu_k = [w^k] u (nu_0 = 1).  For every D (leaves of the other arms),
n (leaves of U) and power j three series are tabulated:
    A_j = z^j X_n u^(8-N),   B_j = z^j Y_n u^(8-N),   M_j = w^j M_e Y_n u^(1-n),   N = n + D, e = 3j + 7 - D,
M_e = u^e (e >= 0) or 1 + |e|(u - 1).  Values for k < K0 are correctly rounded doubles; for k >= K0 an interval [lo, hi]
is proved with integers (polynomial inequality in k - K0), plus the limit, which is f'(sqrt 3).
Uses the arithmetic of ../pr-088/own.py, nothing from gruppen/ or viele-tausche/."""
import math, os, sys
from fractions import Fraction
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import XY, lau, ladd, coef, pos_poly, Z, NIL, ONE, fmpz_poly, fmpq_poly, fmpq

K0, J = 400, 16


def terms(F):
    P, v = F
    d = int(P.denom())
    return [(v + i, int(c)) for i, c in enumerate(P.numer().coeffs()) if c], d


def tail(F, k0):
    """[w^k] F >= 0 for all k >= k0"""
    ex, _ = terms(F)
    if not ex:
        return True
    lo, e1 = ex[0][0], ex[-1][0]
    assert k0 + lo > 2
    cd = dict(ex)
    lin = lambda a, b: fmpz_poly([a * k0 + b, a])
    part = []
    for top in (e1, e1 - 1):
        N, R, D = NIL, ONE, ONE
        for i, e in enumerate(range(top, lo - 1, -2)):
            if i:
                f = lin(3, e)
                R, D, N = R * lin(1, e + 2), D * f, N * f
            N = N + R * (cd.get(e, 0) * e)
        part.append((N, D))
    (N1, D1), (N2, D2) = part
    A, B = N1 * D2, N2 * D1
    s4, t4 = lin(6, 2 * (e1 - 1)), lin(2, 2 * (e1 - 1) + 4)
    if pos_poly(A) and pos_poly(B):
        return True
    if pos_poly(A) and pos_poly(-B):
        return pos_poly(A * A * (s4 - 1) * (t4 + 1) - B * B * t4 * t4)
    if pos_poly(-A) and pos_poly(B):
        return pos_poly(B * B * (s4 + 1) * (t4 - 1) - A * A * s4 * s4)
    return False


def at(F, k):
    ex, d = terms(F)
    return Fraction(sum(c * coef(e, k) for e, c in ex), d * coef(1, k))


def limit(F):
    ex, d = terms(F)
    s = Fraction(0), Fraction(0)              # a + b sqrt 3, terms c e 3^((e-1)/2)
    for e, c in ex:
        if e % 2:
            s = s[0] + Fraction(c * e) * Fraction(3) ** ((e - 1) // 2), s[1]
        else:
            s = s[0], s[1] + Fraction(c * e) * Fraction(3) ** (e // 2 - 1)
    r = Fraction(math.isqrt(3 * 10 ** 80), 10 ** 40)
    return float((s[0] + s[1] * r) / d)


def series(D, n):
    X, Y = XY(n)
    N, out = n + D, []
    for p in (X, Y):
        out.append([lau(p * Z ** j, 8 - N) for j in range(J)])
    M = []
    for j in range(J):
        e = 3 * j + 7 - D
        maj = lau([1], e) if e >= 0 else ladd(lau([1 + e], 0), lau([1], 1), -e)
        g = lau(Y * Z ** j, 1 - n - 3 * j)
        M.append((g[0] * maj[0], g[1] + maj[1]))
    return out + [M]


def job(a):
    D, n = a
    rows = []
    for fam, S in enumerate(series(D, n)):
        for j, F in enumerate(S):
            v = [float(at(F, k)) for k in range(K0)]
            if not F[0]:
                rows.append((v, 0., 0., 0.))
                continue
            a0, L = at(F, K0), limit(F)
            m = 2 * abs(a0 - Fraction(L)) + Fraction(abs(L) + 1) / 10 ** 6
            for _ in range(6):
                lo, hi = Fraction(L) - m, Fraction(L) + m
                q = lambda c: (fmpq_poly([0, fmpq(c.numerator, c.denominator)]), 0)          # c * u
                if tail(ladd(F, q(lo), -1), K0) and tail(ladd(q(hi), F, -1), K0):
                    break
                m *= 2
            else:
                raise SystemExit('no interval %s' % ((D, n, fam, j),))
            rows.append((v, math.nextafter(float(lo), -math.inf), math.nextafter(float(hi), math.inf), L))
    return D, n, rows


def majorants():
    """|[w^k] u^e| <= [w^k] (1 + |e|(u-1)) for e = -1..-9, all k"""
    ok = True
    for e in range(-9, 0):
        for g in (1, -1):
            F = ladd(ladd(lau([1 + e], 0), lau([1], 1), -e), lau([1], e), g)
            ok &= tail(F, K0) and all(at(F, k) >= 0 for k in range(1, K0)) and sum(c for _, c in terms(F)[0]) >= 0
    return ok


if __name__ == '__main__':
    print('majorants', majorants())
    with Pool(4) as p, open(sys.argv[1], 'w') as f:
        f.write('%d %d\n' % (K0, J))
        for D, n, rows in p.imap(job, [(D, n) for D in range(3, 15) for n in (1, 2, 5, 6, 7)]):
            f.write('%d %d\n' % (D, n))
            for v, lo, hi, L in rows:
                f.write(' '.join(x.hex() for x in v + [lo, hi, L]) + '\n')
