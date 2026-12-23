"""Exact linear forms that decide P* for a fixed pair, for ALL a >= 0 and k >= 1.

Own derivation.  Let c_i = [z^i] Delta, L = floor(n/2) >= deg Delta, and let the range be
n + 2a >= 3k + r (r = 3 is the claim).  On the line n + 2a = 3k + r + s, s in {0, 1}:

    [z^k](1+2z)^a Delta * k! (a-k+L)! 2^(L-k) / a!
        = sum_i c_i 2^(L-i) * k(k-1)..(k-i+1) * (a-k+i+1)..(a-k+L)  =: P_s(k).

Because 2(a-k) = k + r + s - n >= -2L for r = 3 (and L = n//2), a-k+L is never negative, so
the identity holds for every admissible k with no separate treatment of small k.
k runs over one parity class, k = K0 + 2u.  P_s(k) > 0 is tested one by one for k < K0,
and at K0 by expanding in u:  all coefficients >= 0 and the constant one > 0.
(The program under review uses forward differences and starts at k >= L instead.)
"""
import sys
from math import comb, factorial, gcd

OFFSETS = (0, 2, 4, 8, 16, 32, 64, 128)


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def forms(n, r, s, K0, L):
    """For each i the polynomial in u that multiplies c_i, at k = K0 + 2u."""
    two = K0 + r + s - n
    assert two % 2 == 0
    A = two // 2                      # a - k = A + u
    out = []
    for i in range(L + 1):
        p = [2 ** (L - i)]
        for q in range(i):
            p = mul(p, [K0 - q, 2])
        for j in range(i + 1, L + 1):
            p = mul(p, [A + j, 1])
        out.append(p)
    return out


def reduce(row):
    g = 0
    for x in row:
        g = gcd(g, x)
    return [x // g for x in row] if g else row


def first_k(n, r, s):
    k = 1
    while (k + r + s - n) % 2 or 3 * k + r + s - n < 0:
        k += 1
    return k


def tier(n, r, s, off):
    L = n // 2
    k1 = first_k(n, r, s)
    assert (k1 + r + s - n) // 2 + L >= 0
    K0 = k1 + off
    values = [reduce([p[0] for p in forms(n, r, s, k, L)]) for k in range(k1, K0 + 1, 2)]
    f = forms(n, r, s, K0, L)
    taylor = [reduce([p[d] for p in f]) for d in range(1, L + 1)]
    return values, taylor


def selftest():
    for n in range(4, 30):
        for r in (3, 2):
            for s in (0, 1):
                L = n // 2
                k1 = first_k(n, r, s)
                if (k1 + r + s - n) // 2 + L < 0:
                    continue
                f = forms(n, r, s, k1, L)
                for u in range(25):
                    k = k1 + 2 * u
                    a = (3 * k + r + s - n) // 2
                    assert a >= 0 and n + 2 * a == 3 * k + r + s
                    for i in range(L + 1):
                        lhs = comb(a, k - i) * 2 ** (k - i) if 0 <= k - i <= a else 0
                        rhs = sum(x * u ** d for d, x in enumerate(f[i]))
                        # rhs = lhs * k! (a-k+L)! 2^(L-k) / a!
                        assert rhs * factorial(a) * 2 ** k == \
                            lhs * factorial(k) * factorial(a - k + L) * 2 ** L
    print("tables: selftest ok", file=sys.stderr)


if __name__ == "__main__":
    r, nmax = int(sys.argv[1]), int(sys.argv[2])
    selftest()
    for n in range(4, nmax + 1):
        L = n // 2
        for s in (0, 1):
            for t, off in enumerate(OFFSETS):
                v, ty = tier(n, r, s, off)
                big = max(sum(abs(x) for x in row) for row in v + ty)
                if big >= 2 ** 92:        # keep |c| < 2^34 safe in 128 bit
                    break
                for strict, rows in ((1, v), (0, ty)):
                    for row in rows:
                        if strict or any(row):
                            print(n, s, t, strict, *row)
