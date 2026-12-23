"""Linear forms that prove P*(n) for one polynomial H (BEWEIS.md, section 4).  Exact integers.

usage: rows.py n_min n_max out.bin [exact]     (all lengths up to n/2 + 1; doubles, or with "exact" 128 bit integers)

Delta = (1 - z) H with coefficients h_0, ..., h_{L-1}.  P*(n): [z^k] (1+2z)^a Delta > 0 for all a >= 0, k >= 1 with n + 2a >= 3k + 3.
rows(n, L) is a finite list of integer vectors r; if r.h > 0 for all of them, P*(n) holds for H.
"""
import struct
import sys
from fractions import Fraction
from math import comb, gcd


def direct(n, L, a, k):
    """[z^k] (1+2z)^a (1-z) H as a linear form in h"""
    d = [comb(a, k - i) * 2 ** (k - i) if 0 <= k - i <= a else 0 for i in range(L + 1)]      # in the coefficients of Delta
    return [d[i] - d[i + 1] for i in range(L)]


def normal(L, a, k):
    """direct(...) times the positive number k! (a-k+L)! 2^(L-k) / a!; valid for k >= L, a >= k; polynomial in (a, k)"""
    d = []
    for i in range(L + 1):
        v = 2 ** (L - i)
        for q in range(i):
            v *= k - q
        for q in range(i + 1, L + 1):
            v *= a - k + q
        d.append(v)
    return [d[i] - d[i + 1] for i in range(L)]


def rows(n, L, start=None):
    out = [direct(n, L, 0, k) for k in range(1, (n - 3) // 3 + 1)]
    for slack in (0, 1):
        # n + 2a = 3k + 3 + slack; the solutions are a = a0 + 3b, k = k0 + 2b
        a = next(a for a in range(1, 4) if (n + 2 * a - 3 - slack) % 3 == 0)
        k = (n + 2 * a - 3 - slack) // 3
        while k < 1:
            a, k = a + 3, k + 2
        first = L if start is None else start
        while k < first or a < k:
            out.append(direct(n, L, a, k))
            a, k = a + 3, k + 2
        table = [normal(L, a + 3 * b, k + 2 * b) for b in range(L + 1)]
        while table:                                                    # value and forward differences at b = 0
            if any(table[0]):
                out.append(table[0])
            table = [[y - x for x, y in zip(u, v)] for u, v in zip(table, table[1:])]
    return out


def proved(h, n):
    """exact test; tries several starting points for the polynomial part"""
    h = list(h)
    L = len(h)
    return any(all(sum(x * y for x, y in zip(r, h)) > 0 for r in rows(n, L, s)) for s in (L, 3 * L, 8 * L, 20 * L))


if __name__ == "__main__":
    lo, hi = map(int, sys.argv[1:3])
    exact = sys.argv[4:] == ["exact"]
    with open(sys.argv[3], "wb") as f:
        for n in range(lo, hi + 1):
            for L in range(1, n // 2 + 2):
                R = rows(n, L)
                f.write(struct.pack("iii", n, L, len(R)))
                for r in R:
                    if exact:
                        g = gcd(*r) or 1
                        for x in r:
                            x //= g
                            assert abs(x) < 2 ** 85                     # times h < 2^31, 16 terms: no overflow
                            f.write((x % 2 ** 128).to_bytes(16, "little"))
                    else:
                        top = max(map(abs, r)) or 1                     # a zero row makes the case "not proved"
                        f.write(struct.pack(f"{L}d", *[float(Fraction(x, top)) for x in r]))
