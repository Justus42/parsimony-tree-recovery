"""P* for one pair with n leaves as finitely many linear conditions on d_j = [z^j] Delta, j = 0..L, L = n // 2.

Slack: sigma = n + 2a - 3k - 3 >= 0.  Checked here:
  a = 0: every k with n >= 3k + 3.
  a >= 1, sigma in {0, 1}: k = k0 + 2b, a = a0 + 3b.  Up to the positive factor 2^(k-L) a! / (k! (a-k+L)!)
     [z^k] (1+2z)^a Delta  =  p(b) = sum_j 2^(L-j) k(k-1)...(k-j+1) (a-k+L)...(a-k+j+1) d_j,
     a polynomial in b of degree <= L.  p(0) > 0 and all forward differences at 0 being >= 0 suffices.
  a >= 1, sigma >= 2 follows from (a-1, k) and (a-1, k-1) by induction on a.

Usage: python3 forms.py n [shift] > forms.txt    (first the conditions, then pairs of rows whose ratio measures tightness)
"""
import sys
from math import comb


def falling(x, m):
    r = 1
    for i in range(m):
        r *= x - i
    return r


def starts(n, shift=0):
    """Smallest (a, k) with a, k >= 1 for sigma = 0, 1 (shift = 1: the wrong range n + 2a >= 3k + 2, as a control)."""
    out = []
    for sigma in (0, 1):
        r = 3 - shift + sigma - n
        k = next(k for k in range(1, n) if 3 * k + r >= 2 and (3 * k + r) % 2 == 0)
        out.append(((3 * k + r) // 2, k))
    return out


def poly_row(a, k, L):
    return [2 ** (L - j) * falling(k, j) * falling(a - k + L, L - j) for j in range(L + 1)]


def coeff_row(a, k, L):
    """d -> [z^k] (1+2z)^a Delta."""
    return [2 ** (k - j) * comb(a, k - j) if 0 <= k - j <= a else 0 for j in range(L + 1)]


def h_row(a, k, L):
    """d -> [z^k] (1+2z)^a H, where Delta = (1 - z) H, h_i = d_0 + ... + d_i."""
    c = coeff_row(a, k, L)
    return [sum(c[j:]) for j in range(L + 1)]


def conditions(n, start=0, shift=0):
    """List of (kind, integer row); kind 'value' needs > 0, 'diff' needs >= 0."""
    L = n // 2
    rows = [("value", coeff_row(0, k, L)) for k in range(1, (n - 3 + shift) // 3 + 1)]
    for a0, k0 in starts(n, shift):
        table = [poly_row(a0 + 3 * b, k0 + 2 * b, L) for b in range(start + L + 1)]
        rows += [("value", table[b]) for b in range(start)]
        table = table[start:]
        rows.append(("value", table[0]))
        for _ in range(L - 1):      # the L-th difference is a multiple of sum d_j = Delta(1) = 0
            table = [[y - x for x, y in zip(r, s)] for r, s in zip(table, table[1:])]
            rows.append(("diff", table[0]))
    return rows


def excess_rows(n):
    """Numerator and denominator of  e = H'(1)/H(1) - (n-5)/3,  both times 6."""
    L = n // 2
    den = [-6 * j for j in range(L + 1)]
    num = [-3 * j * (j - 1) + 2 * (n - 5) * j for j in range(L + 1)]
    return num, den


def measures(n, count):
    """Rows (numerator, denominator) of  V * [z^k](1+2z)^a Delta / [z^(k-1)](1+2z)^a H  with V = (2n + 6a)/27.

    V is the variance of the exponent for large n, so all values are on the scale of the excess e; slack 0 for a > 0.
    The last measure is e itself, the limit a -> infinity."""
    L = n // 2
    out = []
    for b in range(count - 1):
        if b == 0:
            a, k = 0, (n - 3) // 3
        else:
            a0, k0 = starts(n)[0]
            a, k = a0 + 3 * (b - 1), k0 + 2 * (b - 1)
        out.append(((a, k), [(2 * n + 6 * a) * x / 27 for x in coeff_row(a, k, L)], h_row(a, k - 1, L)))
    out.append((("inf", "inf"),) + excess_rows(n))
    return out


if __name__ == "__main__":
    n, L = int(sys.argv[1]), int(sys.argv[1]) // 2
    shift = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    cond, meas = conditions(n, shift=shift), measures(n, 8)
    print(n, L, len(cond), len(meas))
    for _, r in cond:
        m = max(map(abs, r)) or 1
        print(" ".join(repr(x / m) for x in r))
    for _, num, den in meas:
        m = max(map(abs, den))
        print(" ".join(repr(x / m) for x in num))
        print(" ".join(repr(x / m) for x in den))
    print("#", " ".join(f"{a},{k}" for (a, k), _, _ in meas))
