"""Rows for ../kleine-bloecke/search.cpp that test P+ in floating point: [w^k] of H u^(5-n), k < 40, and the slope.

usage: python3 p_plus_rows.py nmin nmax out     (H = 2zR; the search multiplies each row with the coefficients of H)
"""
import math
import struct
import sys
from fractions import Fraction

from nonneg import U

K = 40
lo, hi = int(sys.argv[1]), int(sys.argv[2])
with open(sys.argv[3], 'wb') as f:
    for n in range(lo, hi + 1):
        pw = [[Fraction(U(3 * j + 5 - n, k), math.factorial(k)) for k in range(K)] for j in range(n // 2 + 2)]
        for L in range(1, n // 2 + 2):
            rows = [[pw[j][k - j] if k >= j else Fraction(0) for j in range(L)] for k in range(1, K)]
            rows = [r for r in rows if any(r)] + [[Fraction(3 * j - n + 5) for j in range(L)]]
            f.write(struct.pack('iii', n, L, len(rows)))
            for r in rows:
                t = max(map(abs, r)) or 1
                f.write(struct.pack('%dd' % L, *[float(x / t) for x in r]))
