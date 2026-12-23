"""Closed form of the smallest neighbour excess at n = 3k+3, and exact families for large k.

nni(a,b,c,d,k) = 2 (q_(k-1) - q_(k-2)) with q = P(a)P(b)P(c)P(d) (ZIEL.md), P(1) = P(2) = 1,
[z^j] P(b) = 2^j C(b-1-j, j).  For (2,2,2,3k-3):  2 (2^(k-1) C(2k-3,k-1) - 2^(k-2) C(2k-2,k-2))
= 2^(k-1) (C(2k-2,k-1) - C(2k-2,k-2)) = 2^(k-1) Cat(k-1), Cat = Catalan numbers."""
import sys
from fractions import Fraction as F
from math import comb
sys.path.insert(0, "../gegensuche")
import numpy as np
from blocks import P, _mul, block, change_counts, nni, states  # noqa


def emin(k):
    return 2**(k - 1) * comb(2 * k - 2, k - 1) // k


def size_A(n, k):
    return (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k


def excess(t, u, z, k):
    s = states(len(z))
    lt, lu = change_counts(t, s).astype(int), change_counts(u, s).astype(int)
    mixed = ((s == 3) * (1 << np.arange(len(z)))[:, None]).sum(axis=0)
    total = 0
    for m in range(1 << len(z)):
        at = (mixed == m) & (lt != lu)
        if at.any():
            poly = [1]
            for i in range(len(z)):
                poly = _mul(poly, block(z[i])[m >> i & 1])
            total += sum(int(b - a) * poly[k - a] for a, b in zip(lt[at], lu[at]) if 0 <= k - a < len(poly))
    return 2 * total


if __name__ == "__main__":
    for b in range(1, 40):
        p = list(P(b)); assert all((p[j] if j < len(p) else 0) == (2**j * comb(b - 1 - j, j) if b - 1 - j >= 0 else 0) for j in range(25))
    for k in range(2, 200):
        n = 3 * k + 3
        assert nni(2, 2, 2, n - 6, k) == emin(k)
        assert F(emin(k), size_A(n, k)) == F(k + 3, 24 * (4 * k * k - 1))
    print("emin(k) = 2^(k-1) Cat(k-1) and emin/|A_k| = (k+3) / (24 (4k^2-1)): checked for k = 2..199")
    for k in range(2, 21):
        n = 3 * k + 3
        v = sorted((nni(a, b, c, n - a - b - c, k), (a, b, c, n - a - b - c)) for a in range(1, n // 4 + 1) for b in range(a, n // 3 + 1)
                   for c in range(b, n // 2 + 1) if n - a - b - c >= c)
        assert v[0] == (emin(k), (2, 2, 2, n - 6)) and v[1][0] > v[0][0]
        if k % 5 == 0:
            print(f"k={k}: all NNI sizes, smallest (2,2,2,{n - 6}), second smallest {v[1][1]} with {float(F(v[1][0], v[0][0])):.4f} emin")
    print("(2,2,2,n-6) is the unique minimum over all NNI neighbours for k = 2..20")
    for k in range(3, 200):                                  # relative lead E_k / h_(k-1) = q_(k-1)/q_(k-2) - 1
        q = lambda j, n=3 * k + 3: 2**j * comb(n - 7 - j, j)          # P(2)^3 P(n-6) = P(n-6)
        assert F(q(k - 1), q(k - 2)) - 1 == F(1, k - 1)
    for k in range(3, 16):
        n, low = 3 * k + 3, []
        for a in range(1, n // 4 + 1):
            for b in range(a, n // 3 + 1):
                for c in range(b, n // 2 + 1):
                    if n - a - b - c >= c:
                        p = [1]
                        for x in (a, b, c, n - a - b - c):
                            p = _mul(p, list(P(x)))
                        p += [0] * k
                        if p[k - 2]:
                            low.append((F(p[k - 1], p[k - 2]) - 1, (a, b, c, n - a - b - c)))
        low.sort()
        assert low[0] == (F(1, k - 1), (2, 2, 2, n - 6)) and low[1][0] > low[0][0]
    print("relative lead of (2,2,2,n-6) is 1/(k-1) for k = 3..199, unique smallest among all NNI sizes for k = 3..15")
    reg = ((((0, 1), 2), 3), 4), ((1, 2), (3, (4, 0)))               # moved part 0 over two edges
    ends = ((((((0, 1), 2), 3), 4), 5), 6), ((((((0, 2), 1), 3), 5), 4), 6)   # one NNI at each end
    for k in (3, 5, 8, 13, 25, 50, 100):
        n = 3 * k + 3
        a = F(excess(*reg, [2, 2, 2, 2, n - 8], k), emin(k))
        b = F(excess(*ends, [2, 2, 2, n - 12, 2, 2, 2], k), emin(k)) if n > 12 else None
        print(f"k={k}: regrafting over two edges (2;2,2,2,n-8): {a} emin; an NNI at both ends (2,2,2,n-12,2,2,2): {float(b) if b else '-'} emin", flush=True)
