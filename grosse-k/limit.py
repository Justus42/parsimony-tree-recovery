"""Exact limit k -> infinity at n = 3k + 3 + r for tree pairs that differ in a bounded part.

Setting: T and T' arise from trees t, t' on m leaves by the same substitution of leaves by
blocks. Small blocks have fixed size, at least one block is infinite (grows with n).

Derivation. A block with b leaves is described by U_b(z) (Fitch set {0}, same for {1}) and
B_b(z) (Fitch set {0,1}), z marking changes: U_(b+1) = U_b + B_b, B_(b+1) = 2 z U_b. The step has
the eigenvalues (1 +- S)/2 with S = sqrt(1 + 8z); hence for b -> infinity, up to the term with the
smaller eigenvalue,   U_b = L^b / S,  B_b = (L - 1) L^b / S,  L = (1 + S)/2.
So sum_k E_k z^k = f(z) L(z)^N, N = n - (sum of small sizes), f explicit, f(1) = 0 because both trees
have equally many characters for every number of changes. With z = exp(x), f = f1 x + f2 x^2 + ...,
and L(exp(x))^N having mean N/3, variance 2N/27, third cumulant -2N/81, hence mode N/3 + 1/6:
    n E_k / |A_k|  ->  (27/2) (f1 (k - mode) - f2) / 2^(sum of small sizes).
E changes sign at k* = mode + f2/f1. "slack" = k* - k: how far k could still be raised (r = 0:
from the edge of the conjecture) before T' wins, for infinitely large trees. slack <= 0 for some
pair would refute the conjecture for large k.
"""
import sys
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, "../gegensuche")
from blocks import all_trees, automorphisms, block, change_counts, edge_views, leaves, shapes, splits, states  # noqa

INFTY = 0                        # code of an infinite block


def smul(a, b):
    return (a[0] * b[0], a[0] * b[1] + a[1] * b[0], a[0] * b[2] + a[1] * b[1] + a[2] * b[0])


S = (F(3), F(4, 3), F(10, 27))   # sqrt(1 + 8 e^x) up to x^2
assert smul(S, S) == (9, 8, 4)   # 1 + 8 e^x
_i = F(1, 3)
IS = (_i, -S[1] * _i**2, S[1]**2 * _i**3 - S[2] * _i**2)
assert smul(S, IS) == (1, 0, 0)
LM1 = (S[0] / 2 - F(1, 2), S[1] / 2, S[2] / 2)


def series(b):
    if b == INFTY:
        return IS, smul(LM1, IS)
    return tuple((F(sum(p)), F(sum(j * c for j, c in enumerate(p))), F(sum(j * j * c for j, c in enumerate(p)), 2))
                 for p in block(b))


def exact(t, u, sizes, r=0):
    """(limit of n E_k/|A_k|, slack) as fractions, at n = 3k+3+r."""
    s = states(len(sizes))
    lt, lu = change_counts(t, s).astype(int), change_counts(u, s).astype(int)
    f = [F(0)] * 3
    ser = [series(b) for b in sizes]
    for j in np.nonzero(lt != lu)[0]:
        l, d = int(lt[j]), int(lu[j] - lt[j])
        q = (F(1), F(l), F(l * l, 2))
        for i, x in enumerate(s[:, j]):
            q = smul(q, ser[i][1 if x == 3 else 0])
        f = [a + 2 * d * b for a, b in zip(f, q)]
    assert f[0] == 0
    small = sum(sizes)
    off = F(small, 3) - F(7, 6) - F(r, 3)      # k - mode
    return F(27, 2) * (f[1] * off - f[2]) / 2**small, f[2] / f[1] - off


if __name__ == "__main__":
    # check against exact finite numbers: neighbour (2,2,2,n-6) and the 5-block pattern of
    # gegensuche/BERICHT.md; control: one leaf less than n = 3k+3 the neighbour must win
    from math import comb
    from blocks import _mul, nni

    def excess(t, u, z, k):
        """Exact finite excess for block sizes z (same formula as gegensuche/limit_ratio.py)."""
        s = states(len(z))
        lt, lu = change_counts(t, s).astype(int), change_counts(u, s).astype(int)
        total = 0
        for m in range(1 << len(z)):
            poly = [1]
            for i in range(len(z)):
                poly = _mul(poly, block(z[i])[m >> i & 1])
            at = (((s == 3) * (1 << np.arange(len(z)))[:, None]).sum(axis=0) == m) & (lt != lu)
            total += sum(int(b - a) * poly[k - a] for a, b in zip(lt[at], lu[at]) if 0 <= k - a < len(poly))
        return 2 * total

    t4, u4 = ((0, 1), (2, 3)), ((0, 2), (1, 3))
    t5, u5 = ((((0, 1), 3), 4), 2), ((0, 4), (1, (3, 2)))
    print("limit neighbour (2,2,2,oo): G, slack =", *exact(t4, u4, [2, 2, 2, 0]),
          "| pattern (oo,2,oo,1,2):", *exact(t5, u5, [0, 2, 0, 1, 2]))
    for r in (0, -1):
        for n in (30, 90, 300, 900):
            n += r
            k = (n - 3 - r) // 3
            A = (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k
            h = (n - 5) // 2
            v, w = excess(t4, u4, [2, 2, 2, n - 6], k), excess(t5, u5, [h, 2, n - 5 - h, 1, 2], k)
            assert v == nni(2, 2, 2, n - 6, k)
            print(f"n={n} = 3k{3 + r:+d}: n E/|A_k| neighbour {float(F(n * v, A)):.5f}, pattern {float(F(n * w, A)):.5f}")
    print("control n = 3k+2, limit neighbour (2,2,2,oo): G, slack =", *exact(t4, u4, [2, 2, 2, 0], r=-1), "(must be negative)")
