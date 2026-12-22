"""Rigorous lower bound for M(14)/4^15 = 2 int_0^0.4 (y^2/2) (1+4y^2)^-15 dy and for M(15)/4^16 / (M(14)/4^15), integer arithmetic only."""
from fractions import Fraction as Q
N, ONE = 4000, 10**40
def sums(e):
    lo = hi = 0
    for i in range(N):
        a2, b2 = Q(4 * i * i, 100 * N * N) * 4, Q(4 * (i + 1) ** 2, 100 * N * N) * 4  # (0.4 i/N)^2
        fa, fb = 1 / (1 + 4 * a2), 1 / (1 + 4 * b2)
        pa = -(-fa.numerator * ONE // fa.denominator); pb = fb.numerator * ONE // fb.denominator
        x = y = ONE
        for _ in range(e):
            x = x * pb // ONE; y = -(-y * pa // ONE)
        lo += x * a2.numerator // a2.denominator
        hi += -(-y * b2.numerator // b2.denominator)
    return Q(lo * 2, 5 * N * ONE), Q(hi * 2, 5 * N * ONE)
l14, h14 = sums(15)
l15, _ = sums(16)
print("M(14)/4^15 in [%.6e, %.6e], growth factor >= %.5f" % (l14, h14, l15 / h14))
