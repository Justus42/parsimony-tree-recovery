"""Test of P_k > D * c_(k-1) >= N_k (schranke-5k/BEWEIS.md, sections 4 and 9) for very large pairs.

table    exact P/c, N/c and excess for the chain of a 7-leaf gadget, at and above n = 3k+3
others   the largest N/c: one NNI move (always 1) and two NNI moves (non-neighbour)
verify   recount of the decisive pairs with verify_chain.py (other method, no shared code)
plus6    the chain at n = 3k+6, slow, only on request
gauss    heuristic: (t, s) as bivariate normal with variance 2n/27 and correlation rho
"""
import sys
from fractions import Fraction as F
from math import comb, erf, exp, pi, sqrt
import chain
import verify_chain

G = ((5, (3, 4)), (2, ((6, 0), 1)))
H = ((3, 1), ((5, 0), (6, (2, 4))))
Q, R = ((0, 1), (2, 3)), ((0, 2), (1, 3))          # an NNI move inside a gadget of four leaves


def table():
    for m in (12, 18, 24, 27, 30, 36, 48, 60):
        n, J = chain.joint([(G, H)] * m)
        row = []
        for r in (3, 6, 9):
            k = (n - r) // 3
            P, c, N, A = chain.pcn(J, k)
            assert A == (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k
            row.append(f"n=3k+{r}: k={k} P/c={float(F(P, c)):.4f} N/c={float(F(N, c)):.4f} E/|A_k|={float(F(P - N, A)):.4f}")
        print(f"n={n}  " + " | ".join(row), flush=True)


def plus6():
    for m in (90, 111):
        n, J = chain.joint([(G, H)] * m)
        k = (n - 6) // 3
        P, c, N, _ = chain.pcn(J, k)
        print(f"n={n} = 3k+6: k={k} P/c={float(F(P, c)):.4f} N/c={float(F(N, c)):.4f}", flush=True)


def swaps(n, count):
    m = n // 4
    at = {(i + 1) * m // (count + 1) for i in range(count)}
    return [(Q, R) if i in at else (Q, Q) for i in range(m)]


def others():
    for n in (60, 120, 180, 252):
        row = []
        for count in (1, 2):
            _, J = chain.joint(swaps(n, count))
            P, c, N, _ = chain.pcn(J, n // 3 - 1)
            row.append(f"{count} NNI: P/c={float(F(P, c)):.4f} N/c={float(F(N, c)):.4f}")
        print(f"n={n} k={n // 3 - 1}  " + " | ".join(row), flush=True)


def verify():
    for name, gadgets in (("chain", [(G, H)] * 2), ("chain", [(G, H)] * 6), ("chain", [(G, H)] * 30), ("chain", [(G, H)] * 36),
                          ("one NNI", swaps(252, 1)), ("two NNI", swaps(252, 2))):
        n, J = chain.joint(gadgets)
        k = (n - 3) // 3
        a = chain.pcn(J, k)[:3]
        b = verify_chain.pcn([(g, h, len(chain.leaves(g))) for g, h in gadgets], k)
        assert a == b
        print(f"{name} ({n},{k}): both programs agree; P - c < 0: {a[0] < a[1]}, N - c = 0: {a[2] == a[1]}, "
              f"T better: {a[0] > a[2]}, P/c={float(F(a[0], a[1])):.6f}, N/c={float(F(a[2], a[1])):.6f}", flush=True)


def gauss():
    cdf = lambda x: .5 * (1 + erf(x / sqrt(2)))
    pdf = lambda x: exp(-x * x / 2) / sqrt(2 * pi)

    def ratio(h, r):                                # P/c at h standard deviations below the mode
        s, mu = sqrt(1 - r * r), h * (1 - r)
        P = pdf(h) * (mu * cdf(mu / s) + s * pdf(mu / s))
        c = sum(pdf(h + x) * cdf((h - r * (h + x)) / s) for x in ((i + .5) / 250 for i in range(2000))) / 250
        return P / c
    for r in (0, .2, .374, .6, .8, .9):
        lo, hi = 0, 3
        for _ in range(40):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if ratio(mid, r) < 1 else (lo, mid)
        print(f"rho={r}: P/c at the mode {ratio(0, r):.4f}; P < c predicted for n < 3k + {3 * lo * sqrt(2 / 27):.3f} sqrt(n) - 0.5, "
              f"on n = 3k+3 from n ~ {(7 / 6 / lo)**2 * 13.5:.0f}")


if __name__ == "__main__":
    for part in sys.argv[1:] or ("table", "others", "verify", "gauss"):
        print(f"== {part}")
        globals()[part]()
