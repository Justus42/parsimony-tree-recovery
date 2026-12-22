"""Lemma T of BEWEIS.md: for k >= K0 the rest of the contour is smaller than the part controlled by Lemma K.

Everything is divided by 2^k 4^(k+1) / (2 pi). Checked at k = K0 together with the ratio conditions that carry it to all k > K0.
"""
import sys
from math import comb

import numpy as np

from balls import Cell
from kernel_check import C, D, Y0, Y1

K0 = 20
PATH = [-0.5 + 1j * Y0, 0.1 + 0.55j, 0.5 + 0j]
NSEG = 1500


def crude(k):
    """P / 2^(3k+1) with P = 2^(k+1) binom(2k+1,k)/(k+2)"""
    return comb(2 * k + 1, k) / 4**k / (k + 2)


def m_limit(k):
    """least m with (3/4)^m < P/2^(3k+1): from there on step 1 of the proof works"""
    m = 1
    while 0.75**m >= crude(k) * (1 - 1e-9):
        m += 1
    return m


def a_limit(k):
    """least A with 1.5 * 2^(3k+3-A) < P (all-ones family)"""
    a = 1
    while 6 * 0.5**a >= crude(k) * (1 - 1e-9):
        a += 1
    return a


def main_part(k):
    """lower bound of 2 int_0^Y0 C y^2 (1+4y^2)^(-k-1) dy, minus the loss from the value at y = 0"""
    y = np.linspace(0, Y0, 20001)
    h = Y0 / 20000
    s = 2 * C * float((y[:-1] ** 2 * (1 + 4 * y[1:] ** 2) ** (-k - 1.0)).sum()) * h * (1 - 1e-9)
    return s, 3 * 2.0 ** (-3 * k - 1) * 2 * Y1


def main():
    k = K0
    M, loss = main_part(k)
    ml, al = m_limit(k), a_limit(k)
    tail_m = np.zeros(ml)  # index m
    tail_a = np.zeros(al)
    worst_ratio = 0.0
    for a, b in zip(PATH, PATH[1:]):
        for i in range(NSEG):
            mid, rad = a + (b - a) * (i + 0.5) / NSEG, abs(b - a) / NSEG / 2 * (1 + 1e-9)
            c = Cell(mid, rad, D)
            q, u, w = float(c.q[0].hi()), c.u[0], c.w[0]
            W = 4 * float(c.q[0].lo()) * float(u.lo())  # lower bound of 4|q(1+q)|
            weight = 2 * 2 * rad * W ** (-k - 1.0)  # both halves of the contour
            rp, r1, r2 = c.rho
            for m in range(3, ml):
                g = float(c.c1[0].hi()) * rp**m + float(c.c2[0].hi()) * (r1**m + r2**m)
                tail_m[m] += weight * g
            uh, wh, ul, wl = float(u.hi()), float(w.hi()), float(u.lo()), float(w.lo())
            for A in range(3, al):
                eta = (q / 2) ** ((A - 1) / 2)  # not needed for even A, kept so that the bound is monotone in A
                num = 1 + 2 * q + 2 * q ** (A + 1) + q ** (A + 2) + wh * (uh ** (A + 1) + q * eta)
                tail_a[A] += weight * num / (wl * ul**3)
            worst_ratio = max(worst_ratio, max(1.0, rp, r1, r2, uh) / W)
    M1, _ = main_part(k + 1)
    y = np.linspace(0, Y0, 20001)
    upper = 2 * C * float((y[1:] ** 2 * (1 + 4 * y[:-1] ** 2) ** (-k - 1.0)).sum()) * Y0 / 20000 * (1 + 1e-9)
    grow = M1 / upper  # lower bound of main(K0+1)/main(K0); the quotient increases with k
    ok = tail_m.max() * (1 + 1e-9) + loss < M and tail_a.max() * (1 + 1e-9) < M and worst_ratio < grow and grow > 0.125
    print(f"k0={k}: parts 3..{ml - 1}, all-ones A 3..{al - 1}")
    print(f"main part >= {M:.3e}, loss at y=0 {loss:.1e}, largest tail {tail_m.max():.3e} (parts), {tail_a.max():.3e} (all ones)")
    print(f"per step in k: tail factor <= {worst_ratio:.4f}, main factor >= {grow:.4f}")
    # crude(k+1)/crude(k) = (2k+3)/(2k+6) >= 3/4 for k >= 3, so m_limit and a_limit grow by at most 1 per step
    print("OK" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
