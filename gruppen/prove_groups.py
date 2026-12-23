"""Theorem C, step 1: F_j >= 0 for every group with m arms, m <= 8 (BEWEIS.md, section 5).  Exact, all orders in w.

For every pair T_v != S_v on m arms, every arm U and all sizes 1, 2 of the other arms:
    (l_x X_n + l_y Y_n) u^(8-N)  -  LAMBDA * sum_(s,t) C_s |l_(s,t)| w^t M_e(u) Y_n u^(1-n)   >= 0,      n = 5, 6, 7,
where N = n + D, D = number of leaves of the other arms, e = 3t + 7 - D, M_e = u^e for e >= 0 and 1 + |e|(u-1) for
e < 0, and C_s are the constants of BALL at weight 1.  So L(U) u^(8-N) >= 0 for every U in BALL * LAMBDA.

usage: python3 prove_groups.py m [part parts]
"""
import json
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

from group import HERE, functionals, pairs
from certify import UNIT, ladd, laurent, scale                                             # viele-tausche
from model import X, Y
from nonneg import prove

LAMBDA = Fraction(1, 11)
SIZES = (5, 6, 7)                                   # n -> n-2, n-3 reduces every n >= 5 to these
with open(os.path.join(HERE, '..', 'viele-tausche', 'ergebnisse', 'constants.json')) as f:
    BALL = [tuple(h) for h in json.load(f)]
C = [max(h[4] for h in BALL if h[0] == s and h[2:4] == ('Y', 1)) for s in 'qab']            # unit 1/1024


def majorant(e):
    """[(coefficient, exponent)] of M_e"""
    return [(1, e)] if e >= 0 else [(1 + e, 0), (-e, 1)]


def check_majorants(lowest):
    """M_e - u^e >= 0 and M_e + u^e >= 0"""
    for e in range(lowest, 0):
        for g in (1, -1):
            F = {e: g}
            for c, i in majorant(e):
                F[i] = F.get(i, 0) + c
            assert prove(F) is not None, e


def tables(m, D, n):
    """integer rows over the exponents LOW...; all rows have the same power of 2 as denominator"""
    J, N = 2 * m - 2, n + D
    rows = []
    for p in (X(n), Y(n)):                          # z^j X_n u^(8-N), z^j Y_n u^(8-N)
        rows.append([scale(laurent([0] * j + p, 8 - N), LAMBDA.denominator * UNIT) for j in range(J)])
    pert = []                                       # w^j M_e Y_n u^(1-n) = z^j u^(-3j) M_e Y_n u^(1-n)
    for j in range(J):
        F = ({}, 0)
        for c, i in majorant(3 * j + 7 - D):
            F = ladd(F, laurent([0] * j + Y(n), 1 - n - 3 * j + i), c)
        pert.append(scale(F, -LAMBDA.numerator))
    rows.append(pert)
    every = [F for r in rows for F in r]
    k = max(F[1] for F in every)
    low, high = min(min(F[0]) for F in every if F[0]), max(max(F[0]) for F in every if F[0])
    A = np.zeros((3, J, high - low + 1), dtype=np.int64)
    for a in range(3):
        for j in range(J):
            for e, v in rows[a][j][0].items():
                assert abs(v) << (k - rows[a][j][1]) < 2 ** 62
                A[a, j, e - low] = v << (k - rows[a][j][1])
    return low, A


TAB = {}


def job(pair):
    T, S, m = pair
    count, bad, worst = 0, [], 0
    for arm, L in functionals(T, S, m):
        for q in range(len(L)):
            D = m - 1 + bin(q).count('1')
            l = L[q]
            P = np.array(C) @ np.abs(l[2:])
            for n in SIZES:
                if (m, D, n) not in TAB:
                    TAB[m, D, n] = tables(m, D, n)
                low, A = TAB[m, D, n]
                size = np.abs(l[0]).astype(float) @ np.abs(A[0]).astype(float) + np.abs(l[1]).astype(float) @ np.abs(
                    A[1]).astype(float) + P.astype(float) @ np.abs(A[2]).astype(float)
                assert size.max() < 2. ** 62                                            # no overflow
                v = l[0] @ A[0] + l[1] @ A[1] + P @ A[2]
                k0 = prove({low + i: int(c) for i, c in enumerate(v) if c})
                count += 1
                if k0 is None:
                    bad.append((T, S, arm, q, n))
                else:
                    worst = max(worst, k0)
    return count, bad, worst


def main():
    m = int(sys.argv[1])
    part, parts = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 2 else (0, 1)
    check_majorants(7 - 2 * (m - 1))
    todo = [(T, S, m) for T, S in pairs(m)][part::parts]
    t0 = time.time()
    with Pool() as pool:
        r = list(pool.imap_unordered(job, todo, chunksize=1))
    bad = [b for x in r for b in x[1]]
    print('m = %d, part %d of %d: %d pairs, %d inequalities with LAMBDA = %s, not proved: %d, largest k0 %d' % (
        m, part, parts, len(todo), sum(x[0] for x in r), LAMBDA, len(bad), max(x[2] for x in r)), flush=True)
    print('   %.0f s' % (time.time() - t0), file=sys.stderr)
    for b in bad[:5]:
        print('  ', b)
    return not bad


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
