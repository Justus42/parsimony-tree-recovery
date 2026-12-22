"""Exact check of the edge case A = 3k+1 of BEWEIS.md for 1 <= k <= KMAX: [z^k] Phi(d) > 0 for every partition d of 3k+1
into at least three parts, and [z^k] X_B Phi(1,...,1) > 0 for A >= 3, B >= 3, A+B = 3k+3. Exact integers.

usage: finite_check.py [KMAX]
"""
import sys
from math import comb
from multiprocessing import Pool

import numpy as np


def xs(n, L):
    """X_0..X_n cut off after z^(L-1)"""
    out = [np.zeros(L, np.int64) for _ in range(n + 1)]
    for d in range(1, n + 1):
        for i in range(min(L, (d - 1) // 2 + 1)):
            out[d][i] = comb(d - 1 - i, i) << i
    return out


def multisets(args):
    k, first = args
    A, L = 3 * k + 1, k + 1
    X = xs(A + 1, L)
    # all coefficients are nonnegative and bounded by the values at z = 1, which are at most 2^(3k+1) <= 2^58: no overflow
    TX = [np.array([[x[i - j] if i >= j else 0 for j in range(L)] for i in range(L)]) for x in X]
    TY = [np.zeros((L, L), np.int64) for _ in X]
    for d in range(2, A + 1):
        TY[d][1:] = 2 * TX[d - 1][:-1]
    P = 2**k * (comb(A - k, k) - comb(A - k, k - 1))
    best, count = None, 0

    def rec(rem, mx, m, pi, de, ga, parts):
        nonlocal best, count
        if rem == 0:
            if m >= 3:
                v = P - int(pi[k]) + 2 * int(ga[k])
                count += 1
                if best is None or v < best[0]:
                    best = (v, parts)
            return
        for p in range(min(rem, mx), 0, -1):
            step(rem, p, m, pi, de, ga, parts)

    def step(rem, p, m, pi, de, ga, parts):
        nd = TY[p] @ de + TX[p] @ ga
        ng = TY[p] @ ga
        ng[1:] += (TX[p] @ de)[:-1]
        rec(rem - p, p, m + 1, TX[p + 1] @ pi, nd, ng, parts + (p,))

    one = np.zeros(L, np.int64)
    one[0] = 1
    step(A, first, 0, one, one, np.zeros(L, np.int64), ())
    return k, count, best


def mul(a, b, L):
    r = [0] * L
    for i, x in enumerate(a[:L]):
        for j, y in enumerate(b[: L - i]):
            r[i + j] += x * y
    return r


def ones(k):
    n, L, worst = 3 * k + 3, k + 1, None
    X = [[int(c) for c in x] for x in xs(n, L)]
    for A in range(3, n - 2):
        phi = [a - b for a, b in zip(X[A + 1], [0] + [2 * c for c in X[A]])]
        phi[0] -= 1
        if A % 2 and (A + 1) // 2 < L:
            phi[(A + 1) // 2] += 2
        v = mul(X[n - A], phi, L)[k]
        worst = v if worst is None else min(worst, v)
    return worst


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 19
    jobs = [(k, f) for k in range(kmax, 0, -1) for f in range(1, 3 * k + 2)]
    ok, res = True, {}
    with Pool() as pool:
        for k, c, b in pool.imap_unordered(multisets, jobs):
            r = res.setdefault(k, [0, None])
            r[0] += c
            if b and (r[1] is None or b[0] < r[1][0]):
                r[1] = b
        for k in range(1, kmax + 1):
            c, b = res[k]
            w = ones(k)
            good = b[0] > 0 and (w is None or w > 0)
            ok &= good
            print(f"k={k:2d} A={3 * k + 1}: {c} multisets, minimum {b[0]} at {b[1]}; all ones, B>=3: minimum {w}  {'OK' if good else 'FAILED'}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
