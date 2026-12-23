"""Exact check of J_S* (and J*) for one pair, all orders j <= JM in w with the smallest allowed e, Python/numpy, n <= 24.
usage: python3 pruefe_paar.py "T" "S" [JM]      trees as nested tuples of leaf labels 0..n-1"""
import sys
from fractions import Fraction as Fr
from math import factorial
from lib import fitch_all, remove, compact, relabel, cherries, splits

def uc(e, m):
    if m == 0: return Fr(1)
    p = Fr(e)
    for l in range(1, m): p *= 3 * m + e - 2 * l
    return p / factorial(m)

def Dfull(T, S, n):
    t = fitch_all(T, n); s = fitch_all(S, n)
    return [int((s[t == k] - k).sum()) for k in range(n + 1)]

def R_of(D):
    R, a = [], 0
    for k in range(1, len(D)):
        a += D[k]; R.append(Fr(a, 2))
    return R

def coef(R, nn, j, e):  # [w^j] R u^(8-nn) u^e
    return sum(R[i] * uc(3 * i + 8 - nn + e, j - i) for i in range(min(j + 1, len(R))))

def main(Ts, Ss, JM=14):
    T, S = eval(Ts), eval(Ss)
    n = len(splits(T, 64) and [0]) if False else max(max_leaf(T), max_leaf(S)) + 1
    R = R_of(Dfull(T, S, n))
    cT, cS = set(cherries(T, n)), set(cherries(S, n))
    out = []
    for (i, j) in sorted(cT | cS):
        kind = 'common' if (i, j) in cT and (i, j) in cS else ('S' if (i, j) in cS else 'T')
        A, mp = compact(remove(T, {i, j})); B = relabel(remove(S, {i, j}), mp)
        R2 = R_of(Dfull(A, B, n - 2)) if splits(A, n - 2) != splits(B, n - 2) else [Fr(0)] * n
        worst = None
        for jj in range(JM + 1):
            x0 = n - 3 * jj - 6
            e = x0 if x0 >= 0 else (x0 % 2)
            g = coef(R, n, jj, e) - coef(R2, n - 2, jj, e)
            f = coef(R, n, jj, e)
            r = g / f if f else None
            if worst is None or (r is not None and r < worst[0]): worst = (r, jj, e, g)
        print(f'cherry {{{i},{j}}} of {kind}: smallest gain/F over orders 0..{JM} = {float(worst[0]):.4f} at order {worst[1]} (e = {worst[2]}, gain {worst[3]})')

def max_leaf(t):
    return t if isinstance(t, int) else max(max_leaf(t[0]), max_leaf(t[1]))

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 14)
