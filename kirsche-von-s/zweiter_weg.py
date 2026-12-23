"""Second, independent count (Python/numpy Fitch over all 2^n colourings) of the low orders of
F(T,S) - F(T-ij, S-ij) for the n = 22 pair from ../kirsche-gegensuche/ergebnisse/check.txt and the cherry {0,18} of S.
Shows that J_S without range bound (every order in w) fails: order 1 is -1."""
from fractions import Fraction as Fr
from math import factorial
import numpy as np
from lib import fitch_all, remove, compact

def parse(s):
    return eval(s)

def D_low(T, S, n, K):
    t = fitch_all(T, n); s = fitch_all(S, n)
    return [int((s[t == k] - k).sum()) for k in range(K + 1)]

def uc(e, m):
    if m == 0: return Fr(1)
    p = Fr(e)
    for l in range(1, m): p *= 3 * m + e - 2 * l
    return p / factorial(m)

def Fw(D, n, K):
    R, a = [], 0
    for k in range(1, K + 1):
        a += D[k]; R.append(Fr(a, 2))
    return [sum(R[i] * uc(3 * i + 8 - n, j - i) for i in range(j + 1)) for j in range(K)]

T = parse("(21, ((((((((0, 1), 18), 7), 8), 6), 12), 9), ((((((((((((2, 3), 17), 11), 19), 14), 10), 15), 13), 16), 5), 4), 20)))")
S = parse("(21, ((9, (12, (6, ((7, (((((3, 2), 1), (0, 18)), (11, 17)), (14, 19))), 8)))), (((((13, (10, 15)), 16), 5), 4), 20)))")
n, K = 22, 2
F = Fw(D_low(T, S, n, K), n, K)
print('F orders 0,1:', [str(x) for x in F])
for (i, j) in [(0, 18), (0, 1)]:
    A, mp = compact(remove(T, {i, j})); B = __import__('lib').relabel(remove(S, {i, j}), mp)
    F2 = Fw(D_low(A, B, n - 2, K), n - 2, K)
    print(f'cherry {{{i},{j}}} (of {"S" if (i, j) == (0, 18) else "T"}): gain orders 0,1 =', [str(F[q] - F2[q]) for q in range(K)])
