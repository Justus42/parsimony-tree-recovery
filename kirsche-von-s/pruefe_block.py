"""Exact (Fractions) check of the block step for one pair and one set B of removed leaves:
prints [w^j] (F(T,S) - F(T-B,S-B)) u^e for j = 0..JM, e = max(0, n-3j-6).  Second program (Python/numpy Fitch).
usage: python3 pruefe_block.py "T" "S" "i,j,..." JM"""
import sys
from fractions import Fraction as Fr
from pruefe_paar import Dfull, R_of, coef, max_leaf
from lib import remove, compact, relabel, splits

T, S = eval(sys.argv[1]), eval(sys.argv[2])
B = set(int(x) for x in sys.argv[3].split(','))
JM = int(sys.argv[4])
n = max(max_leaf(T), max_leaf(S)) + 1
R = R_of(Dfull(T, S, n))
A, mp = compact(remove(T, B)); C = relabel(remove(S, B), mp)
m = n - len(B)
R2 = R_of(Dfull(A, C, m)) if splits(A, m) != splits(C, m) else [Fr(0)] * n
print('smaller pair:', A, '|', C)
for j in range(JM + 1):
    e = max(0, n - 3 * j - 6)
    g = coef(R, n, j, e) - coef(R2, m, j, e)
    print(j, e, g, float(g / coef(R, n, j, e)))
