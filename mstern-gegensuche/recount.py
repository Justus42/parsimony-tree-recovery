"""Second, independent recount of the tight pairs found by attack.cpp: path packing (Menger, ../dreierschritt-gegensuche/menger.py), integers only.
stdin lines: "M T S leaf" or "X T S i j".  Range M: n+2a >= 3k+2, range X: n+2a >= 3k+3; k = 1..K, a = smallest and smallest+1.  usage: recount.py K < cases.txt"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'dreierschritt-gegensuche'))
from fractions import Fraction as F
from menger import adv, without, names, A
def inserts(t, sub):
    """all trees with sub attached inside t or on the edge above t"""
    yield (t, sub)
    if type(t) is tuple:
        for q in (0, 1):
            for u in inserts(t[q], sub): yield (u, t[1]) if q == 0 else (t[0], u)
def edges(S, sub):
    """sub on every edge of the unrooted tree S (the two root edges are one edge)"""
    a, b = S
    yield ((a, b), sub)
    for q in (0, 1):
        if type(S[q]) is tuple:
            for r in (0, 1):
                for u in inserts(S[q][r], sub): v = (u, S[q][1]) if r == 0 else (S[q][0], u); yield (v, b) if q == 0 else (a, v)
def main():
    K = int(sys.argv[1]); bad = 0
    for line in sys.stdin:
        w = line.split()
        if not w: continue
        T, S = eval(w[1]), eval(w[2]); X = tuple(map(int, w[3:])); n = len(names(T)); D, E = adv(T, S, ()), adv(T, S, X); r = 2 if w[0] == 'M' else 3; rows = []
        U = [] if w[0] == 'M' else [adv(T, u, ()) for u in edges(without(S, X), X)]
        if U: assert len(U) == 2 * (n - 2) - 3
        for k in range(1, K + 1):
            a0 = max(0, (3 * k + r + 1 - n) // 2)
            for a in (a0, a0 + 1):
                if w[0] == 'M': g, h = A(D, k, a) - A(E, k, a), A(E, k, a)
                else: e = A(E, k, a + 1); g, h = A(D, k, a) - e, min(A(u, k, a) - e for u in U)
                bad += g < 0 or (w[0] == 'X' and 2 * g < h)
                if h > 0: rows.append((F(g, h), k, a, g, h))
        m = min(x for x in rows if x[1] >= 2); print(w[0], 'n =', n, 'removed', X, '| smallest gain/%s for k >= 2: %.6f = %d/%d at (k,a) = (%d,%d)' % ('A(T-i,S-i)' if w[0] == 'M' else 'min_f G(T,U_f)', float(m[0]), m[3], m[4], m[1], m[2]))
    print('violations:', bad)
if __name__ == '__main__': main()
