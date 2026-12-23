"""Largest known quotients sum W / lead at k = floor((n-3)/3) for several families of pairs."""
from fractions import Fraction
from nested import *
from move import move
from interchange import quotient
c2 = ('o', 'o'); c3 = (c2, 'o'); c4 = (c2, c2)
def f(a, b): return "%.2f" % float(Fraction(b, a)) if a else "T=S"
def fat(d):                      # caterpillar of cherries
    t = c2 if d % 2 == 0 else c3; d -= leaves(t)
    for _ in range(d//2): t = (t, c2)
    return t
print("A. one interchange, blocks 2, 2, n-6, 2, long block of three shapes")
for nm, g in (("caterpillar", cat), ("caterpillar of cherries", fat), ("balanced", bal)):
    print(" ", nm, [(n, f(*quotient([c2, c2, g(n-6), c2], n, [(n-3)//3])[0])) for n in (9, 12, 15, 18, 24, 39, 60, 120, 240, 360)])
print("B. one block moves from one end of a common chain to the other (block, chain unit)")
U = {'1': 'o', '2': c2, '3': c3, '4': c4}
for x in U:
    for u in U:
        r = []
        for n in (15, 24, 36, 60, 120):
            m, rest = divmod(n-leaves(U[x]), leaves(U[u])); q = move(U[x], [U[u]]*(m//2) + ['o']*rest + [U[u]]*(m-m//2)); r.append((n, f(*q[1][0][1:])))
        print("  block", x, "unit", u, r)
print("C. many small places: M blocks, each rearranged inside, joined as a caterpillar or balanced")
K = {'((a,b),(c,d)) leaves': ('x', X, Y, ['o']*4), '((a,b),c) leaves': ('x', A, B, ['o']*3), '((a,b),c) cherries': ('x', A, B, [c2]*3), '((a,b),(c,d)) cherries': ('x', X, Y, [c2]*4)}
def border(L, R): n, q = quot(L, R); return n, f(*q[0][1:])
def balanced(b, M): return b if M == 1 else (balanced(b, (M+1)//2), balanced(b, M//2))
for nm, b in K.items():
    r, s = [], []
    for M in (2, 3, 4, 6, 8, 12, 16, 24):
        t = b
        for _ in range(M-2): t = (t, b)
        r.append(border(t, b)); s.append(border(balanced(b, (M+1)//2), balanced(b, M//2)))
    print("  ", nm, "caterpillar", r); print("  ", nm, "balanced", s)
