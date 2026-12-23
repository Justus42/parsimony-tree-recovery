"""Distance 3: i and j hang in S at the two ends of one inner edge (S = (i,(j,W_B)) with W_A on the other side), and U is the
tree with the cherry (i,j) on the edge f of S° between W_A and W_B (one NNI from S).  Then exactly
    X_f = Delta(T,S) - Delta(T,U) = sum_y z^{l(y,T°)} ( [m_A = m_B != 0] z^{[sigma_e(y) = m_A]} - z [m_A = -m_B != 0] ),
m_A, m_B = Fitch messages of W_A, W_B (rooted at f, in S°), sigma_e(y) = message of T° at the cherry edge e.
This script checks the formula against direct counting.  Usage: python3 dist3.py  (built-in examples, random ones)"""
import random, sys
import numpy as np
from lib import fitch_all, remove, leaves, cherries, splits, random_tree
from xcheck import poly
def msg(L, bit, n):
    """message of a rooted subtree from L = lengths of (subtree + leaf `bit`), colouring index x: + if colour 0 cheaper"""
    x = np.arange(1 << n); base = x & ~(1 << bit)
    a, b = L[base], L[base | (1 << bit)]
    return np.where(a < b, 1, np.where(a > b, -1, 0))
def check(T, WA, WB, i, j, n):
    S = (WA, (i, (j, WB)))            # i next to W_A, j next to W_B: distance 3
    U = ((WA, WB), (i, j))
    t = fitch_all(T, n); s = fitch_all(S, n); u = fitch_all(U, n)
    X = poly(t, s - u, n + 2)
    t0 = fitch_all(remove(T, {i, j}), n)
    x = np.arange(1 << n); y = x & ~((1 << i) | (1 << j))
    tcc0, tcc1 = t[y], t[y | (1 << i) | (1 << j)]
    sig = np.where(tcc0 < tcc1, 1, np.where(tcc0 > tcc1, -1, 0))
    mA = msg(fitch_all((WA, i), n), i, n)[y]; mB = msg(fitch_all((WB, i), n), i, n)[y]
    agree = (mA == mB) & (mA != 0); dis = (mA == -mB) & (mA != 0)
    F = np.zeros(n + 3, dtype=object)
    for k in range(n + 1):
        sel = (t0 == k) & (x == y)            # one representative per y
        F[k] += int((agree & sel & (sig != mA)).sum())
        F[k + 1] += int((agree & sel & (sig == mA)).sum()) - int((dis & sel).sum())
    return list(X[:n + 2]) == list(F[:n + 2]), X
if __name__ == "__main__":
    ok = 0; r = random.Random(1)
    for trial in range(200):
        n = r.randint(6, 11); T = random_tree(n, r)
        i, j = r.choice(cherries(T, n))
        rest = [l for l in range(n) if l not in (i, j)]; r.shuffle(rest); c = r.randint(1, len(rest) - 1)
        def rt(L):
            L = list(L)
            while len(L) > 1:
                a, b = r.sample(range(len(L)), 2); p, q = L[a], L[b]; L = [v for k, v in enumerate(L) if k not in (a, b)] + [(p, q)]
            return L[0]
        good, _ = check(T, rt(rest[:c]), rt(rest[c:]), i, j, n); ok += good
    print("formula = direct count in", ok, "of 200 random cases")
    T = eval("(0,(((((1,((3,8),12)),2),7),5),(4,(((6,9),11),10))))")
    # S = (0,(((((1,((3,(8,(6,9))),12)),2),7),5),(4,(11,10)))) : W_B = (6,9), W_A = rest
    WA = (12, (1, (2, (7, (5, (0, (4, (11, 10))))))))
    good, X = check(T, WA, (6, 9), 3, 8, 13)
    from xcheck import val
    print("n = 13 example: formula ok:", good, " X_f =", list(X[:8]), " value at (k,a) = (6,4):", val(X, 6, 4))
