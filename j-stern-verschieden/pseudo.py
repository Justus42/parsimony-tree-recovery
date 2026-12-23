"""Block pairs in the arm picture: X_e = Delta(T,S) - Delta(T,U_e) depends on a block pair (B_T, B_S) only through
N_B(sigma,rho) = sum over colourings of B of z^{cost in B_T} [T-message sigma, S-message rho]  (block costs of B_S cancel).
Here the block is replaced by one pseudo-leaf b that T sees with message sigma and S, U_e see with message rho
(message 0 = leaf removed).  Xi(sigma,rho) = sum_{x without b} z^{t(sigma)} (s(rho) - u(rho)).
Checks strong positivity (strong.py) of every Xi(sigma,rho) on random skeletons with S° = T°.
Usage: python3 pseudo.py trials seed"""
import sys, random
import numpy as np
from lib import fitch_all, remove, leaves
from xcheck import poly
from strong import strong
from blockrest import rand_rooted, paths, get, put
trials, seed = int(sys.argv[1]), int(sys.argv[2]); r = random.Random(seed)
bad = {}; tot = 0
while tot < trials:
    n = r.randint(6, 11); b = n - 1                   # leaves 0,1 = cherry, b = pseudo-leaf
    T0 = rand_rooted(range(2, n), r); P0 = [p for p, _ in paths(T0) if p != ()]
    pe, q1, q2 = r.choice(P0), r.choice(P0), r.choice(P0)
    T = put(T0, pe, (get(T0, pe), (0, 1)))
    S = put(T0, q1, (get(T0, q1), 0))
    if q2 == q1: S = put(S, q1, (get(S, q1), 1))
    else:
        tgt = frozenset(leaves(get(T0, q2)))
        if q1[:len(q2)] == q2: tgt = tgt | {0}
        p2 = [p for p, s in paths(S) if frozenset(leaves(s)) == tgt][0]; S = put(S, p2, (get(S, p2), 1))
    U = T
    def arr(tree, mode):
        """length array over colourings with bit b: mode '+': b coloured 0, '-': coloured 1, '0': b removed"""
        L = fitch_all(tree, n); x = np.arange(1 << n); base = x & ~(1 << b)
        if mode == '+': return L[base]
        if mode == '-': return L[base | (1 << b)]
        return fitch_all(remove(tree, {b}), n)[base]
    tot += 1
    keep = (np.arange(1 << n) >> b) & 1 == 0            # one representative per colouring without b
    for sg in '+0':
        for rh in '+-0':
            t = arr(T, sg)[keep]; s = arr(S, rh)[keep]; u = arr(U, rh)[keep]
            Xi = poly(t, s - u, n + 2)
            nn = n if sg != '0' or rh != '0' else n - 1
            if any(Xi[k] != 0 for k in range(len(Xi))) and strong(Xi, nn, 3 * n):
                bad[(sg, rh)] = bad.get((sg, rh), 0) + 1
print("skeletons", tot, " Xi(sigma,rho) not strongly positive (normalised with n leaves, n - 1 for (0,0)):", bad)
