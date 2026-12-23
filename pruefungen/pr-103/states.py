"""Truth of the claims themselves (not of the certificates) on real states: random words -> bounds and conditions, evaluated
exactly on the state; and the gap of theorem G: which multiple of K holds after 95 (54) blocks.
usage: states.py WORDS GAPS"""
import random, sys
from multiprocessing import Pool
from check_certs import *


def value(V, n, v, Phi):
    """V on a state with n leaves; Phi = (P, Q): Phi(e) = P X_e + Q Y_e"""
    r = NIL
    if V[0] is not None:
        x, y = XY(V[0]); r = inz(Phi[0] * x + Phi[1] * y, 8 - n - V[0])
    for i in range(5):
        if V[1][i][0]: r = ad(r, mu(V[1][i], inz(v[i], -n)))
    return r


def advance(n, v, Phi, l):
    """Phi_new(e) = Phi(e+d) + contribution;  X_(e+1) = X_e + Y_e, Y_(e+1) = 2z X_e"""
    P, Q = Phi
    for _ in range(L[l].d): P, Q = P + Zz * 2 * Q, P
    if L[l].ex:
        P += sum((L[l].C[0][j] * v[j] for j in range(5)), Z0); Q += sum((L[l].C[1][j] * v[j] for j in range(5)), Z0)
    return n + L[l].d, L[l].act(v), (P, Q)


def word(seed):
    r = random.Random(seed); n, v, c, s = r.choice(STARTS); Phi = tuple(c)
    pool = r.choice((EXCH, EXCH + ['1', '2'] * 4, ['N222', 'C22', '2'], ['N111', 'N222', 'B22', 'A11'], ['A11', 'B11', '1']))
    for _ in range(r.randint(1, 12)): n, v, Phi = advance(n, v, Phi, r.choice(pool))
    a = sum(nonneg(value(b, n, v, Phi)) is not True for k in 'OMI' for b in SET[k])
    b = sum(nonneg(value(V, n, v, Phi)) is not True for V in COND.values())
    return a, b, n


def gap(seed):
    """state after a chain and 54 blocks (even seed) or after a chain, 95 blocks, a chain, 95 blocks: inside K/169?"""
    r = random.Random(seed); n, v, c, s = r.choice(STARTS); Phi = tuple(c)
    for g in ((54,) if seed % 2 == 0 else (95, 95)):
        for _ in range(r.randint(1, 9)): n, v, Phi = advance(n, v, Phi, r.choice(EXCH))
        for _ in range(g): n, v, Phi = advance(n, v, Phi, r.choice('1112'))
        if any(nonneg(value(b, n, v, Phi)) is not True for b in SET['S']): return False
    return True


if __name__ == '__main__':
    with Pool(4) as p:
        R = p.map(word, range(int(sys.argv[1])), chunksize=8)
        print('words %d (up to %d leaves), bounds violated %d, conditions violated %d' % (len(R), max(x[2] for x in R), sum(x[0] for x in R), sum(x[1] for x in R)))
        G = p.map(gap, range(int(sys.argv[2])), chunksize=1); print('gaps: %d, state in K/169 %d' % (len(G), sum(G)))
