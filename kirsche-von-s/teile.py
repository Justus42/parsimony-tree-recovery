"""J_S* (cherry {i,j} of S, not of T) split by the colours on {i,j}, exact integers, all pairs for given n.
G = Delta(T,S) - (1+2z) Delta(T-ij, S-ij) = G_eq + G_ne with
  G_eq = sum over x with x_i = x_j of z^t (s - t)  -  Delta(T-ij, S-ij)
  G_ne = sum over x with x_i != x_j of z^t (s - t) - 2z Delta(T-ij, S-ij).
Checks [z^k](1+2z)^a(.) >= 0 for n + 2a >= 3k + 3 (a = amin .. amin+3, k = 1 .. n//2+2) for G, G_eq, G_ne.
usage: python3 teile.py n"""
import sys
import numpy as np
from lib import fitch_all, all_trees, splits, cherries, remove, a_coef

def polys(t, s, mask, n):
    d = [0] * (n + 2)
    for k in range(n + 1):
        m = (t == k) & mask
        d[k] = int((s[m] - k).sum())
    return d

def main(n):
    trees = all_trees(n)
    shapes = {}
    for T in trees:  # one T per shape: canonical shape string
        def sh(v):
            return 'x' if isinstance(v, int) else '(' + ''.join(sorted([sh(v[0]), sh(v[1])])) + ')'
        # unrooted shape: min over rerootings is costly; use sorted splits sizes multiset + rooted string as a cheap key
        key = tuple(sorted(bin(c).count('1') for c in splits(T, n))), sh(T)
        shapes.setdefault(key, T)
    Ts = list(shapes.values())
    N = 1 << n
    idx = np.arange(N)
    cache = {}
    tot = {'G': 0, 'eq': 0, 'ne': 0}
    viol = {'G': 0, 'eq': 0, 'ne': 0}
    first = {}
    for T in Ts:
        t = fitch_all(T, n)
        tch = set(cherries(T, n))
        sT = splits(T, n)
        for S in trees:
            if splits(S, n) == sT:
                continue
            s = fitch_all(S, n)
            for (i, j) in cherries(S, n):
                if (i, j) in tch:
                    continue
                eqm = ((idx >> i) & 1) == ((idx >> j) & 1)
                Tm, Sm = remove(T, {i, j}), remove(S, {i, j})
                tm, sm = fitch_all(Tm, n), fitch_all(Sm, n)  # ignores bits i, j: each y counted 4 times
                dm = polys(tm, sm, np.ones(N, bool), n)
                dm = [x // 4 for x in dm]
                deq = polys(t, s, eqm, n)
                dne = polys(t, s, ~eqm, n)
                Geq = [deq[k] - dm[k] for k in range(n + 2)]
                Gne = [dne[k] - 2 * (dm[k - 1] if k >= 1 else 0) for k in range(n + 2)]
                G = [Geq[k] + Gne[k] for k in range(n + 2)]
                for name, P in (('G', G), ('eq', Geq), ('ne', Gne)):
                    tot[name] += 1
                    bad = False
                    for k in range(1, n // 2 + 3):
                        a0 = max(0, (3 * k + 3 - n + 1) // 2)
                        for a in range(a0, a0 + 4):
                            v = a_coef(P, k, a)
                            if v < 0:
                                bad = True
                                if name not in first:
                                    first[name] = (k, a, v, T, S, (i, j))
                    viol[name] += bad
    print(f"n={n} shapes {len(Ts)} pair-cherries {tot['G']}  with a violation: G {viol['G']}, G_eq {viol['eq']}, G_ne {viol['ne']}")
    for k, v in first.items():
        print('  first', k, v)

if __name__ == '__main__':
    main(int(sys.argv[1]))
