"""Split the M* gain G = Delta(T,S) - Delta(T-i,S-i) by the five cases of the attachment sets of leaf i
(E_T, E_S = colours of i that cost nothing in T, S) and test candidate inequalities in the range n + 2a >= 3k + c.
usage: python3 zerlegung.py n [pairs] [seed]   (n <= 8: all pairs if pairs = 0)"""
import sys, random
import numpy as np
from math import comb
from lib import fitch_all, all_trees, random_tree, splits

def parts(T, S, n, i):
    t = fitch_all(T, n); s = fitch_all(S, n)
    idx = np.arange(1 << n); y0 = idx[(idx >> i) & 1 == 0]; y1 = y0 | (1 << i)
    t0, t1, s0, s1 = t[y0], t[y1], s[y0], s[y1]
    tm, sm = np.minimum(t0, t1), np.minimum(s0, s1)
    tau, sig = (t0 != t1), (s0 != s1)
    opp = tau & sig & ((t0 < t1) != (s0 < s1))
    same = tau & sig & ~opp
    d = sm - tm
    P = {}
    def poly(mask, expo, w):
        p = np.zeros(n + 2, dtype=object)
        for e, ww in zip(expo[mask], w[mask]): p[e] += int(ww)
        return p
    one = np.ones_like(d)
    c1 = ~tau & ~sig; c2 = ~tau & sig; c3 = tau & ~sig
    P['D1'] = poly(np.ones_like(tau, bool), tm, d)          # Delta(T-i, S-i)
    P['G'] = (poly(c1, tm, d) + poly(c2, tm, d + 1) + poly(c3, tm + 1, d - 1) + poly(same, tm + 1, d)
              + poly(opp, tm, one) + poly(opp, tm + 1, d - 1))
    P['O'] = poly(opp, tm, one)
    P['plus'] = poly(np.ones_like(tau, bool), tm + tau, d + sig.astype(int) - tau.astype(int))  # sum z^{t+}(s+ - t+)
    for nm, m in (('c1', c1), ('c2', c2), ('c3', c3), ('c4', same), ('c5', opp)):
        P['n' + nm] = poly(m, tm, one)        # count polynomials z^t per case
        P['d' + nm] = poly(m, tm, d)          # z^t d per case
    return P

def A(G, k, a):
    return sum(comb(a, j) * 2 ** j * G[k - j] for j in range(k + 1) if 0 <= k - j < len(G))

def shift(p):
    q = np.zeros(len(p) + 1, dtype=object); q[1:] = p; return q[:len(p)]

def cands(P):
    z = shift
    G, D1, O = P['G'], P['D1'], P['O']
    return {
        'G (M*)': G,
        'plus': P['plus'],
        '(1-z)O': O - z(O),
        'G - z D1': G - z(D1),
        'G - D1': G - D1,
    }

def main():
    n = int(sys.argv[1]); np_ = int(sys.argv[2]) if len(sys.argv) > 2 else 0; rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    if np_ == 0:
        tr = all_trees(n); pairs = [(T, S) for T in tr[:1] for S in tr]  # T fixed up to relabelling? no: all S, T = first shape only
        pairs = [(T, S) for T in tr for S in tr] if n <= 6 else [(T, S) for T in tr[::max(1, len(tr) // 40)] for S in tr]
    else:
        pairs = [(random_tree(n, rng), random_tree(n, rng)) for _ in range(np_)]
    bad = {}
    tested = 0
    for T, S in pairs:
        if splits(T, n) == splits(S, n): continue
        for i in range(n):
            P = parts(T, S, n, i)
            for nm, c in cands(P).items():
                for c0 in (2, 3):
                    for k in range(1, n):
                        amin = max(0, -(-(3 * k + c0 - n) // 2))
                        for a in range(amin, amin + 3):
                            if A(c, k, a) < 0:
                                bad.setdefault((nm, c0), 0); bad[(nm, c0)] += 1
            tested += 1
    print(f'n={n} leaf tests={tested}')
    for nm in cands(parts(pairs[0][0], pairs[0][1], n, 0)):
        print(f'  {nm:12s} violations c=2: {bad.get((nm, 2), 0):6d}   c=3: {bad.get((nm, 3), 0):6d}')
main()
