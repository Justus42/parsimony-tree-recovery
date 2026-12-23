"""Second differences for M*: for a pair (T,S) and a leaf i, is there a cherry {j,l} (of T, of S, or of either; i not in it) with
   [z^k](1+2z)^a ( G(T,S,i) - (1+2z) G(T-jl, S-jl, i) ) >= 0  for k >= 1, n + 2a >= 3k + c,
where G(T,S,i) = Delta(T,S) - Delta(T-i,S-i)?  The range is kept: (n-2) + 2(a+1) = n + 2a. If yes for all pairs,
M* follows by induction on n from the cases where i lies in a common cherry or T-jl = S-jl (then G = 0 is not automatic).
usage: python3 zweitdiff.py n pairs seed c mmax"""
import sys, random
from math import comb
from lib import delta_poly, random_tree, remove, compact, relabel, splits, cherries
from htest import spr, A, dpoly

def sub(T, S, X):
    a, mp = compact(remove(T, X)); b = relabel(remove(S, X), mp); return a, b, mp

def gain(T, S, n, i, L):
    D = dpoly(T, S, n, L); a, b, _ = sub(T, S, {i}); D1 = dpoly(a, b, n - 1, L)
    return [D[k] - D1[k] for k in range(L)]

def main():
    n, N, seed, c, mmax = map(int, sys.argv[1:6])
    rng = random.Random(seed); L = n + 2
    res = {'T': 0, 'S': 0, 'any': 0, 'allT': 0, 'allS': 0, 'all': 0}; cases = 0; ex = []
    for _ in range(N):
        T = random_tree(n, rng)
        if mmax == 0: S = random_tree(n, rng)
        else:
            S = T
            for _ in range(rng.randint(1, mmax)): S = spr(S, rng)
        if splits(T, n) == splits(S, n): continue
        cT, cS = set(cherries(T, n)), set(cherries(S, n))
        for i in range(n):
            if any(i in ch for ch in cT & cS): continue   # trivial case
            G = gain(T, S, n, i, L)
            good = set()
            for ch in (cT | cS):
                if i in ch: continue
                a, b, mp = sub(T, S, set(ch))
                if splits(a, n - 2) == splits(b, n - 2): G2 = [0] * L
                else: G2 = gain(a, b, n - 2, mp[i], L)
                H = [G[k] - G2[k] - 2 * (G2[k - 1] if k else 0) for k in range(L)]
                ok = all(A(H, k, a_) >= 0 for k in range(1, n + 1)
                         for a_ in range(max(0, -(-(3 * k + c - n) // 2)), max(0, -(-(3 * k + c - n) // 2)) + 3))
                if ok: good.add(ch)
            cases += 1
            cand = {ch for ch in cT | cS if i not in ch}
            res['allT'] += ({ch for ch in cT if i not in ch} <= good); res['allS'] += ({ch for ch in cS if i not in ch} <= good); res['all'] += (cand <= good)
            res['T'] += bool(good & cT); res['S'] += bool(good & cS); res['any'] += bool(good)
            if not good and len(ex) < 2: ex.append((T, S, i))
    print(f'n={n} c={c} mmax={mmax}: cases {cases}, with a good cherry of T {res["T"]}, of S {res["S"]}, of either {res["any"]}; every cherry of T good {res["allT"]}, every of S {res["allS"]}, every {res["all"]}')
    for e in ex: print('  none:', e)
if __name__ == '__main__': main()
