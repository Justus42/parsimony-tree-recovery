"""Test H: for a pair (T,S) and a leaf i, is there a leaf x with
   [z^k](1+2z)^a ( Delta(T,S) - Delta(T-i,S-i) - 2z Delta(T-ix,S-ix) ) >= 0   for all k >= 1, n + 2a >= 3k + c ?
If i and x form a cherry in T and in S, the left side is exactly 0. H for all pairs would give M* from P* for smaller pairs.
usage: python3 nachbar.py n pairs seed c"""
import sys, random
import numpy as np
from math import comb
from lib import delta_poly, random_tree, remove, compact, relabel, splits, cherries

def A(G, k, a):
    return sum(comb(a, j) * 2 ** j * G[k - j] for j in range(k + 1) if 0 <= k - j < len(G))

def sub(T, S, X, n):
    a, mp = compact(remove(T, X)); b = relabel(remove(S, X), mp); return a, b

def dpoly(T, S, m, L):
    p = [0] * L
    if splits(T, m) == splits(S, m): return p
    d = delta_poly(T, S, m)
    for k in range(len(d)): p[k] = int(d[k])
    return p

def main():
    n, N, seed, c = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed); L = n + 2
    stats = {'cases': 0, 'none': 0, 'sib_ok': 0, 'sib_cases': 0}
    worst = []
    for _ in range(N):
        T, S = random_tree(n, rng), random_tree(n, rng)
        if splits(T, n) == splits(S, n): continue
        D = dpoly(T, S, n, L)
        cT = cherries(T, n)
        for i in range(n):
            a1, b1 = sub(T, S, {i}, n); D1 = dpoly(a1, b1, n - 1, L)
            G = [D[k] - D1[k] for k in range(L)]
            okx = []
            for x in range(n):
                if x == i: continue
                a2, b2 = sub(T, S, {i, x}, n); D2 = dpoly(a2, b2, n - 2, L)
                H = [G[k] - 2 * (D2[k - 1] if k else 0) for k in range(L)]
                ok = True
                for k in range(1, n + 1):
                    amin = max(0, -(-(3 * k + c - n) // 2))
                    for a in range(amin, amin + 3):
                        if A(H, k, a) < 0: ok = False; break
                    if not ok: break
                if ok: okx.append(x)
            stats['cases'] += 1
            if not okx:
                stats['none'] += 1
                if len(worst) < 3: worst.append((T, S, i))
            sib = [x for (p, q) in cT for x in (p, q) if i in (p, q) and x != i]
            if sib:
                stats['sib_cases'] += 1
                if sib[0] in okx: stats['sib_ok'] += 1
    print(f'n={n} c={c}', stats)
    for w in worst: print('  no x:', w)
main()
