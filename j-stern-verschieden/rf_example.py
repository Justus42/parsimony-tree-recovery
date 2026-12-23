"""Smallest kind of example for reading (b): R_f = G(T,S) - Delta(U_f,S) < 0 for every edge f of S° at some (k,a) in range.
Delta(U_f,S) >= 0 is the S°=T° theorem applied to the pair (U_f, S) (U_f° = S° = S°).  Exact integers.
Usage: python3 rf_example.py n seed"""
import sys, random
import numpy as np
from lib import fitch_all, remove, cherries, splits, random_tree
from xcheck import poly, val, rng, edges_insert
n, seed = int(sys.argv[1]), int(sys.argv[2]); r = random.Random(seed); K = n + 2; R = list(rng(n, n))
while True:
    T = random_tree(n, r); S = random_tree(n, r)
    if splits(T, n) == splits(S, n): continue
    t = fitch_all(T, n); s = fitch_all(S, n); D = poly(t, s - t, K)
    for (i, j) in cherries(T, n):
        if (i, j) in cherries(S, n): continue
        T0, S0 = remove(T, {i, j}), remove(S, {i, j})
        if splits(T0, n) == splits(S0, n): continue
        t0, s0 = fitch_all(T0, n), fitch_all(S0, n); D0 = poly(t0, s0 - t0, K) / 4
        G = D - D0 - 2 * np.concatenate([[0], D0[:-1]])
        DU = []
        for U in edges_insert(S0, (i, j), n):
            u = fitch_all(U, n); DU.append((poly(u, s - u, K), U))
        for ka in R:
            g = val(G, *ka); best = max(g - val(q, *ka) for q, _ in DU)
            if best < 0:
                print("T =", T); print("S =", S); print("cherry", (i, j), "(k,a) =", ka, "G =", g,
                      "Delta(U_f,S) for all f:", sorted(val(q, *ka) for q, _ in DU))
                sys.exit()
