"""Check of the identity used in Satz 1: for a cherry {i,j} of both T and S,
Delta(T,S) = Delta(T-j,S-j) + 2z Delta(T°,S°).  Exact, random pairs.  Usage: python3 common_identity.py trials seed"""
import sys, random
import numpy as np
from lib import fitch_all, remove, cherries, random_tree, splits
from xcheck import poly
trials, seed = int(sys.argv[1]), int(sys.argv[2]); r = random.Random(seed); ok = 0; done = 0
while done < trials:
    n = r.randint(6, 11); T = random_tree(n, r); i, j = r.choice(cherries(T, n))
    S0 = random_tree(n, r); S0 = remove(S0, {i, j})
    # attach (i,j) to a random place of S0
    subs = []
    def coll(v, p):
        subs.append(p)
        if not isinstance(v, int): coll(v[0], p + (0,)); coll(v[1], p + (1,))
    coll(S0, ())
    p = r.choice([q for q in subs if q])
    def rep(v, q): return (v, (i, j)) if not q else ((rep(v[0], q[1:]), v[1]) if q[0] == 0 else (v[0], rep(v[1], q[1:])))
    S = rep(S0, p)
    if splits(S, n) == splits(T, n): continue
    done += 1; K = n + 3
    t, s = fitch_all(T, n), fitch_all(S, n); D = poly(t, s - t, K)
    tj, sj = fitch_all(remove(T, {j}), n), fitch_all(remove(S, {j}), n); Dj = poly(tj, sj - tj, K) / 2
    t0, s0 = fitch_all(remove(T, {i, j}), n), fitch_all(remove(S, {i, j}), n); D0 = poly(t0, s0 - t0, K) / 4
    ok += all(D[k] == Dj[k] + 2 * (D0[k - 1] if k else 0) for k in range(K))
print(f"identity holds in {ok} of {done} random pairs with a common cherry")
