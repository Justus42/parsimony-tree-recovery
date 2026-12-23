"""Boundary of the block class: S° = T° with some pendant blocks (not containing e) replaced by other rooted trees,
and the places q1, q2 of i, j chosen ANYWHERE in S° (also inside a changed block).  Split G = X_e + G(T,U_e) as in blockx.py.
Reports how often X_e < 0 or G(T,U_e) < 0 in the range, separately for 'q1, q2 outside the changed blocks' and 'inside'.
Usage: python3 blocky.py n trials seed maxblocks"""
import sys, random
import numpy as np
from lib import fitch_all, leaves, splits
from xcheck import poly, val, rng
from strong import strong
from blockrest import paths, get, put, rand_rooted, clades, gain
n, trials, seed, NB = map(int, sys.argv[1:5])
r = random.Random(seed); K = n + 2; R = list(rng(n, n))
stat = {}; done = 0; ex = {}
while done < trials:
    T0 = rand_rooted(range(2, n), r); P0 = [p for p, _ in paths(T0) if p != ()]
    pe = r.choice(P0); T = put(T0, pe, (get(T0, pe), (0, 1)))
    Bs = [p for p, s in paths(T0) if not isinstance(s, int) and len(leaves(s)) >= 3 and p != ()]
    r.shuffle(Bs); pbs = []
    for p in Bs:
        if any(p[:len(q)] == q or q[:len(p)] == p for q in pbs): continue
        if pe[:len(p)] == p and len(pe) > len(p): continue
        pbs.append(p)
        if len(pbs) == r.randint(1, NB): break
    if not pbs: continue
    S0 = T0; blocks = []
    for pb in pbs:
        Bl = frozenset(leaves(get(T0, pb))); newB = rand_rooted(Bl, r)
        p = [q for q, s in paths(S0) if frozenset(leaves(s)) == Bl][0]; S0 = put(S0, p, newB); blocks.append(Bl)
    if splits(S0, n) == splits(T0, n): continue
    PS = [p for p, _ in paths(S0) if p != ()]
    q1 = r.choice(PS); q2 = r.choice(PS)
    S = put(S0, q1, (get(S0, q1), 0))
    if q2 == q1: S = put(S, q1, (get(S, q1), 1))
    else:
        tgt = frozenset(leaves(get(S0, q2)))
        if q1[:len(q2)] == q2: tgt = tgt | {0}
        p2 = [p for p, s in paths(S) if frozenset(leaves(s)) == tgt][0]; S = put(S, p2, (get(S, p2), 1))
    tg = frozenset(leaves(get(T0, pe)))
    pU = [p for p, s in paths(S0) if frozenset(leaves(s)) == tg][0]; Ue = put(S0, pU, (get(S0, pU), (0, 1)))
    if splits(S, n) == splits(Ue, n): continue
    # inside: a place strictly inside a changed block (its clade is a proper non-trivial sub-clade... or leaf of the block)
    def inside(path):
        c = frozenset(leaves(get(S0, path)))
        return any(c < Bl for Bl in blocks)
    kind = "inside" if (inside(q1) or inside(q2)) else "outside"
    t = fitch_all(T, n); s = fitch_all(S, n); u = fitch_all(Ue, n)
    X = poly(t, s - u, K); G = gain(T, S, 0, 1, n, K); W = G - X
    done += 1
    st = stat.setdefault(kind, dict(cases=0, G=0, X=0, W=0, Xs=0))
    st["cases"] += 1
    for k, P in (("G", G), ("X", X), ("W", W)):
        if any(val(P, *ka) < 0 for ka in R):
            st[k] += 1; ex.setdefault((kind, k), (T, S, Ue, [ka for ka in R if val(P, *ka) < 0][:3]))
    if strong(X, n, 3 * n): st["Xs"] += 1
print(f"n={n} trials={done}")
for kind, st in stat.items(): print(f"  q1,q2 {kind:7s}: cases {st['cases']}, G<0 {st['G']}, X_e<0 {st['X']}, G(T,U_e)<0 {st['W']}, X_e not strongly positive {st['Xs']}")
for key, v in ex.items(): print(f" example {key} at {v[3]}:\n  T ={v[0]}\n  S ={v[1]}\n  Ue={v[2]}")
