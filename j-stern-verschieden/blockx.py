"""Block class (S° and T° differ only inside one pendant block B; e, q1, q2 outside B), split of the gain at the common edge e:
   G(T,S) = X_e + W1(e),  X_e = Delta(T,S) - Delta(T,U_e),  U_e = S° + cherry (i,j) on e   (U_e = T with block B_S),
   W1(e) = G(T,U_e) = sum_y z^{t°+dec_e} (s°-t°)  (hidden leaf at e, verstecktes-blatt formula (1)).
Counts trials where X_e or W1(e) is negative somewhere in the range.  Exact integers.  Usage: python3 blockx.py n trials seed [max number of differing blocks, default 1]"""
import sys, random
import numpy as np
from lib import fitch_all, remove, leaves, splits
from xcheck import poly, val, rng
from strong import strong
from blockrest import paths, get, put, rand_rooted, clades, gain
n, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NB = int(sys.argv[4]) if len(sys.argv) > 4 else 1
r = random.Random(seed); K = n + 2; R = list(rng(n, n))
cnt = dict(G=0, X=0, W=0, both=0); done = 0; ex = {}
while done < trials:
    T0 = rand_rooted(range(2, n), r); P0 = [p for p, _ in paths(T0) if p != ()]
    pe = r.choice(P0); T = put(T0, pe, (get(T0, pe), (0, 1)))
    Bs = [p for p, s in paths(T0) if not isinstance(s, int) and len(leaves(s)) >= 3 and p != ()]
    if not Bs: continue
    nb = r.randint(1, NB); r.shuffle(Bs); pbs = []
    for p in Bs:
        if any(p[:len(q)] == q or q[:len(p)] == p for q in pbs): continue
        if pe[:len(p)] == p and len(pe) > len(p): continue
        pbs.append(p)
        if len(pbs) == nb: break
    if not pbs: continue
    inside = lambda p: any(p[:len(q)] == q and len(p) > len(q) for q in pbs)
    out = [p for p in P0 if not inside(p)]
    q1 = r.choice(out); q2 = r.choice(out)
    S1 = put(T0, q1, (get(T0, q1), 0))
    if q2 == q1: S1 = put(S1, q1, (get(S1, q1), 1))
    else:
        tgt = frozenset(leaves(get(T0, q2)))
        if q1[:len(q2)] == q2: tgt = tgt | {0}
        p2 = [p for p, s in paths(S1) if frozenset(leaves(s)) == tgt][0]
        S1 = put(S1, p2, (get(S1, p2), 1))
    S, Ue, okk = S1, T, True
    for pb in pbs:
        Bl = frozenset(leaves(get(T0, pb)))
        newB = rand_rooted(Bl, r)
        cand = [p for p, s in paths(S) if frozenset(leaves(s)) == Bl]
        candT = [p for p, s in paths(Ue) if frozenset(leaves(s)) == Bl]
        if not cand or not candT: okk = False; break
        S = put(S, cand[0], newB); Ue = put(Ue, candT[0], newB)
    if not okk or splits(Ue, n) == splits(T, n): continue
    if splits(S, n) == splits(Ue, n): continue                      # i,j a cherry of S: not the case here
    t = fitch_all(T, n); s = fitch_all(S, n); u = fitch_all(Ue, n)
    X = poly(t, s - u, K); G = gain(T, S, 0, 1, n, K); W = G - X
    done += 1
    if strong(X, n, 3 * n):
        cnt["Xstrong"] = cnt.get("Xstrong", 0) + 1; ex.setdefault("Xstrong", (T, S, Ue, strong(X, n, 3 * n)[:3]))
    if strong(W, n, 3 * n): cnt["Wstrong"] = cnt.get("Wstrong", 0) + 1
    fl = {k: any(val(P, *ka) < 0 for ka in R) for k, P in (("G", G), ("X", X), ("W", W))}
    for k in fl:
        if fl[k]:
            cnt[k] += 1; ex.setdefault(k, (T, S, Ue, [ka for ka in R if val(dict(G=G, X=X, W=W)[k], *ka) < 0][:3]))
    if fl["X"] and fl["W"]: cnt["both"] += 1
print(f"n={n} trials={done}: G<0 {cnt['G']}, X_e<0 {cnt['X']}, G(T,U_e)<0 {cnt['W']}, both {cnt['both']};"
      f" not strongly positive: X_e {cnt.get('Xstrong', 0)}, G(T,U_e) {cnt.get('Wstrong', 0)}")
for k, v in ex.items(): print(f" example {k}<0 at {v[3]}:\n  T ={v[0]}\n  S ={v[1]}\n  Ue={v[2]}")
