"""Block test: S° and T° differ only inside one pendant block B that contains none of the positions.
S' = T° + i on q1 + j on q2 (S'° = T°, proved case), S = S' with the rooted tree on B replaced by another one.
Is Rest_B = G(T,S) - G(T,S') >= 0 in the range?  (necessary for any proof that treats differing blocks as
'block pair in a context' on top of the S°=T° theorem).  Exact integers, random trials.
Usage: python3 blockrest.py n trials seed"""
import sys, random
import numpy as np
from lib import fitch_all, remove, leaves, splits
from xcheck import poly, val, rng

def paths(t, p=()):
    yield p, t
    if not isinstance(t, int):
        yield from paths(t[0], p + (0,)); yield from paths(t[1], p + (1,))
def get(t, p):
    for q in p: t = t[q]
    return t
def put(t, p, new):
    if not p: return new
    return (put(t[0], p[1:], new), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], new))
def rand_rooted(L, r):
    L = list(L); r.shuffle(L); ns = L[:]
    while len(ns) > 1:
        a, b = r.sample(range(len(ns)), 2); x, y = ns[a], ns[b]
        ns = [v for k, v in enumerate(ns) if k not in (a, b)] + [(x, y)]
    return ns[0]
def clades(t):
    out = set()
    for _, s in paths(t):
        if not isinstance(s, int): out.add(frozenset(leaves(s)))
    return out
def gain(T, S, i, j, n, K):
    t = fitch_all(T, n); s = fitch_all(S, n)
    t0 = fitch_all(remove(T, {i, j}), n); s0 = fitch_all(remove(S, {i, j}), n)
    D = poly(t, s - t, K); D0 = poly(t0, s0 - t0, K) / 4
    return D - D0 - 2 * np.concatenate([[0], D0[:-1]])

def main():
    n, trials, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    r = random.Random(seed); K = n + 2; R = list(rng(n, n))
    bad = 0; done = 0; worst = None
    while done < trials:
        T0 = rand_rooted(range(2, n), r)                 # T° on leaves 2..n-1, cherry (0,1)
        P0 = [p for p, _ in paths(T0) if p != ()]
        pe = r.choice(P0); T = put(T0, pe, (get(T0, pe), (0, 1)))
        # block B: clade of T° with >= 3 leaves, positions e, q1, q2 not strictly inside B
        Bs = [p for p, s in paths(T0) if not isinstance(s, int) and len(leaves(s)) >= 3 and p != ()]
        if not Bs: continue
        pb = r.choice(Bs)
        if pe[:len(pb)] == pb and len(pe) > len(pb): continue
        out = [p for p in P0 if not (p[:len(pb)] == pb and len(p) > len(pb))]
        q1 = r.choice(out); q2 = r.choice(out)
        S1 = put(T0, q1, (get(T0, q1), 0))
        # q2 in S1: same path unless inside the new node; recompute: attach j on the edge above the clade at q2 (or above leaf 0's node if q2==q1)
        if q2 == q1: S1 = put(S1, q1, (get(S1, q1), 1))
        else:
            tgt = frozenset(leaves(get(T0, q2)))
            if q1[:len(q2)] == q2: tgt = tgt | {0}
            p2 = [p for p, s in paths(S1) if frozenset(leaves(s)) == tgt][0]
            S1 = put(S1, p2, (get(S1, p2), 1))
        if splits(S1, n) == splits(T, n): continue
        Bl = frozenset(leaves(get(T0, pb)))
        cand = [p for p, s in paths(S1) if frozenset(leaves(s)) == Bl]
        if not cand: continue
        pbS = cand[0]
        oldB = get(S1, pbS)
        newB = rand_rooted(Bl, r)
        if clades(newB) == clades(oldB): continue
        S = put(S1, pbS, newB)
        G = gain(T, S, 0, 1, n, K); G1 = gain(T, S1, 0, 1, n, K)
        done += 1
        for ka in R:
            g, g1 = val(G, *ka), val(G1, *ka)
            if g - g1 < 0:
                bad += 1
                q = (g - g1) / max(g, 1)
                if worst is None or q < worst[0]: worst = (q, ka, g, g1, T, S, S1)
                break
    print(f"n={n} trials={done} Rest_B<0 somewhere in range: {bad}")
    if worst: print(" worst (Rest/G, (k,a), G, G(T,S')):", worst[:4]); print("  T =", worst[4]); print("  S =", worst[5]); print("  S'=", worst[6])

if __name__ == "__main__":
    main()
