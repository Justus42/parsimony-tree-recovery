"""Test of the reduction X at given pairs (exact integers, numpy, Fitch over all 2^n colourings).
For a cherry {i,j} of T that S does not have:
  gain  G  = Delta(T,S) - (1+2z) Delta(T°,S°)                     (J★ asks [z^k](1+2z)^a G >= 0 in range)
  U_f      = S° with the cherry (i,j) attached at edge f of S°
  X_f      = G - Gain(T,U_f) = sum_x z^t(x) (l(x,S) - l(x,U_f))     (no Delta(T°,S°) in it)
X (uniform)   : some edge f with [z^k](1+2z)^a X_f >= 0 for all (k,a) in range
X (pointwise) : for every (k,a) in range some f with value >= 0
Range: n + 2a >= 3k + 3, a = a0, a0+1, a0+2, k <= kmax.
Usage: python3 xcheck.py FILE kmax   (FILE: lines 'T S' in Newick-like nested form)"""
import sys
import numpy as np
from math import comb
from lib import fitch_all, remove, cherries, splits, leaves

def edges_insert(t, sub, n):
    """all trees obtained by attaching subtree `sub` on each edge of unrooted t (deduplicated by splits)"""
    out = {}
    def coll(v, path, acc):
        acc.append(path)
        if not isinstance(v, int):
            coll(v[0], path + (0,), acc); coll(v[1], path + (1,), acc)
    acc = []; coll(t, (), acc)
    def rep(v, path):
        if not path: return (v, sub)
        return (rep(v[0], path[1:]), v[1]) if path[0] == 0 else (v[0], rep(v[1], path[1:]))
    for p in acc:
        if p == (): continue
        u = rep(t, p)
        out.setdefault(splits(u, n), u)
    return list(out.values())

def poly(t, w, K):
    P = np.zeros(K, dtype=object)
    for k in range(K):
        m = t == k
        if m.any(): P[k] = int(w[m].sum())
    return P

def val(P, k, a):
    return sum(comb(a, i) * 2 ** i * int(P[k - i]) for i in range(0, min(k, a) + 1) if k - i < len(P))

def rng(n, kmax, extra=2):
    for k in range(1, kmax + 1):
        a0 = max(0, -(-(3 * k + 3 - n) // 2))
        for a in range(a0, a0 + extra + 1):
            yield k, a

def analyse(T, S, n, kmax, out=print):
    t = fitch_all(T, n); s = fitch_all(S, n); K = n + 2
    D = poly(t, s - t, K)
    for (i, j) in cherries(T, n):
        if (i, j) in cherries(S, n): continue
        T0 = remove(T, {i, j}); S0 = remove(S, {i, j})
        t0 = fitch_all(T0, n); s0 = fitch_all(S0, n)          # bits i,j ignored: every value 4 times
        D0 = poly(t0, s0 - t0, K) / 4
        if splits(T0, n) == splits(S0, n):
            out(f"  cherry {(i,j)}: S° = T° (proved case), skipped"); continue
        G = D - D0 - 2 * np.concatenate([[0], D0[:-1]])
        R = list(rng(n, kmax))
        gv = {ka: val(G, *ka) for ka in R}
        Us = edges_insert(S0, (i, j), n)
        Xv = []
        for U in Us:
            u = fitch_all(U, n)
            Xf = poly(t, s - u, K)
            Xv.append({ka: val(Xf, *ka) for ka in R})
        unif = [f for f in range(len(Us)) if all(Xv[f][ka] >= 0 for ka in R)]
        pw_fail = [ka for ka in R if max(Xv[f][ka] for f in range(len(Us))) < 0]
        gfail = [ka for ka in R if gv[ka] < 0]
        # best margin: for each (k,a) best X_f / G
        worst = None
        for ka in R:
            if gv[ka] > 0:
                q = max(Xv[f][ka] for f in range(len(Us))) / gv[ka]
                if worst is None or q < worst[0]: worst = (round(q, 4), ka)
        out(f"  cherry {(i,j)}: J★ fails {gfail[:3]} | edges {len(Us)}, uniform f: {len(unif)}"
            f" | pointwise X fails at {len(pw_fail)} of {len(R)} {pw_fail[:4]} | min best X_f/G {worst}")
        yield (i, j), gfail, unif, pw_fail, Us, Xv

if __name__ == "__main__":
    kmax = int(sys.argv[2])
    for line in open(sys.argv[1]):
        line = line.strip()
        if not line or line.startswith('#'): continue
        Ts, Ss = line.split()[:2]
        T, S = eval(Ts), eval(Ss); n = len(leaves(T))
        print(f"n={n}  T={Ts}  S={Ss}")
        for _ in analyse(T, S, n, kmax): pass
