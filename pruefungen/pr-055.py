"""Review of pull request 55: small cases counted from the definitions, no code shared with the pull request.
Trees: all, by inserting leaves into edges. Score: least number of changes over ALL extensions (no Fitch)."""
from fractions import Fraction as Fr
from itertools import product
from math import comb, log, log2, lgamma, ceil
import numpy as np

def trees(n):
    out = [[(0, 1)]]
    for leaf in range(2, n):
        new = []
        for t in out:
            for i, (u, v) in enumerate(t):
                w = n + leaf - 2                      # new inner vertex
                new.append(t[:i] + t[i+1:] + [(u, w), (w, v), (w, leaf)])
        out = new
    return out

def scores(t, n):
    """score of every character (index = bit mask of the leaves), by brute force over all extensions"""
    inner = n - 2
    N = 1 << (n + inner)
    g = np.arange(N)
    ch = np.zeros(N, int)
    for u, v in t: ch += ((g >> u) ^ (g >> v)) & 1
    return ch.reshape(1 << inner, 1 << n).min(axis=0)

def dfact(m): return 1 if m <= 0 else m * dfact(m - 2)
def layer(n, k): return 2**k * (comb(n-1-k, k) + comb(n-k, k)) if n >= 2*k else 0

S = {}
for n in range(3, 8):
    ts = trees(n)
    S[n] = np.array([scores(t, n) for t in ts])
    assert len({tuple(r <= 1) for r in S[n]}) == len(ts) == dfact(2*n - 5)
    for k in range(0, n):
        assert all(int((r == k).sum()) == layer(n, k) for r in S[n])
    print(f"n={n}: {len(ts)} trees, all different, |A_k| = layer(n,k) for every tree and k")

def win(n, k, m, ti):
    """exact winning probability, all samples enumerated"""
    A = np.flatnonzero(S[n][ti] == k)
    D = (S[n][:, A] - k)[[i for i in range(len(S[n])) if i != ti]].astype(np.int16)
    tot = D
    for _ in range(m - 1): tot = (tot[:, :, None] + D[:, None, :]).reshape(len(D), -1)
    return Fr(int((tot > 0).all(axis=0).sum()), len(A)**m)

for n, ms, tis in [(4, range(1, 6), range(3)), (5, range(1, 5), range(15)), (6, range(1, 5), (0, 17, 60, 104))]:
    for m in ms:
        f = sum((-1)**j * comb(n-3, j) * (1 - Fr(j, 2*n-3))**m for j in range(n-2))
        for ti in tis: assert win(n, 1, m, ti) == f, (n, m, ti)
    print(f"Theorem 1: n={n}, m={min(ms)}..{max(ms)}: formula = count; last value {f}")
def exact1(n, m): return sum((-1)**j * comb(n-3, j) * (1 - Fr(j, 2*n-3))**m for j in range(n-2))
assert all(exact1(n, 0) == 0 for n in range(4, 12))   # empty sample: T does not win
for n in (4, 5, 8, 24, 40):
    for d in (.5, .1, .01):
        assert exact1(n, ceil((2*n-3)*log((n-3)/d))) >= 1 - Fr(d)
        if n >= 24: assert exact1(n, ceil(32/9*(2*n-3)*(2*log(2*n)+log(2/d)))) >= 1 - Fr(d)
print("Theorem 1 (second part), Theorem 2 with k=1: agree with the exact formula")

# Theorem 5: best possible rule, averaged over all trees; a rule that is good for every tree cannot beat it.
for n, k, m in [(4,1,1),(4,1,2),(4,2,1),(4,2,2),(4,1,4),(5,1,1),(5,1,2),(5,2,1),(5,2,2),(5,1,3),(6,1,1),(6,2,1),(6,3,1),(6,2,2),(6,0,1)]:
    M = (S[n] == k); cov = M
    for _ in range(m - 1): cov = (cov[:, :, None] & M[:, None, :]).reshape(len(M), -1)
    best = Fr(int(cov.any(axis=0).sum()), layer(n, k)**m * len(M))   # 1 - delta
    bound = log(best * dfact(2*n-5)) / log(2**n / layer(n, k))
    assert bound <= m + 1e-9
    print(f"Theorem 5: n={n} k={k} m={m}: best mean success {float(best):.3f}, bound {bound:.3f} <= {m}")
# literal reading of the last sentence: the bound itself, delta = 1/2, against log2 n
def lnfact(n): return lgamma(n + 1)
def lndf(n): return lnfact(2*n-4) - (n-2)*log(2) - lnfact(n-2)      # (2n-5)!!
worst = max(log2(n) - (lndf(n) - log(2)) / (n*log(2) - log(layer(n, k)))
            for n in [*range(3, 121), 200, 400, 800] for k in range(0, n//2 + 1))
print(f"log2 n - bound <= {worst:.3f} (log2 12 = {log2(12):.3f}), n <= 120 and n = 200, 400, 800, all k <= n/2")
