"""scan_large.py M n small-sizes   block patterns for large n = 3k+3

All shapes t with M blocks, every tree t' on the blocks. Sizes: one "rest" block
takes what is left, the others run through the given list (comma separated).
float64 with relative rounding error about 1e-14; excesses are relative to |A_k(T)|,
where the smallest ones are about 1e-2/n.
Q2 is tested against the best NNI excess at the edges BETWEEN blocks only (an upper
bound of the true best NNI excess), so ratio >= 1 rules Q2 out for the pattern.
"""
import sys
import time
from itertools import product
import numpy as np
from blocks import *

M, n = int(sys.argv[1]), int(sys.argv[2])
S = [int(x) for x in sys.argv[3].split(",")]
k = (n - 3) // 3
assert n == 3 * k + 3
s = states(M)
trees = all_trees(M)
sp = [splits(t) for t in trees]
L = np.array([change_counts(t, s) for t in trees], float)
total = float((2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k) / 2      # |A_k| / 2
start = time.time()
count = 0
low = (np.inf,)
worst = (np.inf,)
nni_f = lru_cache(None)(lambda a, b, c, d: float(nni(a, b, c, d, k)) / total / 2)
for t in shapes(M):
    me = sp.index(splits(t))
    far = np.array([len(sp[me] - x) > 1 for x in sp])
    auts = automorphisms(t)
    vec = set()
    for rest in range(M):
        for c in product(S, repeat=M - 1):
            r = n - sum(c)
            if r >= 1:
                v = c[:rest] + (r,) + c[rest:]
                if all(v <= tuple(v[i] for i in p) for p in auts):
                    vec.add(v)
    vec = np.array(sorted(vec))
    inner = [(a, b) for a, b in edge_views(t) if not isinstance(a, int) and not isinstance(b, int)]
    for i in range(0, len(vec), 1024):
        z = vec[i:i + 1024]
        w, _ = weights(t, z, np.full(len(z), k))
        w /= total
        e = L @ w
        e -= e[me].copy()
        e[me] = np.inf
        count += len(z)
        lo = e.min(axis=0)
        fe = np.where(far[:, None], e, np.inf)
        arg = fe.argmin(axis=0)
        for j in range(len(z)):
            q = lambda u: int(sum(z[j][x] for x in leaves(u)))
            v = min(nni_f(q(a[0]), q(a[1]), q(b[0]), q(b[1])) for a, b in inner)
            r = fe[arg[j], j] / v
            if r < worst[0]:
                worst = (r, t, trees[arg[j]], z[j].tolist())
            if lo[j] < low[0]:
                low = (lo[j], t, trees[int(e[:, j].argmin())], z[j].tolist())
print(f"m={M} n={n} k={k} sizes={S}+rest patterns={count} pairs={count * (len(trees) - 1)} "
      f"min n*excess/|A_k|={n * low[0]:.6f} {low[1:]} | min_ratio to block NNI={worst[0]:.4f} {worst[1:]} "
      f"[{time.time() - start:.0f}s]", flush=True)
