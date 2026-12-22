"""scan_blocks.py M NMIN NMAX [offsets]   complete scan over block patterns

Exactly M blocks (patterns with fewer blocks are contained in this when n >= M):
every shape t, every size vector with sum n, every k with
n = 3k + offset (offsets, comma separated; default: all with n >= 3k+3, k >= 2)
and EVERY tree t' != t on the blocks:
  Q1: excess <= 0 ?
  Q2: excess < best NNI excess of T, for the block shapes most favourable to that?
Q2 reports  ratio = min over t' that is no NNI neighbour of t of
excess(t') / (largest possible best-NNI excess of T); < 1 answers Q2 with yes.
"""
import sys
import time
import numpy as np
from blocks import *

M, n0, n1 = map(int, sys.argv[1:4])
offs = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else None
BATCH = 4096 if M <= 7 else 1024 if M == 8 else 128
# float32 is exact below 2^24; the largest number is at most M * |A_k| / 2 (asserted)
TYPE = np.float64 if M <= 8 else np.float32

s = states(M)
trees = all_trees(M)
sp = [splits(t) for t in trees]
start = time.time()
L = np.empty((len(trees), s.shape[1]), TYPE)
for i, t in enumerate(trees):
    L[i] = change_counts(t, s)
print(f"# m={M}: {len(trees)} trees, {s.shape[1]} states, {time.time() - start:.0f}s", flush=True)

for n in range(n0, n1 + 1):
    ks = [k for k in range(2, n // 2 + 1) if (n - 3 * k in offs if offs else n >= 3 * k + 3)]
    for k in ks:
        problems = q1 = tie = q2 = 0
        worst = (np.inf,)
        low = (np.inf,)
        begin = time.time()
        assert TYPE == np.float64 and n <= 45 or \
            M * (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k // 2 < 2**24
        for t in shapes(M):
            me = sp.index(splits(t))
            mine = sp[me]
            far = np.array([len(mine - x) > 1 for x in sp])       # neither t nor an NNI neighbour
            V = size_vectors(t, n)
            for i in range(0, len(V), BATCH):
                z = V[i:i + BATCH]
                w, _ = weights(t, z, np.full(len(z), k))
                e = (L @ w.astype(TYPE)).astype(np.float64)
                e = 2 * (e - e[me])
                e[me] = np.inf
                lo = e.min(axis=0)
                problems += len(z)
                q1 += int((lo < 0).sum()); tie += int((lo == 0).sum())
                fe = np.where(far[:, None], e, np.inf)
                arg = fe.argmin(axis=0); fv = fe[arg, np.arange(len(z))]
                for j in range(len(z)):
                    sz = [int(x) for x in z[j]]
                    v, parts = own_nni(t, sz, k)
                    if fv[j] < v:
                        q2 += 1
                    r = fv[j] / v if v > 0 else np.nan
                    if r < worst[0]:
                        worst = (r, int(fv[j]), v, t, trees[arg[j]], sz)
                j = int(lo.argmin())
                if lo[j] < low[0]:
                    low = (lo[j], t, trees[int(e[:, j].argmin())], [int(x) for x in z[j]])
        print(f"m={M} n={n} k={k} (n=3k{n - 3 * k:+d}) patterns={problems} pairs={problems * (len(trees) - 1)} "
              f"Q1: better={q1} tie={tie} min_excess={low[0]:.0f} | Q2: better_than_all_NNI={q2} "
              f"min_ratio={worst[0]:.4f} {worst[1:]} [{time.time() - begin:.0f}s]", flush=True)
