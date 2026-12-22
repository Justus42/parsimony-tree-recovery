"""scan_ul.py M NMIN NMAX [offsets]   attack on the two inequalities of schranke-5k/BEWEIS.md, section 4

With t = l(.,T), s = l(.,T'):   P_k = sum_{t=k} (s-k)_+ ,  N_k = sum_{t=k} (k-s)_+ ,
c_{k-1} = #{t <= k-1, s >= k}.   (U) P_k > c_{k-1}   (L) c_{k-1} >= N_k.
Complete over all block patterns with exactly M blocks, as in scan_blocks.py.
On a block state both trees have the same changes inside the blocks, so with d = l_t' - l_t:
P_k = sum w_k d_+ , N_k = sum w_k d_- , c_{k-1} = sum over states and 1 <= i <= d of w_{k-i}.
"""
import sys
import time
import numpy as np
from blocks import *

M, n0, n1 = map(int, sys.argv[1:4])
offs = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else None
s = states(M)
trees = all_trees(M)
sp = [splits(t) for t in trees]
L = np.array([change_counts(t, s) for t in trees], np.int8)
print(f"# m={M}: {len(trees)} trees", flush=True)

# per shape t: indicator matrices [d >= i] and [d <= -i]
prepared = []
for t in shapes(M):
    d = L - change_counts(t, s).astype(np.int8)
    up = [(d >= i).astype(np.float64) for i in range(1, d.max() + 1)]
    prepared.append((t, sp.index(splits(t)), up, np.maximum(-d, 0).astype(np.float64)))

for n in range(n0, n1 + 1):
    for k in range(1, n // 2 + 1):
        if not (n - 3 * k in offs if offs else n >= 3 * k + 3):
            continue
        cnt = badU = badL = tieU = 0
        minU, minL, begin = (np.inf,), (np.inf,), time.time()
        for t, me, up, down in prepared:
            V = size_vectors(t, n)
            for a in range(0, len(V), 1024):
                z = V[a:a + 1024]
                w = [weights(t, z, np.full(len(z), k - i))[0] if k - i >= 0 else None for i in range(len(up) + 1)]
                Pk = sum(u @ w[0] for u in up)
                c = sum(u @ w[i + 1] for i, u in enumerate(up) if w[i + 1] is not None)
                Nk = down @ w[0]
                for X in (Pk, c, Nk):
                    X[me] = np.nan
                cnt += len(z)
                badU += int((Pk < c).sum()); tieU += int((Pk == c).sum()); badL += int((c < Nk).sum())
                with np.errstate(divide="ignore", invalid="ignore"):
                    for name, r in (("U", Pk / c), ("L", c / Nk)):
                        r = np.where(np.isfinite(r), r, np.inf)
                        i, j = np.unravel_index(r.argmin(), r.shape)
                        best = (float(r[i, j]), t, trees[i], z[j].tolist(), f"P={2 * Pk[i, j]:.0f} c={2 * c[i, j]:.0f} N={2 * Nk[i, j]:.0f}")
                        if name == "U" and best[0] < minU[0]:
                            minU = best
                        if name == "L" and best[0] < minL[0]:
                            minL = best
        print(f"m={M} n={n} k={k} (n=3k{n - 3 * k:+d}) pairs={cnt * (len(trees) - 1)} violations U: {badU} (ties {tieU}) L: {badL} | "
              f"min P/c={minU[0]:.4f} {minU[1:]} | min c/N={minL[0]:.4f} {minL[1:]} [{time.time() - begin:.0f}s]", flush=True)
