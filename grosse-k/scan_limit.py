"""scan_limit.py M SIZES   limit k -> infinity at n = 3k+3, complete over block patterns

All shapes t with M blocks, all block sizes from the comma list SIZES (0 = infinite) with at least one infinite
block, all trees t' on the blocks. For each pair: G = lim n * excess / |A_k|, and slack (limit.py).
Reports the smallest G and slack for neighbours and for non-neighbours. float64, extremes redone
exactly. The ratio to the best neighbour is in ratio_limit.py.
"""
import sys
import time
from itertools import product
import numpy as np
from limit import exact, series
from blocks import all_trees, automorphisms, change_counts, shapes, splits, states

M = int(sys.argv[1]); SZ = [int(x) for x in sys.argv[2].split(",")]; CAP = max(SZ)
TYPE = np.float64
s = states(M)
trees = all_trees(M)
sp = [splits(t) for t in trees]
L = np.array([change_counts(t, s) for t in trees], float)
ser = np.array([[[float(c) / 2**b for c in q] for q in series(b)] for b in range(CAP + 1)])   # [size][U/B][order]
kind = (s == 3).astype(int)
start = time.time()
count = nonpos = 0
best = {key: (np.inf,) for key in ("G neighbour", "G other", "slack neighbour", "slack other")}
for t in shapes(M):
    me = sp.index(splits(t))
    dist = np.array([len(sp[me] - x) for x in sp])
    near, far = dist == 1, dist > 1
    lt = L[me]
    auts = automorphisms(t)
    vec = [v for v in product(SZ, repeat=M) if 0 in v and all(v <= tuple(v[i] for i in p) for p in auts)]
    for a in range(0, len(vec), 512):
        z = np.array(vec[a:a + 512])
        f = [np.ones((s.shape[1], len(z))), np.repeat(lt[:, None], len(z), 1), np.repeat(lt[:, None]**2 / 2, len(z), 1)]
        for i in range(M):
            q = ser[z[:, i]][:, kind[i]]                    # [problem][state][order]
            q = [q[:, :, o].T for o in range(3)]
            f = [f[0] * q[0], f[0] * q[1] + f[1] * q[0], f[0] * q[2] + f[1] * q[1] + f[2] * q[0]]
        off = z.sum(axis=1) / 3 - 7 / 6
        g1 = L @ f[1]; g1 -= g1[me].copy()
        G = L @ (f[1] * off - f[2]); G -= G[me].copy(); G *= 27
        count += len(z) * (len(trees) - 1)
        nonpos += int((G[dist > 0] < 1e-9).sum())
        with np.errstate(invalid="ignore", divide="ignore"):
            slack = G / 27 / -g1
        for key, val, mask in (("G neighbour", G, near), ("G other", G, far), ("slack neighbour", slack, near),
                               ("slack other", slack, far)):
            v = np.where(mask[:, None], val, np.inf)
            i, j = np.unravel_index(v.argmin(), v.shape)
            if v[i, j] < best[key][0] - 1e-12:
                best[key] = (float(v[i, j]), t, trees[i], z[j].tolist())
print(f"m={M} sizes {SZ} (0 = oo): pairs={count}, G <= 0: {nonpos} [{time.time() - start:.0f}s]")
for key, b in best.items():
    if len(b) > 1:
        G, sl = exact(b[1], b[2], b[3])
        print(f"  min {key:16s} = {b[0]:.6f}  t={b[1]} t'={b[2]} sizes={b[3]}  exact G={G} slack={sl}")
