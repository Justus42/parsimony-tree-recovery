"""n = 11, k = 3: the pairs with E <= 0, with a second count (all inner colourings) for the tie of shape 17."""
import itertools, sys, numpy as np
from direct import *
def brute_np(adj, n):
    inner = [v for v in adj if v >= n]; pos = {v: i for i, v in enumerate(inner)}; H = 1 << (n - 1); x = np.arange(H); best = np.full(H, 99)
    for c in range(1 << len(inner)):
        z = np.zeros(H, dtype=int)
        for a in adj:
            for b in adj[a]:
                if a < b: z += (((c >> pos[a]) & 1) if a >= n else (x >> a) & 1) != (((c >> pos[b]) & 1) if b >= n else (x >> b) & 1)
        best = np.minimum(best, z)
    return best
ls = open(sys.argv[1]).read().split("\n")[:-1]; n = 11; res = {}
for i in (4, 13, 14, 17):
    A = edges(eval(ls[i])); t = scores(A, n); seen = {splits(A, n)}
    for B in regrafts(A):
        z = splits(B, n)
        if z in seen: continue
        seen.add(z); s = scores(B, n); e = E(t, s, 3)
        if e <= 0 and (i, e) not in res:
            res[i, e] = 1; tb, sb = brute_np(A, n), brute_np(B, n); assert (tb == t).all() and (sb == s).all()
            print("shape", i, ls[i], "E =", e, "second count", E(tb, sb, 3), "both colours", 2 * e, "S splits", sorted(m for m in z if bin(m).count("1") not in (1, n - 1)))
