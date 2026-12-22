"""ratio_limit.py M SIZES   limit k -> infinity at n = 3k+3: smallest G(T') / G(best neighbour of T)

As scan_limit.py, non-neighbours only, but the best neighbour of T now includes the edges inside
the blocks: for finite blocks the shape with the largest possible best-neighbour value is used
(exact), for infinite blocks only the root edge with the best split counts (an upper bound). So the
printed ratio is a lower bound for all T of the scanned patterns, and attained if no
infinite block is responsible.
"""
import sys
from functools import lru_cache
from itertools import product
import numpy as np
from limit import exact, series
from blocks import all_trees, automorphisms, change_counts, edge_views, leaves, shapes, splits, states

INF = 0
add = lambda *x: INF if INF in x else sum(x)


@lru_cache(None)
def nni(a, b, c, d):
    if a == INF and b != INF or (b != INF and a > b):
        a, b = b, a
    return float(exact(((0, 1), (2, 3)), ((0, 2), (1, 3)), [a, b, c, d])[0])


def nn(a, b, c, d):
    return nni(*sorted((a, b, c, d)))        # the NNI excess is symmetric in the four parts


@lru_cache(None)
def inner(size, c, d):
    """Largest possible smallest NNI value inside a block and at its root edge; c, d beyond it."""
    if size == 1:
        return np.inf
    if size == INF:
        return max(nn(x, INF, c, d) for x in range(0, 13))
    return max(min(nn(x, size - x, c, d), inner(x, size - x, add(c, d)), inner(size - x, x, add(c, d)))
               for x in range(1, size // 2 + 1))


def own(t, z):
    val = np.inf
    size = lambda u: add(*(z[x] for x in leaves(u)))
    for a, b in edge_views(t):
        for x, y in ((a, b), (b, a)):
            if isinstance(x, int):
                val = min(val, inner(z[x], size(y[0]), size(y[1])))
        if not isinstance(a, int) and not isinstance(b, int):
            val = min(val, nn(size(a[0]), size(a[1]), size(b[0]), size(b[1])))
    return val


def main(M, SZ):
    s = states(M)
    trees = all_trees(M)
    sp = [splits(t) for t in trees]
    L = np.array([change_counts(t, s) for t in trees], float)
    ser = np.array([[[float(c) / 2**b for c in q] for q in series(b)] for b in range(max(SZ) + 1)])
    kind = (s == 3).astype(int)
    found, seen = [], 0
    for t in shapes(M):
        me = sp.index(splits(t))
        far = np.array([len(sp[me] - x) > 1 for x in sp])
        auts = automorphisms(t)
        vec = [v for v in product(SZ, repeat=M) if 0 in v and all(v <= tuple(v[i] for i in p) for p in auts)]
        for a in range(0, len(vec), 256):
            z = np.array(vec[a:a + 256])
            f = [np.ones((s.shape[1], len(z))), np.repeat(L[me][:, None], len(z), 1), np.repeat(L[me][:, None]**2 / 2, len(z), 1)]
            for i in range(M):
                q = ser[z[:, i]][:, kind[i]]
                q = [q[:, :, o].T for o in range(3)]
                f = [f[0] * q[0], f[0] * q[1] + f[1] * q[0], f[0] * q[2] + f[1] * q[1] + f[2] * q[0]]
            G = L @ (f[1] * (z.sum(axis=1) / 3 - 7 / 6) - f[2])
            G -= G[me].copy()
            G = np.where(far[:, None], 27 * G, np.inf)
            j = G.argmin(axis=0)
            for i, v in enumerate(vec[a:a + 256]):
                o = own(t, v)
                seen += 1
                found.append((G[j[i], i] / o, o, G[j[i], i], t, trees[j[i]], v))
        found = sorted(found, key=lambda x: x[0])[:6]
    print(f"m={M} sizes {SZ} (0 = oo): {seen} patterns (t, sizes); smallest ratios:")
    for r, o, g, t, u, v in found:
        print(f"  ratio {r:.6f}  best neighbour <= {o:.6f}  G={exact(t, u, v)[0]}  t={t} t'={u} sizes={list(v)}")


if __name__ == "__main__":
    main(int(sys.argv[1]), [int(x) for x in sys.argv[2].split(",")])
