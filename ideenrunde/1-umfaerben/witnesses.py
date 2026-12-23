"""Explicit counterexamples to ideas 1, 2 and 4, plus the exact Fitch orbit behind idea 1. Exact arithmetic (dyadic / integers)."""
import random
from lib import *
from drift import kernels

T = ((((0, 1), (2, 3)), (4, 5)), (6, 7))      # leaf 8 is the root leaf
S = ((((0, 2), (1, 3)), (4, 5)), (6, 7))
n, k = 9, 2
A, B = Tree(T, n), Tree(S, n)
t, s = A.len.astype(int), B.len.astype(int)
lev = t == k
print('pair T', T, 'S', S, 'n', n, 'k', k, 'D (modulo global flip)', (s - k)[lev].sum())
f = [A.orbit_mean(e, s) for e in range(len(A.edges))]
m = min((g[lev].min(), e) for e, g in enumerate(f)); x = int(np.flatnonzero(lev & (f[m[1]] == m[0]))[0])
orb = {x}
d, u = A.edges[m[1]]
for v in A.inside(d) + A.inside(u):
    orb |= {int(A.flip(A.mask[v])[y]) for y in orb if A.un[v][y]}
print('idea 1: orbit', [format(y, '09b')[::-1] for y in sorted(orb)], 't', [int(t[y]) for y in sorted(orb)], 's', [int(s[y]) for y in sorted(orb)], 'mean', m[0])
r = sum(f) / len(f); print('idea 1 averaged over all roots: min', r[lev].min())
best = None
for d, u in A.edges:
    for j in range(k + 1):
        q = lev & (A.cost[d] == j)
        if q.any() and (best is None or (s[q] - k).mean() < best[0]): best = ((s[q] - k).mean(), format(A.mask[d], '09b')[::-1], j, int(q.sum()))
print('idea 4: mean of s-k', best[0], 'leaves on one side of the edge', best[1], 'changes there', best[2], 'colourings', best[3])
rng = random.Random(3)
for _ in range(200):                             # idea 2: a point where no level preserving move helps on average
    T = random_tree(9, rng)
    for S in nnis(T):
        A, B = Tree(T, 9), Tree(S, 9); s = B.len.astype(float); lev = A.len == 2
        g = np.stack([K(s) - s for K in kernels(A, 2).values()])
        q = np.flatnonzero(lev & (s <= 2) & (g.max(0) <= 0) & (g.min(0) < 0))
        if len(q):
            x = int(q[0]); print('idea 2: T', T, 'S', S, 'x', format(x, '09b')[::-1], 't 2 s', int(s[x]), 'drift per move type', dict(zip(kernels(A, 2), g[:, x].round(4).tolist()))); break
    else: continue
    break
