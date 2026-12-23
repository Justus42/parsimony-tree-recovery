"""Checks the exact formula of BERICHT.md, Abschnitt 6, for random pairs and every cherry {i,j} of S that T lacks:
G = Delta(T,S) - (1+2z) Delta(T-ij, S-ij)
  = sum_y s°(y) nu(y) + sum_y [ z^t(y,+-) + z^t(y,-+) + d_+(y) z^t(y,++) + d_-(y) z^t(y,--) ] - K_n(z)
with nu(y) = sum_c z^t(y,c) - (1+2z) z^t°(y),  K_n = z N_n' - (1+2z) z N_(n-2)',  N_m = sum_x z^l(x, any tree with m leaves).
Polynomials as integer coefficient lists, all 2^n colourings (y counted once)."""
import random
import numpy as np
from lib import fitch_all, remove, cherries, random_tree, splits

def poly_add(p, k, c):
    while len(p) <= k: p.append(0)
    p[k] += c

def check(T, S, n, i, j):
    N = 1 << n
    idx = np.arange(N)
    t, s = fitch_all(T, n), fitch_all(S, n)
    To, So = remove(T, {i, j}), remove(S, {i, j})
    to, so = fitch_all(To, n), fitch_all(So, n)          # ignore bits i, j
    ci, cj = (idx >> i) & 1, (idx >> j) & 1
    ybase = idx & ~((1 << i) | (1 << j))                  # representative: bits i, j = 0
    G = []
    for x in range(N):
        poly_add(G, t[x], int(s[x] - t[x]))
    for y in range(N):
        if y != ybase[y]: continue
        poly_add(G, to[y], -int(so[y] - to[y])); poly_add(G, to[y] + 1, -2 * int(so[y] - to[y]))
    # right-hand side
    H = []
    for y in range(N):
        if y != ybase[y]: continue
        xs = {(a, b): y | (a << i) | (b << j) for a in (0, 1) for b in (0, 1)}
        for c, x in xs.items():
            poly_add(H, t[x], int(so[y]))
        poly_add(H, to[y], -int(so[y])); poly_add(H, to[y] + 1, -2 * int(so[y]))
        poly_add(H, t[xs[(0, 1)]], 1); poly_add(H, t[xs[(1, 0)]], 1)
        for c in (0, 1):
            d = int(s[xs[(c, c)]] - so[y])
            assert d in (0, 1)
            if d: poly_add(H, t[xs[(c, c)]], 1)
    # K_n from N_n, N_(n-2): use T itself and T-ij (shape independent)
    Nn = np.bincount(t, minlength=n + 2)
    Nm = np.bincount(to[ybase == idx], minlength=n + 2)
    K = [0] * (n + 3)
    for k in range(len(Nn)): K[k] += k * int(Nn[k])                    # z N_n'
    for k in range(len(Nm)):
        K[k] -= k * int(Nm[k]); K[k + 1] -= 2 * k * int(Nm[k])          # -(1+2z) z N'
    L = max(len(G), len(H), len(K))
    G += [0] * (L - len(G)); H += [0] * (L - len(H)); K += [0] * (L - len(K))
    return all(G[k] == H[k] - K[k] for k in range(L))

rng = random.Random(7)
ok = tot = 0
for _ in range(60):
    n = rng.choice([7, 8, 9])
    T, S = random_tree(n, rng), random_tree(n, rng)
    if splits(T, n) == splits(S, n): continue
    cT = set(cherries(T, n))
    for (i, j) in cherries(S, n):
        if (i, j) in cT: continue
        tot += 1; ok += check(T, S, n, i, j)
print(f'formula holds in {ok} of {tot} cases')
