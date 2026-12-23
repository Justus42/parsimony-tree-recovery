"""Random tables (g, phi, theta) against Satz 1: P(t, sigma) + R(tau, t) must be exactly -1 - eps.  usage: test_two_characters.py K SHAPES"""
import sys
import numpy as np
from two_characters import fitch, one

k = int(sys.argv[1]); L = [l.strip() for l in open(sys.argv[2]) if l.strip()]; rng = np.random.default_rng(1); done = 0
for i, line in enumerate(L):
    _, n, S = one((i, line, k))
    if not S: continue
    t = fitch(eval(line), n).astype(int); H = 1 << (n - 1); full = 2 * H - 1; x = np.arange(H); w = sum(x >> j & 1 for j in range(n)); w = np.minimum(w, n - w); m = n // 2 + 2
    for s, _, _, x0, x1 in S:
        u = t.copy(); u[x0] += 1; u[x1] -= 1; X = x[1:]; nb = [np.where((x ^ 1 << j) & H, full ^ x ^ 1 << j, x ^ 1 << j) for j in range(n)]
        assert (u[1:] >= 1).all() and (u <= w)[1:].all() and all((np.abs(u - u[y])[(x > 0) & (y > 0)] <= 1).all() for y in nb)
        for _ in range(3):
            g = rng.integers(-99, 99, m); phi = rng.integers(-99, 99, (m,) * 3); th = rng.integers(-99, 99, (m, m, m, 3)); eps = int(rng.integers(1, 99))
            def P(a, b): return phi[a, b, w][1:].sum() + sum(th[a, b[y], w, w[y] - w + 1][(x > 0) & (y > 0)].sum() for y in nb)
            R = ((u == k) * (t - k) + g[u] - g[t] - eps * ((u < k) & (k <= t)))[1:].sum() - P(u, t)
            assert P(t, u) + R == -1 - eps, (i, s); done += 1
print('k = %d: %d random tables, always -1 - eps' % (k, done))
