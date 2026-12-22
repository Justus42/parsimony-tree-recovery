"""Exact finite n for the tightest pattern of ratio_limit.py: blocks (A, 2, B, 1, 2), n = 3k+3.
Smallest excess(T') / best neighbour excess over A + B = n - 5, blocks A, B in their best shape."""
from fractions import Fraction as F
import numpy as np
from limit import exact
from blocks import _mul, block, change_counts, own_nni, states

t, u = ((((0, 1), 3), 4), 2), ((0, 4), (1, (3, 2)))
s = states(5)
lt, lu = change_counts(t, s).astype(int), change_counts(u, s).astype(int)
mixed = ((s == 3) * (1 << np.arange(5))[:, None]).sum(axis=0)


def excess(z, k):
    total = 0
    for m in range(32):
        poly = [1]
        for i in range(5):
            poly = _mul(poly, block(z[i])[m >> i & 1])
        total += sum(int(b - a) * poly[k - a] for a, b in zip(lt[mixed == m], lu[mixed == m]) if 0 <= k - a < len(poly))
    return 2 * total


print("limit: G, slack =", *exact(t, u, [0, 2, 0, 1, 2]))
for n in (30, 45, 60, 90):
    k = n // 3 - 1
    r, A = min((F(excess(z, k), own_nni(t, z, k)[0]), z[0]) for z in ([a, 2, n - 5 - a, 1, 2] for a in range(1, n - 5)))
    print(f"n={n} k={k}: smallest ratio {float(r):.6f} at A={A}, B={n - 5 - A}", flush=True)
