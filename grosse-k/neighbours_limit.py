"""Limits k -> infinity at n = 3k+3 for neighbours: complete list of the smallest values, and how
large the best-neighbour excess of a huge tree can be at all (finite n, exact integers)."""
import sys
from fractions import Fraction as F
from math import comb
from limit import exact
from blocks import nni, own_nni  # noqa

CAP = 30
t, u = ((0, 1), (2, 3)), ((0, 2), (1, 3))
rows = []
for a in range(1, CAP + 1):
    for b in range(a, CAP + 1):
        rows.append((*exact(t, u, [a, b, 0, 0]), (a, b, "oo", "oo")))
        for c in range(b, CAP + 1) if b <= 12 else ():
            rows.append((*exact(t, u, [a, b, c, 0]), (a, b, c, "oo")))
rows += [(*exact(t, u, [a, 0, 0, 0]), (a, "oo", "oo", "oo")) for a in range(1, CAP + 1)] + [(*exact(t, u, [0] * 4), ("oo",) * 4)]
print(f"{len(rows)} size patterns, all G > 0: {all(r[0] > 0 for r in rows)}, all slack > 0: {all(r[1] > 0 for r in rows)}")
for name, i in (("G", 0), ("slack", 1)):
    print(f"smallest {name}:", "; ".join(f"{r[2]}: {r[i]} = {float(r[i]):.4f}" for r in sorted(rows, key=lambda r: r[i])[:6]))
sys.setrecursionlimit(10000)
for n in (30, 45, 60, 75):
    k = n // 3 - 1
    A = (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k
    v = max(own_nni(((0, 1), 2), (a, b, n - a - b), k)[0] for a in range(1, 4) for b in range(a, (n - a) // 2 + 1))
    print(f"n={n}: largest possible n * (best-neighbour excess) / |A_k| = {float(F(n * v, A)):.5f}", flush=True)
