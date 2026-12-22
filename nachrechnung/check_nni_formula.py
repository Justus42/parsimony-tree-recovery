"""Claim 1: polynomial formula against direct counting, every shape, edge, swap and k."""
import sys
from trees import *
from formula import predicted, P, coeff

for m in range(3, 61):  # the recursion stated next to the closed form
    assert all(coeff(P(m), i) == coeff(P(m - 1), i) + 2 * coeff(P(m - 2), i - 1) for i in range(m))

N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
total = bad = 0
cases = set()
signs = {1: 0, 0: 0, -1: 0}
for n in range(4, N + 1):
    C = Characters(n)
    here = 0
    for t in all_shapes(n):
        A = C.classes(t)
        own = [k * a.bit_count() for k, a in enumerate(A)]
        for x, y in edges(t):
            if isinstance(x, int) or isinstance(y, int):
                continue
            (a, b), (c, d) = x, y
            sizes = tuple(sorted(len(leaves(s)) for s in (a, b, c, d)))
            for u in (((a, c), (b, d)), ((a, d), (b, c))):
                assert splits(u) != splits(t)
                masks = C.change_masks(u)
                for k in range(1, len(A)):
                    diff = sum((m & A[k]).bit_count() for m in masks) - own[k]
                    here += 1
                    cases.add((sizes, k))
                    signs[(diff > 0) - (diff < 0)] += 1
                    if diff != predicted(sizes, k):
                        bad += 1
                        print("MISMATCH", t, u, k, diff, predicted(sizes, k))
    total += here
    print(f"n={n:2d}: {here} comparisons", flush=True)
    if n == 11:
        print(f"  up to n=11: {len(cases)} distinct (size multiset, k)")
print(f"total {total} comparisons, {len(cases)} distinct (size multiset, k), mismatches: {bad}")
print(f"T better: {signs[1]}, tie: {signs[0]}, neighbour better: {signs[-1]}")
sys.exit(bad != 0)
