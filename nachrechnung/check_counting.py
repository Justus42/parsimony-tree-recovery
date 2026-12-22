"""Positive control for the counting code itself."""
from math import comb
from trees import *

# Sequence of unrooted binary tree shapes, and (2n-5)!! labelled trees.
SHAPES = {4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 6, 10: 11, 11: 18, 12: 37}
for n, want in SHAPES.items():
    assert len(all_shapes(n)) == want, n
for n in range(4, 9):
    T = [splits(t) for t in all_trees(n)]
    want = 1
    for i in range(3, 2 * n - 4, 2):
        want *= i
    assert len(T) == len(set(T)) == want
print("tree generation: shapes n=4..12 and labelled trees n=4..8 have the known counts")

checked = 0
for n in range(4, 9):
    C = Characters(n)
    for t in all_shapes(n):
        A = C.classes(t)
        assert sum(a.bit_count() for a in A) == 2**n
        for k in range(1, len(A)):
            # known size of A_k: (2n-3k)/k * C(n-k-1, k-1) * 2^k
            assert A[k].bit_count() * k == (2 * n - 3 * k) * comb(n - k - 1, k - 1) * 2**k
        for f in range(2**n):
            states = [(f >> i) & 1 for i in range(n)]
            k = next(k for k, a in enumerate(A) if a >> f & 1)
            assert k == changes_by_menger(t, states)
            assert k == changes_by_definition(t, states)
            checked += 1
print(f"change number: Fitch = definition = Menger for {checked} (shape, character) pairs, n=4..8")
