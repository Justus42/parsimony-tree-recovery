"""Checks blocks.py against direct enumeration of all 2^n characters."""
import random
import sys
import numpy as np
from blocks import *
sys.path.insert(0, "../nachrechnung")
import trees as ref

assert [len(shapes(m)) for m in range(4, 10)] == [1, 1, 2, 2, 4, 6]
assert [len({splits(t) for t in all_trees(m)}) for m in range(4, 8)] == [3, 15, 105, 945]
for m in range(4, 9):       # orbit counting: number of labelled trees
    f = 1
    for i in range(2, m + 1):
        f *= i
    assert sum(f // len(automorphisms(t)) for t in shapes(m)) == len(all_trees(m))

rng = random.Random(1)
def random_shape(z):
    if z == 1:
        return None
    a = rng.randrange(1, z)
    return random_shape(a), random_shape(z - a)

cases = nn = 0
for n in range(6, 13):
    ch = ref.Characters(n)
    for m in (4, 5, 6, 7):
        if m > n:
            continue
        for _ in range(12):
            t = rng.choice(shapes(m)); u = rng.choice(all_trees(m))
            sizes = compositions(n, m); sizes = sizes[rng.randrange(len(sizes))]
            parts = [random_shape(int(z)) for z in sizes]
            T, V = expand(t, sizes, parts), expand(u, sizes, parts)
            A = ch.classes(T)
            ks = np.arange(1, len(A))
            w, l = weights(t, np.repeat(sizes[None], len(ks), 0), ks)
            e = 2 * ((change_counts(u, states(m)).astype(int) - l) @ w)
            for k in ks:
                assert e[k - 1] == ch.total(V, A[k]) - ch.total(T, A[k]), (T, V, k)
                cases += 1
            # best NNI neighbour with optimal block shapes vs direct
            k = int(rng.choice(ks))
            v, p = own_nni(t, [int(z) for z in sizes], k)
            T = expand(t, sizes, p)
            direct = min(ch.total(((a[0], b[0]), (a[1], b[1])), A2) - ch.total(T, A2)
                         for A2 in [ch.classes(T)[k]] for a, b in ref.edges(T)
                         if not isinstance(a, int) and not isinstance(b, int))
            assert v == direct, (v, direct); nn += 1
print(f"block excess = direct count in {cases} random cases, n = 6..12, m = 4..7")
print(f"best-NNI value for optimal block shapes = direct count in {nn} cases")
