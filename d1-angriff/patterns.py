"""patterns.py M K [one]   T patterns for `d1_search fixed`: all tree shapes on M blocks of two leaves; if 2M != 3K+3 one block
gets the difference (size 2 + 3K+3 - 2M >= 1), all positions up to symmetry. Uses ../gegensuche/blocks.py."""
import sys
sys.path.insert(0, "../gegensuche")
from blocks import automorphisms, shapes  # noqa

m, k = int(sys.argv[1]), int(sys.argv[2])
odd = 2 + 3 * k + 3 - 2 * m
assert odd >= 1
for t in shapes(m):
    auts, seen = automorphisms(t), set()
    for i in range(m):
        z = tuple(odd if j == i else 2 for j in range(m))
        rep = min(tuple(z[j] for j in p) for p in auts)
        if rep not in seen:
            seen.add(rep)
            print(k, ",".join(map(str, rep)), str(t).replace(" ", ""))
