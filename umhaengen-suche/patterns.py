"""patterns.py M K SIZES|n=N   input lines for exhaust: all shapes t on M blocks with all sizes, up to symmetry

K is the number of changes or inf:<x> (limit, see exhaust.cpp). Sizes: "n=15" = all compositions of 15,
or a comma list to choose from (0 = infinite; then at least one block is infinite)."""
import sys
from itertools import combinations, product
sys.path.insert(0, "../gegensuche")
from blocks import automorphisms, shapes  # noqa

M, K, what = int(sys.argv[1]), sys.argv[2], sys.argv[3]
if what.startswith("n="):
    n = int(what[2:])
    vec = [tuple(b - a for a, b in zip((0,) + c, c + (n,))) for c in combinations(range(1, n), M - 1)]
else:
    vec = [v for v in product([int(x) for x in what.split(",")], repeat=M) if 0 in v]
for t in shapes(M):
    auts = automorphisms(t)
    for v in vec:
        if all(v <= tuple(v[i] for i in p) for p in auts):
            print(K, ",".join(map(str, v)), str(t).replace(" ", ""))
