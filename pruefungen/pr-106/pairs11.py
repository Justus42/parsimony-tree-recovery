"""n, k at which the conjecture fails: ordered pairs of shapes (T, S) with E <= 0 among all trees one regraft away.  pairs11.py SHAPES K"""
import sys
from direct import *
def code(adj, n):
    from functools import lru_cache
    def go(v, p): return "." if v < n else "(" + "".join(sorted(go(u, v) for u in adj[v] if u != p)) + ")"
    return min("[" + "".join(sorted((go(a, b), go(b, a)))) + "]" for a in adj for b in adj[a] if a < b)
ls = open(sys.argv[1]).read().split("\n")[:-1]; k = int(sys.argv[2]); n = ls[0].count(",") + 1; T = [edges(eval(l)) for l in ls]; num = {code(A, n): i for i, A in enumerate(T)}; low = {}
for i, A in enumerate(T):
    t = scores(A, n); own = splits(A, n)
    for B in regrafts(A):
        if splits(B, n) != own:
            e = E(t, scores(B, n), k)
            if e <= 0: j = num[code(B, n)]; low[i, j] = min(low.get((i, j), 0), e)
print(f"n = {n}, k = {k}: (shape of T, shape of S): least E up to colour swap", low)
