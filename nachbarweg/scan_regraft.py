"""One regrafting step: is Delta_k > 0 for every path?  Delta depends on B and the multiset of part sizes only
(section 6), so partitions suffice.  usage: scan_regraft.py k [n]   (default n = 3k+3)"""
import sys
from polys import X, coef, growth, partitions, regraft_closed

k = int(sys.argv[1])
n = int(sys.argv[2]) if len(sys.argv) > 2 else 3 * k + 3
base = 2 * growth(X(n - 6), k - 1)
low, cnt = {}, 0
for B in range(1, n - 2):
    for d in partitions(n - B):
        if len(d) < 3:
            continue
        v = coef(regraft_closed(B, d), k)
        cnt += 1
        key = min(len(d), 7)
        if key not in low or v < low[key][0]:
            low[key] = (v, B, d)
print(f"k={k} n={n} cases {cnt}, all positive: {min(v[0] for v in low.values()) > 0}, neighbour (2,2,2,n-6): {base};",
      "smallest by number of parts (7 = 7 or more):", {a: low[a][0] for a in sorted(low)})
