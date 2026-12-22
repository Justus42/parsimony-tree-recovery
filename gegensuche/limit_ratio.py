"""Exact integers: the tightest 5-block pattern T = ((((A,2),1),2'),B), T' = ((A,2'),(2,(B,1)))
at n = 3k+3 for growing n. Prints min over A of excess(T') / best NNI excess at the edges
between blocks."""
from blocks import *
from blocks import _mul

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
        for a, b in zip(lt[mixed == m], lu[mixed == m]):
            if a != b and 0 <= k - a < len(poly):
                total += int(b - a) * poly[k - a]
    return 2 * total


for n in (15, 24, 45, 90, 150, 300, 600):
    k, mid, best = n // 3 - 1, (n - 5) // 2, None
    for A in range(max(1, mid - 6), min(n - 6, mid + 6) + 1):
        z = [A, 2, n - 5 - A, 1, 2]
        size = lambda x: sum(z[i] for i in leaves(x))
        v = min(nni(size(a[0]), size(a[1]), size(b[0]), size(b[1]), k) for a, b in edge_views(t)
                if not isinstance(a, int) and not isinstance(b, int))
        r = excess(z, k) / v
        if best is None or r < best[0]:
            best = (r, A)
    print(f"n={n} k={k} min ratio={best[0]:.6f} at A={best[1]}, B={n - 5 - best[1]}")
