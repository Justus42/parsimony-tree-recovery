"""One rebuilt link (at most six blocks): e >= 2/15 for n >= 9, with the own model. By the recursion in one block size
it is enough to take all sizes in {1,2,3} with n >= 9 and all sizes with 9 <= n <= 11. Exact integers."""
import itertools
import numpy as np
from fractions import Fraction as Fr
from links import Table, start, BLOCK, class_of, normal, sankoff, VEC

START = {d: np.array([BLOCK[d][0, 0] + BLOCK[d][1, 0], 0, 0, 0, BLOCK[d][2, 0],
                      BLOCK[d][0, 1] + BLOCK[d][1, 1], 0, 0, 0, BLOCK[d][2, 1]]) for d in range(1, 9)}
low, cnt, zero = None, 0, set()
for w in (2, 3, 4):
    tab = Table(w)
    off = ~np.eye(len(tab.trees), dtype=bool)
    for inner in itertools.combinations_with_replacement(range(1, 8), w):
        for d in range(1, 8):
            R = None
            for a in range(1, 8):
                n = a + d + sum(inner)
                small = max(inner + (a, d)) <= 3
                if not ((small and n >= 6) or 9 <= n <= 11):
                    continue
                if R is None:
                    R = tab.moments(inner, d)[off]
                m = R @ START[a]                             # sums of theta W, theta^2 W
                assert (m[:, 0] < 0).all()                   # H(1) > 0
                e = m[:, 1] / (6 * m[:, 0]) + 7 / 6
                cnt += len(e) if n >= 9 else 0
                i = int(e.argmin())
                ex = Fr(int(m[i, 1]), 6 * int(m[i, 0])) + Fr(7, 6)
                if n >= 9 and (low is None or ex < low[0]):
                    low = (ex, n, a, inner, d)
                if n < 9 and ex < Fr(1, 100):
                    zero.add((ex, tuple(sorted(inner + (a, d)))))
print("%d cases with n >= 9, smallest e = %s at n = %d, sizes %d | %s | %d" % (cnt, *low))
print("e < 1/100 for n <= 8:", sorted(zero))
