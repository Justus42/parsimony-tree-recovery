"""P_k, c_{k-1}, N_k for concrete pairs by Menger (max flow, ../nachrechnung) and by Fitch sets."""
import sys
from multiprocessing import Pool
import numpy as np
from blocks import *
sys.path.insert(0, "../nachrechnung")
from trees import changes_by_menger, splits as ref_splits



def expand2(t, sizes):
    shapes_ = {1: None, 2: (None, None), 3: (None, (None, None))}
    return expand(t, sizes, [shapes_[z] if z < 4 else cat(z) for z in sizes])


def cat(z):
    return None if z == 1 else (None, cat(z - 1))


def _row(job):
    t, u, n, f = job
    x = tuple(f >> i & 1 for i in range(n))
    return changes_by_menger(t, x), changes_by_menger(u, x)


def summary(ts, k):
    ts = np.asarray(ts)
    a, b = ts[:, 0], ts[:, 1]
    q = b[a == k] - k
    return tuple(int(2 * v) for v in (np.maximum(q, 0).sum(), ((a <= k - 1) & (b >= k)).sum(), np.maximum(-q, 0).sum()))


if __name__ == "__main__":
    # T is a caterpillar of blocks; (L) fails at n = 3k+3 twice and at n = 3k+4 once
    six = (((((0, 1), 3), 4), 5), 2), ((4, 5), (1, (2, (0, 3))))
    eight = (((((((0, 1), 3), 4), 5), 6), 7), 2), (((2, 6), 7), (5, ((0, 3), (1, 4))))
    with Pool(4) as pool:
        for (t, u), z, k in ((six, [2] * 6, 3), (six, [2, 2, 2, 5, 2, 2], 4), (eight, [2] * 8, 4)):
            T, V = expand2(t, z), expand2(u, z)
            n = sum(z)
            assert ref_splits(T) != ref_splits(V)
            m = pool.map(_row, [(T, V, n, f) for f in range(0, 1 << n, 2)], chunksize=256)
            f = np.arange(0, 1 << n, 2)
            s = np.array([1 + ((f >> i) & 1) for i in range(n)], np.uint8)
            q = np.stack([change_counts(T, s), change_counts(V, s)], 1).astype(int)
            a, b = summary(m, k), summary(q, k)
            print(f"n={n} k={k} T={T} T'={V}\n  Menger: P={a[0]} c={a[1]} N={a[2]}   Fitch: P={b[0]} c={b[1]} N={b[2]}   "
                  f"{'agree' if a == b else 'DISAGREE'}; (L) c >= N is {'true' if a[1] >= a[2] else 'FALSE'}, (U) P > c is {'true' if a[0] > a[1] else 'FALSE'}")
