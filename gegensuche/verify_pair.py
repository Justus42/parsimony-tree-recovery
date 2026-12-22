"""verify_pair.py k T T'   exact excess of T' over T, by two unrelated methods

1. Fitch sets on all characters (blocks.py code, every block of size 1).
2. Maximum number of edge-disjoint paths (Menger, max flow; ../nachrechnung/trees.py).
Without arguments: the positive controls outside the range, (8,2), (14,4), (17,5).
"""
import sys
from multiprocessing import Pool
import numpy as np
from blocks import *
sys.path.insert(0, "../nachrechnung")
from trees import changes_by_menger


def fitch_excess(k, t, u):
    n = len(leaves(t))
    f = np.arange(0, 1 << n, 2)
    s = np.array([1 + ((f >> i) & 1) for i in range(n)], np.uint8)
    a, b = change_counts(t, s).astype(int), change_counts(u, s).astype(int)
    return 2 * int((b - a)[a == k].sum()), 2 * int((a == k).sum())


def _one(job):
    k, t, u, n, lo, hi = job
    e = c = 0
    for f in range(lo, hi, 2):
        x = tuple(f >> i & 1 for i in range(n))
        if changes_by_menger(t, x) == k:
            c += 1
            e += changes_by_menger(u, x) - k
    return e, c


def menger_excess(k, t, u, pool):
    n = len(leaves(t))
    step = max(2, (1 << n) // 64)
    r = pool.map(_one, [(k, t, u, n, i, i + step) for i in range(0, 1 << n, step)], chunksize=1)
    return 2 * sum(x[0] for x in r), 2 * sum(x[1] for x in r)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        cases = [(int(sys.argv[1]), eval(sys.argv[2]), eval(sys.argv[3]))]
    else:
        cases = [(2, ((4, 7), ((5, 2), ((0, 1), (3, 6)))), (0, (((2, 5), ((3, 6), (4, 7))), 1)))]
        for z, k in (([1, 1, 1, 1, 6, 2, 1, 1], 4), ([1, 1, 1, 1, 9, 2, 1, 1], 5)):
            t = ((3, 7), ((0, 1), (4, (5, (6, 2)))))
            u = ((3, 7), (((0, 1), 5), (4, (2, 6))))
            v, parts = own_nni(t, z, k)
            print(f"# next pair: T' is not adjacent to T; the best NNI neighbour of T has excess {v}")
            cases.append((k, expand(t, z, parts), expand(u, z, parts)))
    with Pool(2) as pool:
        for k, t, u in cases:
            a, b = fitch_excess(k, t, u), menger_excess(k, t, u, pool)
            print(f"n={len(leaves(t))} k={k} |A_k|={a[1]} excess: Fitch {a[0]}, Menger {b[0]} {'agree' if a == b else 'DISAGREE'}")
            print(f"  T ={t}\n  T'={u}", flush=True)
