"""Exact test of the noise path N and of the leaf order O for one tree T per shape and ALL trees S.
usage: exhaustive.py n k a part parts"""
import sys

import numpy as np

from trees import all_trees, lengths, nonneg_on_unit_interval, popcount, products, shape_representatives


def order_exists(c, n):
    """Is there an order of the leaves along which g(A) = sum_{B subset A} c(B) never increases when a leaf is dropped?
    Second value: does dropping any single leaf from the full set lower g?"""
    g = c.copy()
    for i in range(n):
        g = g.reshape(-1, 2, 1 << i)
        g[:, 1] += g[:, 0]
        g = g.reshape(-1)
    full, idx = (1 << n) - 1, np.arange(1 << n)
    first = all(g[full] >= g[full ^ (1 << i)] for i in range(n))
    ok = []
    for i in range(n):
        has = (idx >> i) & 1 == 1
        good = has.copy()
        good[has] = g[has] >= g[idx[has] ^ (1 << i)]
        ok.append(good)
    reach = np.zeros(1 << n, bool)
    reach[0] = True
    for _ in range(n):
        new = reach.copy()
        for i in range(n):
            new |= ok[i] & reach[idx ^ (1 << i)]
        reach = new
    return bool(reach[full]), first


def main():
    n, k, a, part, parts = map(int, sys.argv[1:6])
    d = np.arange(n + 1)
    pop = popcount(n)
    reps = shape_representatives(n)
    pairs = noise_bad = undecided = no_order = first_bad = lead_bad = 0
    example = order_example = None
    trees = all_trees(n)[part::parts]
    for T in reps:
        t_len = lengths(T, n)
        for S in trees:
            c = products(T, S, n, k, a, t_len)
            if not c.any():
                continue  # S = T
            pairs += 1
            C = np.zeros(n + 1, np.int64)
            np.add.at(C, pop, c)
            res = nonneg_on_unit_interval((d * C)[2:])
            if res is False:
                noise_bad += 1
                example = example or (T, S)
            undecided += res is None
            lead_bad += C.sum() <= 0
            o, f = order_exists(c, n)
            no_order += not o
            if not o:
                order_example = order_example or (T, S)
            first_bad += not f
    print(f"n={n} k={k} a={a} part {part}/{parts}: shapes {len(reps)}, pairs {pairs}, lead <= 0: {lead_bad}, "
          f"noise path not monotone: {noise_bad} (undecided {undecided}), no leaf order: {no_order}, "
          f"some first leaf fails: {first_bad}", example or "",
          order_example or "", flush=True)


if __name__ == "__main__":
    main()
