"""Which sequences of r survive if all blocks are merged one after the other?  Sign of [z^k] at n = 3k + 3 for k = 120 (a hint, not a proof).

usage: pattern.py pairs_m.txt [number of pairs]
"""
import itertools
import sys
from collections import Counter

import merge_check as mc

lines = open(sys.argv[1]).read().splitlines()
lines = lines[:int(sys.argv[2])] if len(sys.argv) > 2 else lines
seen = Counter()
for line in lines:
    T, S = mc.parse(line)
    m = max(map(int, line.replace("|", " ").split())) + 1
    F0, good = mc.start(T, S, m), []
    for rs in itertools.product((1, 2), repeat=m - 1):
        F, f, N = F0, m, m
        for r in rs:
            F, f, N = mc.merge(F, f, r), f - 1, N + 4 * r
        if mc.coefficient(F[0], F[1], 3 * 120 + 3 - N, 120) > 0:
            good.append(rs)
    seen[tuple(good)] += 1
for good, c in seen.items():
    print(f"{sys.argv[1]}: {c} pairs with {len(good)} of {2 ** (m - 1)} sequences positive; most steps with r = 1: {max(g.count(1) for g in good)}")
