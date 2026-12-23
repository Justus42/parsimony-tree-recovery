"""Steps (a) and (c) of BEWEIS.md with own maps: exact values at all vertices of B instead of Farkas multipliers."""
import pickle
from collections import defaultdict
from math import lcm
import numpy as np
from own import *

L = lift()
(BD, Bs, BV), (RD, Rs, RV) = pickle.load(open("/tmp/pr102_regions.pkl", "rb"))
N0 = 9


def corners():
    for a in (1, -1):
        for b in (1, -1):
            yield [Fr(a, 2**N0), Fr(b * N0, 2**N0), Fr(1)]


# distinct links with their rows
L1 = {}
for tt, ts, sz in links(1) + links(2):
    mp, g = link_forms(tt, ts, sz, L)
    L1.setdefault((sum(sz), tuple(map(tuple, mp)), tuple(map(tuple, g))), (tt, ts, sz))
print("distinct links with at most 2 blocks:", len(L1))
app = lambda M, y: [sum(a * b for a, b in zip(r, y) if a and b) for r in M]


def ext(phi, m):
    c = list(phi)
    while len(c) < m + 3:
        c.append(Fr(3, 4) * c[-2] + Fr(1, 4) * c[-3])
    return c[m:m + 3]


# listed states: n -> set of (x, a_3, a_4, a_5); start = one block with n leaves
par = lambda n: [Fr(-1, 2)**n, n * Fr(-1, 2)**n, Fr(1)]
zero = (Fr(0),) * 8
built, fresh = defaultdict(set), []
for n in (1, 2, 3):
    fresh.append((n, zero))
count, tightest = 0, None
seen = set()
while fresh:
    n, st = fresh.pop()
    for (m, mp, g) in L1:
        y = list(st[:5]) + par(n)
        f = app(g, y)
        new = tuple(app(mp, y) + [u + v for u, v in zip(ext(st[5:], m), f[2:])])
        rebuilt = any(new[5:])
        if not rebuilt:
            assert not any(new[:5])
            continue                                      # unbuilt again: one block, the first link follows a block 1..3
        N = n + m
        if N < N0:
            if new not in built[N]:
                built[N].add(new)
                fresh.append((N, new))
        elif (N, new) not in seen:
            seen.add((N, new))
            z = list(new[:5]) + [min(new[5:])]
            gap = min(t - sum(a * b for a, b in zip(d, z) if a and b) for d, t in zip(BD, Bs))
            assert gap >= 0, (N, new)
            tightest = gap if tightest is None else min(tightest, gap)
print("rebuilt arms with n <= 8:", {n: len(built[n]) for n in sorted(built)}, sum(map(len, built.values())))
print("first states with n >= 9: %d, all in B, smallest gap %.2e" % (len(seen), float(tightest)))
print("largest p(1,-1) and |A(1,-1)| in listed arms:", max(float(s[0]) for v in built.values() for s in v), max(abs(float(s[2])) for v in built.values() for s in v))

# step for n >= 9 at all vertices x parity corners, integers
den = [lcm(*[c.denominator for c in v]) for v in BV]
VI = np.array([[int(c * q) for c in v] + [q] for v, q in zip(BV, den)], dtype=object)       # (x, a, 1) * q
qf = np.array([float(q) for q in den])
worst, tested = None, 0
for (m, mp, g) in L1:
    for d in (2, 3, 4):
        for D, s in zip(BD, Bs):
            row = [sum(D[i] * mp[i][j] for i in range(5)) + D[5] * g[d][j] for j in range(8)]
            const = row[7] + (abs(row[5]) + N0 * abs(row[6])) / 2**N0 - s
            r = row[:5] + [Fr(D[5]), const]
            q = lcm(*[c.denominator for c in r])
            val = VI @ np.array([int(c * q) for c in r], dtype=object)
            assert (val <= 0).all()
            tested += 1
            t = -max(float(v) / k for v, k in zip(val, qf)) / q
            worst = t if worst is None else min(worst, t)
print("B -> B: %d inequalities, exact at %d vertices each, smallest gap %.2e" % (tested, len(BV), worst))
pickle.dump({n: sorted(v) for n, v in built.items()}, open("/tmp/pr102_built.pkl", "wb"))
