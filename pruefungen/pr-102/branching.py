"""Prepares step (d): exact tensor Phi in the coordinates y = (x, eps, n eps, 1), points of B and listed arms."""
import pickle, random, subprocess, sys
from itertools import product
from math import lcm, floor
from own import *
L = lift()


def tensor(kind):
    """Phi[a][b][c] as fractions. Kind 0: free vertex, 1..3: swap with a block of that size."""
    bl = [block(kind)] if kind else []
    tt = (((0, 1), 3), 2) if kind else ((0, 1), 2)           # T: 01 | 2 block
    ts = (((0, 3), 1), 2) if kind else tt                    # S: 0 block | 1 2
    U = [[unit(c, i) for c in range(5)] for i in (0, 1)]
    U = U[0] + U[1]
    full, only = {}, {}
    for a, b, c in product(range(10), repeat=3):
        if a >= 5 and b >= 5 and c >= 5:
            continue
        for store, s in ((full, ts), (only, tt)):
            z = piece(tt, s, [U[a], U[b], U[c]] + bl)
            v = F([[sum(P[i][j] for P in z.values()) for j in range(2)] for i in range(3)], kind)
            if v:
                store[a, b, c] = v
    P = [[v if j >= 5 else Fr(0) for j, v in enumerate(r)] for r in L]       # same n, arm not rebuilt

    def pull(G, X, Y, Z):
        for M in (X, Y, Z):                                          # contract the first index, append the new one
            H = {}
            for (a, b, c), v in G.items():
                for j in range(8):
                    if M[a][j]:
                        H[b, c, j] = H.get((b, c, j), 0) + v * M[a][j]
            G = H
        return G
    R = pull(full, L, L, L)
    for t in ((L, P, P), (P, L, P), (P, P, L)):
        for k, v in pull(only, *t).items():
            R[k] = R.get(k, 0) - v
    return R


def value(R, y1, y2, y3):
    return sum(v * y1[a] * y2[b] * y3[c] for (a, b, c), v in R.items())


def test(R, kind, rng):
    """Lemma 2 against the direct recursion for whole pairs"""
    def arm(size):
        n = rng.randint(1, size - 2)
        z, z0 = block(n), block(n)
        while n < size:
            w = rng.choice([1, 2]) if size - n > 1 else 1
            tt, ts = (rng.choice(SWAPS), rng.choice(SWAPS)) if w == 2 else ((0, 1), (0, 1))
            z = piece(tt, ts, [z] + [block(1)] * w)
            n += w
        return z, n
    tt = (((0, 1), 3), 2) if kind else ((0, 1), 2)
    ts = (((0, 3), 1), 2) if kind else tt
    A = [arm(rng.randint(3, 7)) for _ in range(3)]
    bl = [block(kind)] if kind else []
    N = sum(n for _, n in A) + kind
    tot = lambda z: [[sum(P[i][j] for P in z.values()) for j in range(2)] for i in range(3)]
    whole = F(tot(piece(tt, ts, [z for z, _ in A] + bl)), N)
    single = sum(F(close(z, block(N - n)), N) for z, n in A)
    assert whole - single == value(R, *[ycoord(z, n) for z, n in A])


rng = random.Random(5)
T = []
for kind in range(4):
    R = tensor(kind)
    for _ in range(25):
        test(R, kind, rng)
    T.append(R)
print("Lemma 2: 100 random branchings, whole pair minus single arms equals Phi, exact", flush=True)
(_, _, BV), _ = pickle.load(open("/tmp/pr102_regions.pkl", "rb"))
built = pickle.load(open("/tmp/pr102_built.pkl", "rb"))
control = len(sys.argv) > 1                  # control: all accounts a set to 0, must give negative values
par = lambda n: [Fr(-1, 2)**n, n * Fr(-1, 2)**n, Fr(1)]
pts = [(list(s[:5]) + par(n), min(s[5:])) for n, v in built.items() for s in v]
small = [p[0] for p in pts]
pts += [(v[:5] + [Fr(0), Fr(0), Fr(1)], v[5]) for v in BV]
z = small + [v[:5] + [Fr(e, 512), Fr(9 * f, 512), Fr(1)] for v in BV for e in (1, -1) for f in (1, -1)]
assert all(abs(c) <= 1 for v in z for c in v)
q = lambda c: str(floor(c * 2**28 + Fr(1, 2)))
lines = ["%d %d %d" % (4, len(pts), len(z))] + [" ".join(map(q, y)) + " " + str(0 if control else floor(a * 2**56)) for y, a in pts] + [" ".join(map(q, y)) for y in z]
for R in T:
    den = lcm(*[v.denominator for v in R.values()])
    lines.append(str(den))
    lines += [str(int(R.get(k, 0) * den)) for k in product(range(8), repeat=3)]
open("/tmp/pr102_branching.txt", "w").write("\n".join(lines))
subprocess.run("/tmp/pr102_branching < /tmp/pr102_branching.txt", shell=True)
