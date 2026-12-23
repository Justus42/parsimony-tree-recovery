"""Excess e of random long pairs along a path, exact integers (no part of the proof).
Every link is rebuilt (no free vertex in between) or, in the second half, half of the links."""
import json
import random
from fractions import Fraction as Fr
from model import Link, start, trees


REG = json.load(open("region4.json"))
PICK = [1, 2, 6, 7, 8]
MID, LAST = Fr(898, 10**7) - Fr(1, 10**7), -Fr(5989, 10**7)      # printed by certify.py 4
seen = [0, 0]


def check_state(v, n):
    if n >= REG["N0"]:
        x = [int(v[i]) for i in PICK]
        for row, b in zip(REG["D"], REG["s"]):
            assert sum(c * z for c, z in zip(row, x)) * 10**8 <= b * 2**n
        seen[0] += 1


def excess(first, links, last):
    """links: list of Link; returns (n, e) from the sums over all characters"""
    v, n = start(first).astype(object), first
    rest = [ln.n for ln in links]
    s1 = s2 = 0
    for j, ln in enumerate(links):
        d = sum(rest[j + 1:]) + last
        if ln.tree_t != ln.tree_s:
            f = [ln.moments(i)[1:].astype(object) @ v for i in (1, 2, 3)]
            while len(f) < d:                              # f(d) = 3 f(d-2) + 2 f(d-3)
                f.append(3 * f[-2] + 2 * f[-3])
            a = f[d - 1]
            f = -Fr(int(a[1]), 18) - Fr(694, 1800) * int(a[0])
            assert f >= (MID if d >= 3 else LAST) * 2 ** (n + ln.n + d)
            seen[1] += 1
            s1 += int(a[0])
            s2 += int(a[1])
        v = ln.matrix().astype(object) @ v
        n += ln.n
        check_state(v, n)
    n += last
    # e H(1) = -1/2 E[theta^2 W] - 7/6 E[theta W], H(1) = -E[theta W], theta here scaled by 3
    return n, Fr(s2, 18) / Fr(s1, 3) + Fr(7, 6)


if __name__ == "__main__":
    rng = random.Random(5)
    T = {w: trees(list(range(w + 1))) for w in (1, 2, 3, 4)}
    for part in (1.0, 0.5):
        for wmax in (2, 3, 4):
            for r in (2, 5, 15, 40):
                low = None
                for _ in range(60 if r < 40 else 15):
                    links = []
                    for _ in range(r):
                        w = rng.randint(2, wmax) if rng.random() < part else 1
                        a = rng.choice(T[w])
                        b = rng.choice([t for t in T[w] if t != a]) if w > 1 else a
                        links.append(Link(a, b, [rng.choice((1, 1, 2, 3)) for _ in range(w)]))
                    if all(ln.tree_t == ln.tree_s for ln in links):
                        continue
                    n, e = excess(rng.randint(1, 3), links, rng.randint(1, 3))
                    if n >= 9 and (low is None or e < low[1]):
                        low = (n, e)
                print("share rebuilt %.1f, up to %d blocks per link, %2d links: smallest e = %.4f (n = %d)" %
                      (part, wmax, r, low[1], low[0]), flush=True)
    print("all %d states with n >= 9 lie in region4.json, all %d values f_j respect the bounds" % tuple(seen))
