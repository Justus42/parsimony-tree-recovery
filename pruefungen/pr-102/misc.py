"""Theorem 4, block recursion, the pair (2,2,2,2) and regular families with many branchings."""
import random
from own import *

rng = random.Random(11)
tot = lambda z: [[sum(P[i][j] for P in z.values()) for j in range(2)] for i in range(3)]
J0 = ((0, 1), (0, 1))


def side(depth):
    """rooted pair with branchings, swaps and pieces with five arms, any shape"""
    if depth == 0:
        d = rng.randint(1, 3)
        return block(d), d
    q = rng.random()
    if q < 0.3:
        (a, n), (b, m) = side(depth - 1), side(depth - 1)
        return piece(*J0, [a, b]), n + m
    k = 3 if q < 0.7 else 4
    tr = rooted(list(range(k)))
    parts = [side(depth - 1)] + [side(rng.randint(0, 1) if depth > 1 else 0) for _ in range(k - 1)]
    return piece(rng.choice(tr), rng.choice(tr), [p for p, _ in parts]), sum(n for _, n in parts)


def five(z, n):
    """alpha, gamma, zeta, beta, beta2 straight from their definition, theta_P = t - n/3"""
    val, r = (1, -1, 0), [Fr(0)] * 5
    for (a, b), P in z.items():
        u, v = val[a], val[b]
        q = v * v - u * u
        for i, (w, k) in enumerate(((u * (v - u), 0), (u * u * q, 0), (q, 1), (u * (v - u), 1), (u * u * q, 1))):
            r[i] += w * Fr(P[k][0], 3**k * 2**n)
    return r


big = 0
for _ in range(60):
    (x, n), (y, m) = side(rng.randint(1, 4)), side(rng.randint(1, 4))
    whole = F(close(x, y), n + m) - F(close(x, block(m)), n + m) - F(close(block(n), y), n + m)
    (a, g, z, b, c), (a_, g_, z_, b_, c_) = five(x, n), five(y, m)
    d = Fr(1, 100)
    assert whole == -z * z_ / 2 - (c * g_ + g * c_ + b * a_ + a * b_) / 4 - (Fr(5, 12) - d / 4) * (a * a_ + g * g_)
    big = max(big, n + m)
print("Theorem 4: 60 random pairs with branchings and pieces with up to five arms, up to %d leaves, exact" % big)

for _ in range(20):
    x, n = side(3)
    f = {d: F(close(x, block(d)), n + d) for d in range(1, 10)}
    assert all(f[d] == Fr(3, 4) * f[d - 2] + Fr(1, 4) * f[d - 3] for d in range(4, 10))
print("block recursion F(d) = 3/4 F(d-2) + 1/4 F(d-3): exact for 20 pairs, d = 4..9")

for s in ((2, 2, 2, 2), (1, 1, 1, 1), (2, 2, 2, 3), (2, 2, 2, 60)):
    M = close(piece(SWAPS[0], SWAPS[1], [block(d) for d in s[:3]]), block(s[3]))
    print("one swap, no branching, blocks", s, ": e = %.4f" % float(excess(M, sum(s))))

one = lambda z: piece(*J0, [z, block(2)])
worst = (9,)
for blocks in ((2, 2, 2), (1, 1, 1), (1, 2, 2), (2, 2, 1)):
    for kind in ("free pieces with block 2", "swaps with blocks 2, 2", "alternating"):
        for gap in (0, 1, 2, 6):
            z, n, br = piece(SWAPS[0], SWAPS[1], [block(d) for d in blocks]), sum(blocks), 0
            for level in range(6):
                for g in range(gap):
                    if kind[0] == "f" or kind[0] == "a" and g % 2:
                        z, n = one(z), n + 2
                    else:
                        z, n = piece(SWAPS[0], SWAPS[1], [z, block(2), block(2)]), n + 4
                e = float(excess(close(z, z), 2 * n))
                if br and e < worst[0]:
                    worst = (e, blocks, kind, gap, 2 * br, 2 * n)
                z, n, br = piece(*J0, [z, z]), 2 * n, 2 * br + 1
                if n > 1500:
                    break
print("balanced families with up to 62 branchings: smallest e = %.4f, tips %s, between branchings %d x %s, %d branchings, n = %d" % (worst[0], worst[1], worst[3], worst[2], worst[4], worst[5]))
