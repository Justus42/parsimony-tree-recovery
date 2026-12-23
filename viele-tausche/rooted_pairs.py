"""Where P (number of colourings with both messages 1, weighted by the cost in T) is not >= 0 after multiplication
with u^(W - n).  Search with exact coefficients up to order KMAX - 1 in w; evidence only (versuche/viele-tausche.md).

usage: python3 rooted_pairs.py seconds
1. arbitrary random rooted pairs on n leaves, W = 2, 3, 4
2. pairs U_j made by exchanges along a path with gaps of exactly 0, exactly 1, or 0 and 1 blocks mixed, W = 2
"""
import random
import sys
import time

from model import JOIN, S3, T3, X, add, apply, block, evaluate, join_block, op, triple
from nonneg import U

KMAX = 40


def first_negative(P, e):
    """smallest k < KMAX with [w^k] P(z) u^e < 0, or None"""
    from math import factorial
    for k in range(KMAX):
        # [w^k] w^t u^(3t+e) = U(3t+e, k-t)/(k-t)!, multiplied by k!
        if sum(c * U(3 * t + e, k - t) * (factorial(k) // factorial(k - t)) for t, c in enumerate(P) if t <= k) < 0:
            return k
    return None


def random_tree(leaves, rng):
    nodes = list(leaves)
    while len(nodes) > 1:
        a = nodes.pop(rng.randrange(len(nodes)))
        b = nodes.pop(rng.randrange(len(nodes)))
        nodes.append((a, b))
    return nodes[0]


def count_P(T, S, n):
    """colourings with both messages 1, by cost in T"""
    P = [0] * (n + 1)
    for m in range(1 << n):
        f = [1 if m >> i & 1 else -1 for i in range(n)]
        u, c = evaluate(T, f)
        if u == 1 and evaluate(S, f)[0] == 1:
            P[c] += 1
    return P


def arbitrary(seconds, rng):
    t0, seen = time.time(), {}
    while time.time() - t0 < seconds:
        n = rng.randint(3, 10)
        P = count_P(random_tree(range(n), rng), random_tree(range(n), rng), n)
        r = seen.setdefault(n, [0, 0, 0, 0])
        r[0] += 1
        for i, W in enumerate((2, 3, 4)):
            r[i + 1] += first_negative(P, W - n) is not None
    for n in sorted(seen):
        print('n=%d pairs %d, negative at W=2: %d, W=3: %d, W=4: %d' % ((n,) + tuple(seen[n])))


def close_exchanges(seconds, rng, gaps):
    t0, cases, bad, smallest = time.time(), 0, 0, None
    while time.time() - t0 < seconds:
        s = [rng.choice((1, 2)) for _ in range(3)]
        v, n = triple(*s), sum(s)
        for _ in range(rng.randint(1, 7)):
            for _ in range(rng.choice(gaps)):
                d = rng.choice((1, 2))
                v, n = apply(join_block(d), v), n + d
            cases += 1
            if first_negative(add(X(n), add(v[2], v[3]), -1), 2 - n) is not None:
                bad, smallest = bad + 1, min(n, smallest or n)
            b, c, a = (rng.choice((1, 2)) for _ in range(3))
            kind = rng.randrange(4)
            if kind < 3:
                arms = [block(b), block(c)]
                arms.insert(kind, None)
                v, n = apply(op(T3, S3, kind, arms), v), n + b + c
            else:
                v, n = apply(op(JOIN, JOIN, 0, (None, triple(a, b, c))), v), n + a + b + c
    print('exchanges with gaps %s: %d states, negative at W=2: %d, smallest n: %s' % (gaps, cases, bad, smallest))


if __name__ == '__main__':
    s = float(sys.argv[1])
    for gaps in ((0,), (1,), (0, 1)):
        close_exchanges(s / 6, random.Random(1), gaps)
    arbitrary(s / 2, random.Random(2))
