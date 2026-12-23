"""Exact tests on random large pairs (up to 70 leaves) with a common frame and random swaps.

Tests: P+ (F_K > 0), the ordering principle V (F_K / [w^K]u^(n-2) does not increase),
(R) (j+1) r_(j+1) <= 2 (n-5-j) r_j, and log-concavity of r.
Usage: python3 large_pairs.py seed seconds
"""
import random
import sys
import time

from core import F, G, add, mul


def join_message(a, b):
    return ((a + b > 0) - (a + b < 0)), int(a * b == -1)


def pair_message(m):
    return join_message(*m)


def left_triple(m):
    a, c = join_message(m[0], m[1])
    b, d = join_message(a, m[2])
    return b, c + d


def right_triple(m):
    return left_triple((m[0], m[2], m[1]))


# table: (T message, S message) -> (number by t, sum of s - t by t)
LEAF = {(1, 1): ([1], [0]), (-1, -1): ([1], [0])}


def merge(children, rule_t, rule_s):
    out = {}

    def rec(i, p, q, N, D):
        if i == len(children):
            mt, ct = rule_t(p)
            ms, cs = rule_s(q)
            N2 = [0] * ct + N
            D2 = [0] * ct + add(D, [(cs - ct) * x for x in N])
            old = out.get((mt, ms))
            out[(mt, ms)] = (N2, D2) if old is None else (add(old[0], N2), add(old[1], D2))
            return
        for (a, b), (N1, D1) in children[i].items():
            rec(i + 1, p + (a,), q + (b,), mul(N, N1), add(mul(D, N1), mul(N, D1)))

    rec(0, (), (), [1], [0])
    return out


def r_from_table(table):
    """Attach one more leaf (state 1) at the root and read off r."""
    D = [0]
    for (p, q), (N, Dd) in table.items():
        ct, cs = int(p == -1), int(q == -1)
        D = add(D, [0] * ct + add(Dd, [(cs - ct) * x for x in N]))
    r, total = [], 0
    for x in D[1:]:
        total += x
        r.append(total)
    assert total == 0
    while r and r[-1] == 0:
        r.pop()
    return r


def random_table(depth, rng, swap_rate):
    if depth == 0:
        if rng.random() < 0.6:
            return merge([LEAF, LEAF], pair_message, pair_message), 2
        return LEAF, 1
    if rng.random() < swap_rate:
        parts = [random_table(max(0, depth - 1 - rng.randrange(2)), rng, swap_rate) for _ in range(3)]
        return merge([p[0] for p in parts], left_triple, right_triple), sum(p[1] for p in parts)
    a = random_table(depth - 1, rng, swap_rate)
    b = random_table(max(0, depth - 1 - rng.randrange(3)), rng, swap_rate)
    return merge([a[0], b[0]], pair_message, pair_message), a[1] + b[1]


def main():
    rng, end = random.Random(int(sys.argv[1])), time.time() + float(sys.argv[2])
    bad = dict.fromkeys(("P+", "V", "R", "log-concave", "control e=4"), 0)
    pairs, largest = 0, 0
    while time.time() < end:
        table, m = random_table(rng.randrange(2, 6), rng, rng.choice([0.2, 0.5, 0.8, 1]))
        n = m + 1
        if not 9 <= n <= 70:
            continue
        r = r_from_table(table)
        if not r:
            continue
        pairs, largest = pairs + 1, max(largest, n)
        g = [G(r, n, K) for K in range(61)]
        bad["P+"] += any(x <= 0 for x in g)
        bad["V"] += any(b > a for a, b in zip(g, g[1:]))
        bad["R"] += any((j + 1) * r[j + 1] > 2 * (n - 5 - j) * r[j] for j in range(len(r) - 1))
        bad["log-concave"] += any(r[j] ** 2 < r[j - 1] * r[j + 1] for j in range(1, len(r) - 1))
        bad["control e=4"] += G(r, n, 1, 4) > G(r, n, 0, 4)
    print(f"seed {sys.argv[1]}: {pairs} pairs, n <= {largest}, K <= 60, violations {bad}")


if __name__ == "__main__":
    main()
