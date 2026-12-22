#!/usr/bin/env python3
"""Reviewer's plausibility check for pull request 52, not a proof.

Random pairs of different trees at the smallest n of claim 3, all 2^n characters, scores by Fitch's rule.
Positive control: n = 8, k = 2, where Fischer's Example 1 has a different tree with a smaller sum.
"""
import random
import numpy as np


def random_tree(n, rng, shape):
    """Edges as a nested tuple rooted at leaf 0; shape 0: random insertion, 1: caterpillar."""
    leaves = list(range(1, n))
    rng.shuffle(leaves)
    t = leaves[0]
    for x in leaves[1:]:
        t = (t, x) if shape else insert(t, x, rng)
    return t


def size(t):
    return 1 if isinstance(t, int) else 1 + size(t[0]) + size(t[1])


def insert(t, x, rng):
    if isinstance(t, int):
        return (t, x)
    i = rng.randrange(size(t))
    if i == 0:
        return (t, x)
    if i <= size(t[0]):
        return (insert(t[0], x, rng), t[1])
    return (t[0], insert(t[1], x, rng))


def splits(t, n):
    out = set()

    def go(u):
        s = frozenset([u]) if isinstance(u, int) else go(u[0]) | go(u[1])
        out.add(s)
        return s
    go(t)
    return {s for s in out if 1 < len(s) < n - 1}


def scores(t, n):
    c = np.arange(1 << n, dtype=np.uint32)
    total = np.zeros(1 << n, dtype=np.uint8)

    def go(u):
        if isinstance(u, int):
            return (1 + ((c >> u) & 1)).astype(np.uint8)
        a, b = go(u[0]), go(u[1])
        i = a & b
        total[...] += i == 0
        return np.where(i == 0, a | b, i)
    total += (go(t) & go(0)) == 0
    return total


def compare(t, s, n, k):
    a, b = scores(t, n), scores(s, n)
    m = a == k
    return int(a[m].sum(dtype=np.int64)), int(b[m].sum(dtype=np.int64))


def neighbour(t, rng):
    """One nearest neighbour interchange at a random inner edge below the root."""
    if isinstance(t, int):
        return t
    a, b = t
    if rng.random() < 0.5:
        a, b = b, a
    if isinstance(a, int) or rng.random() < 0.5 and not isinstance(b, int):
        return (a, neighbour(b, rng))
    return ((a[0], b), a[1])


if __name__ == "__main__":
    rng = random.Random(52)
    worse = 0
    for _ in range(4000):
        a = random_tree(8, rng, 0)
        b = neighbour(a, rng)
        if splits(a, 8) != splits(b, 8):
            x, y = compare(a, b, 8, 2)
            worse += y < x
    print("control n=8 k=2: pairs where another tree has a smaller sum:", worse)
    assert worse > 0
    for k, n, rounds in ((2, 11, 600), (3, 16, 150), (4, 21, 6)):
        pairs, smallest = 0, None
        for r in range(rounds):
            a = random_tree(n, rng, r % 3 == 0)
            b = neighbour(a, rng) if r % 2 else random_tree(n, rng, 0)
            if splits(a, n) == splits(b, n):
                continue
            x, y = compare(a, b, n, k)
            pairs += 1
            assert x < y, (a, b, n, k, x, y)
            smallest = min(smallest or 9.0, y / x)
        print(f"k={k} n={n}: {pairs} pairs, always smaller on T, least quotient {smallest:.6f}")
