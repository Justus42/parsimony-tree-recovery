"""Theorem 1: 3 l(x,T) = n - sum over inner nodes of u_L u_R - u_root^2."""
import itertools
import random
import sys
import numpy as np
from trees import all_trees, costs, message, patterns, random_tree

sys.setrecursionlimit(10000)


def check(t, n, col):
    total = [0]
    c = costs(t, col, lambda a, b: total.__setitem__(0, total[0] + a * b))
    l, u = np.minimum(*c), message(c)
    return l, bool((3 * l == n - total[0] - u * u).all()), bool((3 * l == n - total[0]).all())


def inner_nodes(t):
    return 0 if not isinstance(t, tuple) else 1 + inner_nodes(t[0]) + inner_nodes(t[1])


def brute(t, x):
    """Number of changes by trying every colouring of the inner nodes (third method)."""
    best = 99
    for inner in itertools.product((0, 1), repeat=inner_nodes(t)):
        it, changes = iter(inner), 0

        def walk(s):
            nonlocal changes
            if not isinstance(s, tuple):
                return x[s]
            c = next(it)
            for child in s:
                step = walk(child) != c          # evaluate first: walk() changes the counter itself
                changes += step
            return c
        walk(t)
        best = min(best, changes)
    return best


def reroot(t, rng):
    """The same unrooted tree with the root moved to a random other edge."""
    for _ in range(rng.randrange(1, 40)):
        a, b = t if rng.random() < .5 else t[::-1]
        if isinstance(a, tuple):
            c, d = a if rng.random() < .5 else a[::-1]
            t = (c, (d, b))
    return t


rng = random.Random(107)
count = without = 0
for n in range(1, 9):
    col = patterns(n)
    for t in all_trees(n):
        _, good, no_root = check(t, n, col)
        assert good, t
        count += 1
        without += no_root
print(f"all {count} rooted trees with 1 to 8 leaves, all characters: ok")
print(f"control: without the root term the formula holds for {without} of them")

count = 0
for n in range(1, 7):
    ts = all_trees(n)
    for t in rng.sample(ts, min(len(ts), 60)):
        l = check(t, n, patterns(n))[0]
        for v in range(1 << n):
            assert brute(t, [(v >> i) & 1 for i in range(n)]) == l[v]
            count += 1
print(f"lengths against all colourings of the inner nodes: {count} cases ok")

chars = moved = 0
for i in range(3000):
    n = rng.choice([9, 15, 30, 80, 200, 400])
    t = random_tree(range(n), rng)
    p = rng.choice([.5, .5, .2, .05])
    col = list((np.random.default_rng(i).random((n, 400)) < p).astype(np.int64))
    l, good, _ = check(t, n, col)
    r = reroot(t, rng)
    l2, good2, _ = check(r, n, col)
    assert good and good2 and (l == l2).all()
    chars += 400
    moved += r != t
print(f"3000 random trees with up to 400 leaves, {chars} characters, root moved in {moved}: ok")
