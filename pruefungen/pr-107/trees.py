"""Independent basics for the review of pull request 107 (nothing imported from the author's folder).

A rooted tree is a leaf number or a pair of trees.  Lengths come from the two-state cost recursion
(cheapest colouring of the inner nodes), not from message rules.
"""
import random
import numpy as np


def all_trees(n):
    """All rooted binary trees on leaves 0..n-1, built by inserting one leaf after the other."""
    level = [0]
    for leaf in range(1, n):
        level = [s for t in level for s in insertions(t, leaf)]
    return level


def insertions(t, leaf):
    yield (t, leaf)
    if isinstance(t, tuple):
        for s in insertions(t[0], leaf):
            yield (s, t[1])
        for s in insertions(t[1], leaf):
            yield (t[0], s)


def random_tree(leaves, rng=random):
    """Random shape: uniform splits, caterpillar-like and balanced trees all occur."""
    items, mode = list(leaves), rng.random()
    rng.shuffle(items)
    while len(items) > 1:
        i = rng.randrange(len(items)) if mode < .5 else (len(items) - 1 if mode < .75 else 0)
        a = items.pop(i)
        j = rng.randrange(len(items)) if mode < .5 or rng.random() < .1 else (len(items) - 1 if mode < .75 else 0)
        items[j] = (items[j], a)
        if mode >= .75:
            items.append(items.pop(j))
    return items[0]


def patterns(n):
    x = np.arange(1 << n)
    return [((x >> i) & 1).astype(np.int64) for i in range(n)]


def costs(t, col, visit=None):
    """(c0, c1): least number of changes below the root if the root has colour 0 / 1."""
    if not isinstance(t, tuple):
        big = 10 ** 6
        return big * col[t], big * (1 - col[t])
    a, b = costs(t[0], col, visit), costs(t[1], col, visit)
    if visit:
        visit(message(a), message(b))
    return tuple(np.minimum(a[i], a[1 - i] + 1) + np.minimum(b[i], b[1 - i] + 1) for i in (0, 1))


def message(c):
    """1: colour 0 is cheaper at the root, -1: colour 1 is cheaper, 0: tie."""
    return np.sign(c[1] - c[0])


def length_and_message(t, col):
    c = costs(t, col)
    return np.minimum(*c), message(c)


def shift(t, d):
    return (shift(t[0], d), shift(t[1], d)) if isinstance(t, tuple) else t + d
