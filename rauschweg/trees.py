"""Shared helpers. Unrooted tree = (0, rest), rest a nested tuple of leaves 1..n-1.
A colouring is a bit mask x; bit i set means colour +1 at leaf i. All arrays are integer valued."""
import functools
import random
from fractions import Fraction
from math import comb

import numpy as np


def lengths(tree, n):
    """Parsimony length of every colouring (Fitch), array of size 2^n."""
    idx = np.arange(1 << n)

    def rec(t):
        if isinstance(t, int):
            return np.where((idx >> t) & 1 == 1, 2, 1), np.zeros(1 << n, np.int64)
        a, ca = rec(t[0])
        b, cb = rec(t[1])
        meet = a & b
        return np.where(meet > 0, meet, a | b), ca + cb + (meet == 0)

    return rec(tree)[1]


def message(t, idx):
    """Fitch message (+1, 0, -1) at the root of a rooted tree, and the length."""
    if isinstance(t, int):
        return 2 * ((idx >> t) & 1) - 1, np.zeros(len(idx), np.int64)
    u, a = message(t[0], idx)
    v, b = message(t[1], idx)
    return np.sign(u + v), a + b + (u * v == -1)


def insertions(t, leaf):
    yield (t, leaf)
    if not isinstance(t, int):
        for a in insertions(t[0], leaf):
            yield (a, t[1])
        for b in insertions(t[1], leaf):
            yield (t[0], b)


def all_trees(n):
    cur = [(1, 2)]
    for leaf in range(3, n):
        cur = [u for t in cur for u in insertions(t, leaf)]
    return [(0, t) for t in cur]


def random_tree(n, rng):
    ls = list(range(1, n))
    rng.shuffle(ls)
    t = (ls[0], ls[1])
    for leaf in ls[2:]:
        t = rng.choice(list(insertions(t, leaf)))
    return (0, t)


def remove(t, leaf):
    if isinstance(t, int):
        return None if t == leaf else t
    a, b = remove(t[0], leaf), remove(t[1], leaf)
    return b if a is None else a if b is None else (a, b)


def move_leaf(tree, n, rng):
    leaf = rng.randrange(1, n)
    return (0, rng.choice(list(insertions(remove(tree[1], leaf), leaf))))


def shape(tree):
    """Canonical form of the unlabelled unrooted tree."""
    adj = {}
    cnt = [1000]

    def rec(x):
        if isinstance(x, int):
            adj.setdefault(x, [])
            return x
        v = cnt[0]
        cnt[0] += 1
        adj[v] = []
        for c in x:
            u = rec(c)
            adj[v].append(u)
            adj[u].append(v)
        return v

    a, b = rec(tree[0]), rec(tree[1])
    adj[a].append(b)
    adj[b].append(a)

    def form(v, parent):
        return tuple(sorted(form(u, v) for u in adj[v] if u != parent))

    return min(form(v, None) for v in adj if v >= 1000)


def shape_representatives(n, seed=1, tries=4000):
    rng = random.Random(seed)
    reps = {}
    for _ in range(tries):
        t = random_tree(n, rng)
        reps.setdefault(shape(t), t)
    return [reps[s] for s in sorted(reps)]


@functools.lru_cache(None)
def popcount(n):
    p = np.zeros(1 << n, np.int64)
    for i in range(n):
        p += (np.arange(1 << n) >> i) & 1
    return p


def walsh(a):
    """Unnormalised integer Walsh transform: sum over x of a(x) * prod_{i in B} x_i, up to (-1)^|B|."""
    a = np.array(a, dtype=np.int64)
    size, h = len(a), 1
    while h < size:
        a = a.reshape(-1, 2, h)
        a = np.concatenate([a[:, :1] + a[:, 1:], a[:, :1] - a[:, 1:]], 1).reshape(-1)
        h *= 2
    return a


def weight(t_len, k, a):
    """[z^k] (1+2z)^a z^{t(x)} for every colouring x."""
    tab = np.array([comb(a, i) * 2**i for i in range(k + 1)], dtype=np.int64)
    j = k - t_len
    return np.where(j >= 0, tab[np.maximum(j, 0)], 0)


def products(T, S, n, k, a, t_len=None):
    """c(B) = 2^(2n) * what(B) * What(B), W = s - t, exact integers."""
    t_len = lengths(T, n) if t_len is None else t_len
    return walsh(weight(t_len, k, a)) * walsh(lengths(S, n) - t_len)


def nonneg_on_unit_interval(coef, depth=12):
    """Exact test: is sum coef[d] r^d >= 0 on [0,1]? Bernstein coefficients with bisection.
    Returns True (proved), False (a negative value was found) or None (undecided)."""
    m = len(coef) - 1
    b = [sum(Fraction(comb(i, d) * int(coef[d]), comb(m, d)) for d in range(i + 1)) for i in range(m + 1)]
    todo = [(b, depth)]
    undecided = False
    while todo:
        b, dep = todo.pop()
        if b[0] < 0 or b[-1] < 0:
            return False
        if min(b) >= 0:
            continue
        if dep == 0:
            undecided = True
            continue
        left, right, cur = [b[0]], [b[-1]], b
        while len(cur) > 1:
            cur = [(x + y) / 2 for x, y in zip(cur, cur[1:])]
            left.append(cur[0])
            right.append(cur[-1])
        todo += [(left, dep - 1), (right[::-1], dep - 1)]
    return None if undecided else True

