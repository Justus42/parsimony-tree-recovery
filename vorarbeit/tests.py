"""Exploratory tests for Fischer's conjecture (k <= (n-3)/3). Evidence only, not a proof.

A character is a map leaves -> {1, 2}. A_k(T) = all characters with parsimony score exactly k on T.
Fixed seed and fixed sample sizes, so the output is reproducible.
"""
import random
from math import comb

import numpy as np

random.seed(20261222)


# ---------- counting formula for NNI neighbours ----------
def poly(n):
    """Coefficients of P_n(x) = sum_k C(n-k-1, k) 2^k x^k."""
    return [comb(n - k - 1, k) * 2**k for k in range((n - 1) // 2 + 1)]


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def coef(q, i):
    return q[i] if 0 <= i < len(q) else 0


# ---------- trees as nested pairs, scored with Fitch's algorithm ----------
def size(t):
    return 1 if not isinstance(t, tuple) else 1 + size(t[0]) + size(t[1])


def insert(t, x):
    if not isinstance(t, tuple) or random.random() < 1 / size(t):
        return (t, x)
    a, b = t
    if random.random() < size(a) / (size(a) + size(b)):
        return (insert(a, x), b)
    return (a, insert(b, x))


def random_tree(leaves):
    leaves = list(leaves)
    random.shuffle(leaves)
    t = leaves[0]
    for x in leaves[1:]:
        t = insert(t, x)
    return t


def score(t, X):
    def f(t):
        if not isinstance(t, tuple):
            return X[t], 0
        a, sa = f(t[0])
        b, sb = f(t[1])
        i = a & b
        u = i == 0
        return np.where(u, a | b, i).astype(np.uint8), sa + sb + u.astype(np.int16)
    return f(t)[1]


def splits(t, n):
    s = set()

    def g(t):
        m = 1 << t if not isinstance(t, tuple) else g(t[0]) | g(t[1])
        s.add(min(m, (1 << n) - 1 - m))
        return m
    g(t)
    return frozenset(s)


def subtrees(t):
    return [t] if not isinstance(t, tuple) else [t] + subtrees(t[0]) + subtrees(t[1])


def prune(t, p):
    if t is p:
        return None
    if not isinstance(t, tuple):
        return t
    a, b = prune(t[0], p), prune(t[1], p)
    return b if a is None else a if b is None else (a, b)


def spr(t):
    p = random.choice(subtrees(t)[1:])
    return insert(prune(t, p), p)


def characters(n):
    ch = np.arange(2**n, dtype=np.int64)
    return [(1 + ((ch >> i) & 1)).astype(np.uint8) for i in range(n)]


def balanced(v):
    return v[0] if len(v) == 1 else (balanced(v[:len(v) // 2]), balanced(v[len(v) // 2:]))


def caterpillar(n):
    t = 0
    for i in range(1, n):
        t = (t, i)
    return t


# ---------- test 1: formula against direct counting ----------
checked = 0
for _ in range(60):
    n = random.randint(4, 11)
    cuts = sorted(random.sample(range(1, n), 3))
    parts = [range(a, b) for a, b in zip([0] + cuts, cuts + [n])]
    t1, t2, t3, t4 = (random_tree(p) for p in parts)
    T, S = ((t1, t2), (t3, t4)), ((t1, t4), (t3, t2))
    q = [1]
    for p in parts:
        q = mul(q, poly(len(p)))
    X = characters(n)
    sT, sS = score(T, X), score(S, X)
    for k in range(1, n // 2 + 1):
        m = sT == k
        direct = int(sS[m].sum()) - k * int(m.sum())
        assert direct == 2 * (coef(q, k - 1) - coef(q, k - 2)), (n, k, parts)
        checked += 1
print("1. formula equals direct count in", checked, "cases (60 random NNI pairs, n = 4..11)")

# ---------- test 2: every NNI size pattern up to n = 60 ----------
patterns = 0
violations = 0
sharp = []
for n in range(4, 61):
    first = None
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            ab = mul(poly(a), poly(b))
            for c in range(b, (n - a - b) // 2 + 1):
                q = mul(ab, mul(poly(c), poly(n - a - b - c)))
                patterns += 1
                for k in range(1, n // 2 + 1):
                    if coef(q, k - 1) <= coef(q, k - 2):  # T is not strictly better
                        first = k if first is None else min(first, k)
                        violations += k <= (n - 3) // 3
                        break
    sharp.append((n, first, (n - 3) // 3))
print("2. size patterns:", patterns, "| violations with k <= (n-3)/3:", violations)
print("   n where the first failure is not at floor((n-3)/3) + 1:",
      [s for s in sharp if s[1] != s[2] + 1])

# ---------- test 3: random other trees ----------
for n, k, trees in [(8, 2, 400), (9, 2, 400), (12, 3, 300), (13, 3, 200), (15, 4, 80)]:
    X = [x[:2**(n - 1)] for x in characters(n)]  # one of each pair of complementary characters
    tested = bad = 0
    margin = None
    for i in range(trees):
        T = [caterpillar(n), balanced(list(range(n)))][i] if i < 2 else random_tree(range(n))
        m = score(T, X) == k
        Y = [x[m] for x in X]
        base, own = k * int(m.sum()), splits(T, n)
        for start in range(3):  # greedy search for the best competitor
            C, best = T, None
            for _ in range(start):
                C = spr(C)
            for _ in range(60):
                D = spr(C)
                if splits(D, n) == own:
                    continue
                s = int(score(D, Y).sum())
                tested += 1
                bad += s <= base
                margin = (s - base) / int(m.sum()) if margin is None else min(margin, (s - base) / int(m.sum()))
                if best is None or s <= best:
                    C, best = D, s
    note = "outside the range, failure expected" if 3 * k > n - 3 else "in range"
    print(f"3. n={n} k={k}: {trees} trees, {tested} competitors, not worse than T: {bad}, "
          f"smallest margin {margin:.4f} ({note})")
