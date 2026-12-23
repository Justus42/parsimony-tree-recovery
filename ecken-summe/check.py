"""Independent recount of the examples in BERICHT.md: plain Fitch over all 2^n characters, no shared code.

Counts are over all 2^n characters, so they are twice the numbers printed by the C++ programs.
"""
import random
import sys
import numpy as np


def fitch(tree, col, record=None):
    """(changes, message) for all characters at once; message 1, -1 or 0 (tie)"""
    if isinstance(tree, int):
        return np.zeros(col.shape[1], np.int64), col[tree]
    (c, u), (d, v) = fitch(tree[0], col, record), fitch(tree[1], col, record)
    p = u * v
    if record is not None:
        record.append((leaves(tree[0]), leaves(tree[1]), p))
    return c + d + (p == -1), np.sign(u + v)


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def level(T, n, k):
    x = np.arange(1 << n)
    col = np.array([1 - 2 * ((x >> i) & 1) for i in range(n)])
    return col[:, fitch(T, col)[0] == k]


def root_at(tree, leaf):
    """the same unrooted tree, written as (leaf, rest)"""
    def turn(t, rest):              # rest = everything outside t
        if isinstance(t, int):
            return (t, rest) if t == leaf else None
        a, b = t
        return turn(a, b if rest is None else (b, rest)) or turn(b, a if rest is None else (a, rest))
    return turn(tree, None)


def caterpillar(items):
    t = items[0]
    for i in items[1:]:
        t = (t, i)
    return t


def vertices(tree, leaf, chars):
    """[(sizes, contribution)] of the n-1 vertices when the tree is rooted at `leaf`; checks identity (2)"""
    _, rest = root_at(tree, leaf)
    rec = []
    c, m = fitch(rest, chars, rec)
    g = np.where(chars[leaf] * m == -1, -2, chars[leaf] * m)
    s = c + (chars[leaf] * m == -1)
    assert (3 * s == chars.shape[0] - 1 - sum(p for _, _, p in rec) - g).all()
    return [(tuple(sorted((len(a), len(b)))), int(p.sum())) for a, b, p in rec] + [("root", int(g.sum()))]


def splits(tree, everything, whole):
    out = set()

    def run(t, top):
        if isinstance(t, int):
            return
        s = frozenset(leaves(t))
        s = everything - s if min(everything) in s else s
        if (whole or not top) and 1 < len(s) < len(everything) - 1:
            out.add(s)
        run(t[0], False)
        run(t[1], False)
    run(tree, True)
    return out


def clade(T, tau, n, k):
    """(D0, Dz, |A_k|): changes and ties of tau minus those of a clade of the same size"""
    A = level(T, n, k)
    m = len(leaves(tau))
    ref = caterpillar(list(range(n)))
    own = caterpillar(list(range(m)))
    B = level(ref, n, k)
    assert A.shape == B.shape
    (c, u), (d, v) = fitch(tau, A), fitch(own, B)
    return int(c.sum() - d.sum()), int((u == 0).sum() - (v == 0).sum()), A.shape[1]


def excess(T, S, n, k):
    A = level(T, n, k)
    return int(fitch(S, A)[0].sum()) - k * A.shape[1]


def random_tree(items):
    items = list(items)
    while len(items) > 1:
        a = items.pop(random.randrange(len(items)))
        b = items.pop(random.randrange(len(items)))
        items.append((a, b))
    return items[0]


random.seed(1)

# 1. identities (1), (2), and 3E = sum of the vertex deficits
for _ in range(60):
    n = random.randint(6, 10)
    k = random.randint(1, (n - 3) // 3)
    T, S = random_tree(range(n)), random_tree(range(n))
    A = level(T, n, k)
    own = {}
    for l in range(n):
        for size, value in vertices(T, l, A):
            assert own.setdefault(size, value) == value
    B = level(S, n, k)
    for l in range(n):
        for size, value in vertices(S, l, B):
            assert own.setdefault(size, value) == value          # own values depend on sizes only
    for l in range(n):
        assert sum(own[s] - v for s, v in vertices(S, l, A)) == 3 * excess(T, S, n, k)
print("1. identities and 3E = sum of deficits: 60 random pairs, n = 6..10, every root leaf: ok")

# 2. smallest failure of the vertex rule, for every root
T, S = (0, ((((1, 5), 4), 3), 2)), (0, ((1, 3), (2, (4, 5))))
n, k = 6, 1
X = frozenset(range(n))
assert not splits(T, X, False) & splits(S, X, False)
A = level(T, n, k)
own = {s: v for r in (T, (0, caterpillar([(1, 2), (3, 4), 5])), S) for l in range(n) for s, v in vertices(r, l, level(r, n, k))}
print(f"2. vertex rule, n=6 k=1, |A_k|={A.shape[1]}, E={excess(T, S, n, k)}, T={T}, S={S}")
print("   root leaf: (branch sizes, own value, value in S)")
for l in range(n):
    rows = [(s, own[s], v) for s, v in vertices(S, l, A)]
    assert any(v > o for _, o, v in rows)
    print(f"   {l}:", *rows)

# 3. sorted rule

def dominated(small, large):
    return all(q <= p for p, q in zip(large, small))


for T, S, n, k in [
        ((((((((((2, 0), 6), 4), 8), 1), 5), 9), 7), 3),
         (((9, ((0, ((4, 1), 2)), 6)), 3), (7, (8, 5))), 10, 2),
        ((((5, (1, 6)), (((4, 8), 7), 10)), (((3, 9), 2), 0)),
         ((5, 3), (((10, (9, 6)), ((7, 4), (2, 1))), (0, 8))), 11, 1)]:
    A = level(T, n, k)
    X = frozenset(range(n))
    assert not splits(T, X, False) & splits(S, X, False)
    a, b = ([sorted(v for _, v in vertices(t, l, A)) for l in range(n)] for t in (T, S))
    same = sum(dominated(b[l], a[l]) for l in range(n))
    free = sum(dominated(q, p) for p in a for q in b)
    print(f"3. sorted rule, n={n} k={k}, E={excess(T, S, n, k)}: holds for {same} of {n} common root leaves, "
          f"{free} of {n * n} pairs of root leaves; root leaf 0: T {a[0]}  S {b[0]}")
    assert same == 0

# 4. clade rule for arbitrary pairs: no constant works at n = 15, k = 4, 14 leaves
first = ((3, (((((4, 9), (8, 5)), (6, 2)), ((12, 10), (((1, 11), 13), (7, 0)))), 14)),
         ((1, 11), ((7, 0), ((12, 10), (((4, 9), ((8, 5), (6, 2))), (14, 3))))))
second = ((((((12, 5), (8, 2)), ((4, 6), ((1, 0), ((((10, 14), 11), 9), 13)))), (7, 3))),
          (((((12, 5), ((8, 2), (7, 3))), (4, 6)), (0, 1)), ((11, (14, 10)), 9)))
for T, tau in (first, second):
    d0, dz, size = clade(T, tau, 15, 4)
    X = frozenset(range(15))
    common = len(splits(T, X, False) & splits(tau, X, True))
    bound = f"c <= {d0 / dz:.4f}" if dz > 0 else f"c >= {d0 / dz:.4f}"
    print(f"4. clade rule, n=15 k=4 m=14: D0={d0} Dz={dz} of |A_k|={size}, shared splits {common}: needs {bound}")

# 5. equality without shared splits: one leaf carried from one end of a caterpillar to the other
for n, k in ((9, 2), (12, 3), (15, 4)):
    T = caterpillar(list(range(n)))
    rest = caterpillar(list(range(n - 1)))
    tau = root_at(rest, 0)
    S = (tau, n - 1)
    X = frozenset(range(n))
    assert not splits(T, X, False) & splits(S, X, False)
    d0, dz, size = clade(T, tau, n, k)
    e = excess(T, S, n, k)
    print(f"5. far leaf, n={n} k={k}: D0={d0} Dz={dz}, E={e}, |A_k|/(k+2)={size / (k + 2):g}")
    assert d0 == 0 and e * (k + 2) == size

# 6. control: just outside the range the checker does see T lose, also without a shared split
for T, S, n, k in [((((2, ((5, 3), 7)), 4), ((6, (9, (1, 0))), 8)), ((((6, 9), 5), 3), ((4, (((7, 2), 0), 1)), 8)), 10, 3)]:
    X = frozenset(range(n))
    assert not splits(T, X, False) & splits(S, X, False)
    print(f"6. control n={n} k={k} (outside the range): E={excess(T, S, n, k)}")
    assert excess(T, S, n, k) < 0
# 7. n = 21, k = 6 (only with argument "large", about 1 GB of memory): E < |A_k|/(k+2) without a shared split
if "large" in sys.argv[1:]:
    n, k = 21, 6
    middle = [10, 9, 7, 6, 14, 1, 16, 3, 15, 2, 4, 19, 13, 20, 12]
    T = caterpillar([18, 11, 5, 8] + middle + [17, 0])
    S = ((17, caterpillar([(10, (8, 5))] + middle[1:] + [0, 18])), 11)
    X = frozenset(range(n))
    assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
    assert not splits(T, X, False) & splits(S, X, False)
    size, e = level(T, n, k).shape[1], excess(T, S, n, k)
    print(f"7. n=21 k=6: E={e}, |A_k|={size}, |A_k|/(k+2)={size / (k + 2):g}")
    assert 0 < e < size / (k + 2)

print("ALL OK")
