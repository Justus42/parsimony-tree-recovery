"""Counterexamples listed in ../versuche/kirschen-induktion.md, recounted over all 2^n characters with plain Fitch (own code)."""
from itertools import product
from math import comb


def nodes(tree, x):
    """(message, changes) of every rooted subtree; messages 0, 1 or None (both colours possible)"""
    out = {}

    def rec(u):
        if isinstance(u, int):
            r = (x[u], 0)
        else:
            (a, c), (b, d) = rec(u[0]), rec(u[1])
            if a is None or b is None:
                r = (b if a is None else a, c + d)
            else:
                r = (a, c + d) if a == b else (None, c + d + 1)
        out[u] = r
        return r
    rec(tree)
    return out


def leaves(u):
    return 1 if isinstance(u, int) else leaves(u[0]) + leaves(u[1])


def level(T, n, k):
    return [x for x in product((0, 1), repeat=n) if nodes(T, x)[T][1] == k]


def score(chars, S):
    return sum(nodes(S, x)[S][1] for x in chars)


def pendant(n, k, size, value):
    """sum of value(message, changes) over A_k of a tree that contains a rooted subtree with `size` leaves"""
    cat = 0
    for i in range(1, size):
        cat = (cat, i)
    whole = cat
    for i in range(size, n):
        whole = (whole, i)
    return sum(value(*nodes(whole, x)[cat]) for x in level(whole, n, k))


def move(t, j, i):
    """leaf j becomes the sibling of leaf i"""
    def cut(u):
        if isinstance(u, int):
            return None if u == j else u
        a, b = cut(u[0]), cut(u[1])
        return b if a is None else a if b is None else (a, b)

    def put(u):
        return (i, j) if u == i else u if isinstance(u, int) else (put(u[0]), put(u[1]))
    return put(cut(t))


def cherries(t):
    n, out = leaves(t), set()

    def rec(u):
        """set of leaves"""
        if isinstance(u, int):
            return frozenset([u])
        s = rec(u[0]) | rec(u[1])
        for c in (s, frozenset(range(n)) - s):
            if len(c) == 2:
                out.add(c)
        return s
    rec(t)
    return out


# 1. conflicts at a single node of S
T, S = (0, (1, (((2, 4), 3), 5))), (0, (((1, 2), (3, 4)), 5))
A = level(T, 6, 1)
v = ((1, 2), (3, 4))
here = sum(nodes(S, x)[v[0]][0] is not None and nodes(S, x)[v[1]][0] is not None and nodes(S, x)[v][0] is None for x in A)
B = level(S, 6, 1)
there = sum(nodes(S, x)[v[0]][0] is not None and nodes(S, x)[v[1]][0] is not None and nodes(S, x)[v][0] is None for x in B)
print(f"1. conflicts at one node of S, n=6 k=1: {here} over A_k(T), {there} over A_k(S)")
assert here < there

# 2. agreements at a single node of S
T, S = (0, (1, ((3, 5), (6, (2, 4))))), (0, (((1, 2), (3, (4, 5))), 6))
v = S[1]


def agree(x):
    r = nodes(S, x)
    return r[v[0]][0] is not None and r[v[0]][0] == r[v[1]][0]


here, there = sum(map(agree, level(T, 7, 1))), sum(map(agree, level(S, 7, 1)))
print(f"2. agreements at one node of S, n=7 k=1: {here} over A_k(T), {there} over A_k(S)")
assert here > there

# 3. changes inside a subtree of S, without the correction for the neutral message
T, S = (0, (((2, 4), ((8, 7), (1, 3))), (6, 5))), (0, ((5, 6), (((4, 2), (1, 3)), (8, 7))))
A = level(T, 9, 2)
raw = sum(nodes(S, x)[S[1]][1] for x in A)
cor = sum(2 * nodes(S, x)[S[1]][1] - (nodes(S, x)[S[1]][0] is None) for x in A)
print(f"3. subtree of S with 8 leaves, n=9 k=2: changes {raw}, bound {pendant(9, 2, 8, lambda m, c: c)};"
      f"  corrected (times 2) {cor}, bound {pendant(9, 2, 8, lambda m, c: 2 * c - (m is None))}")
assert raw < pendant(9, 2, 8, lambda m, c: c)

# 4. ratio comparison with the closest neighbour (2, 2, 2, n-6)
T = (0, (((3, 1), (((2, 4), ((5, 11), (6, 9))), (7, 8))), 10))
S = (0, ((((((5, 11), (7, 8)), (6, 9)), (3, 1)), (2, 4)), 10))
d = [0] * 7
for x in product((0, 1), repeat=12):
    t = nodes(T, x)[T][1]
    d[t] += nodes(S, x)[S][1] - t
h = [sum(d[:k + 1]) for k in range(7)]
hs = [0] + [2 ** j * comb(5 - j, j) for j in range(3)]
print(f"4. H for n=12: {h[1:4]}, closest neighbour {hs[1:4]} (up to a factor)")
assert h[2] * hs[1] < h[1] * hs[2]

# 5. making a cherry of S also a cherry of T
T = (0, ((2, ((((4, 6), 5), ((1, 8), 11)), 9)), ((10, 3), 7)))
S = (0, ((2, ((((1, (((4, (10, 3)), 8), 6)), 5), 11), 9)), 7))
N = len(level(T, 12, 3))
g = score(level(T, 12, 3), S) - 3 * N
after = {}
for c in cherries(S) - cherries(T):
    i, j = sorted(c)
    for a, b in ((i, j), (j, i)):
        after[a, b] = score(level(move(T, a, b), 12, 3), S) - 3 * N
print(f"5. n=12 k=3: excess {g}; after moving leaf a next to b in T: {after}")
assert min(after.values()) > g

# 6. common split: replacing one side of S by the side of T
T1, S1 = ((2, 0), ((4, 5), (3, 1))), (((1, 3), (2, 0)), (5, 4))
T2, S2 = (((7, 11), 10), ((6, 9), 8)), (((8, 9), 7), ((10, 11), 6))
A = level((T1, T2), 12, 3)
g, a, b = (score(A, X) - 3 * len(A) for X in ((S1, S2), (T1, S2), (S1, T2)))
print(f"6. common split, n=12 k=3: excess {g}; left side replaced {a}, right side replaced {b}, mean {(a + b) / 2}")
assert a > g > (a + b) / 2

# 7. statement V: subtree of S with the correction, n = 15
T = (3, (((((4, 9), (8, 5)), (6, 2)), ((12, 10), (((1, 11), 13), (7, 0)))), 14))
tau = ((1, 11), ((7, 0), ((12, 10), (((4, 9), ((8, 5), (6, 2))), (14, 3)))))
val = lambda m, c: 2 * c - (m is None)
here, bound = sum(val(*nodes(tau, x)[tau]) for x in level(T, 15, 4)), pendant(15, 4, 14, val)
print(f"7. V, tau with 14 of 15 leaves, n=15 k=4: {here}, bound {bound}")
assert here < bound

# 8. exact formula if the left side differs by one nearest neighbour interchange (blocks of sizes 1, 2, 1)
T1, S1 = ((0, (1, 2)), 3), ((0, 3), (1, 2))
T2, S2 = ((4, 5), (6, (7, 8))), ((4, 8), ((6, 5), 7))
left, P = [0] * 12, [0] * 12
for x in product((0, 1), repeat=9):
    t = nodes((T1, T2), x)[(T1, T2)][1]
    left[t] += nodes((S1, S2), x)[(S1, S2)][1] - nodes((T1, S2), x)[(T1, S2)][1]
for y in product((0, 1), repeat=5):
    x = (0,) * 4 + y
    a, b = nodes(T2, x)[T2], nodes(S2, x)[S2]
    if a[0] == b[0] == 0:
        P[a[1]] += 1
right = [2 * ((P[j - 1] if j else 0) - (P[j - 2] if j > 1 else 0)) for j in range(12)]     # 2z(1-z) X_1 X_2 X_1 P
print(f"8. G(S1.S2) - G(T1.S2) by k: {left[:6]}, formula {right[:6]}")
assert left == right
