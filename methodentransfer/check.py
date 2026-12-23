"""Exact checks behind BERICHT.md. Sankoff's algorithm on all 2^(n-1) characters, integers only.

Independent of screen.py, family.py and search.cpp (those use Fitch's algorithm or a recursion).
Trees are nested pairs; a rooted tree is read as unrooted. Usage: python3 check.py
"""
import itertools
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def lengths(tree, n):
    """l(x, tree) for all x with colour 0 at leaf 0; bit i-1 of x is the colour of leaf i."""
    x = np.arange(1 << (n - 1), dtype=np.int64)

    def cost(t):
        if isinstance(t, int):
            c = np.zeros_like(x) if t == 0 else (x >> (t - 1)) & 1
            return (100 * c).astype(np.int16), (100 * (1 - c)).astype(np.int16)
        parts = [cost(u) for u in t]
        return tuple(sum(np.minimum(p[c], p[1 - c] + 1) for p in parts) for c in (0, 1))

    assert sorted(leaves(tree)) == list(range(n))
    return np.minimum(*cost(tree)).astype(np.int64)


def lead(t, s, k):
    """D_k / 2: sum of s - t over the characters with t = k (up to colour exchange)."""
    return int((s - t)[t == k].sum())


def r_vector(t, s):
    return [int(v) for v in np.cumsum([lead(t, s, k) for k in range(1, int(t.max()) + 1)])]


def caterpillar(order):
    tree = order[0]
    for i in order[1:]:
        tree = (tree, i)
    return tree


def moved_leaf(n):
    return caterpillar(list(range(n))), caterpillar(list(range(1, n)) + [0])


print("1. Newton with a binomial reference (ultra-log-concavity), one leaf moved along a caterpillar")
for n in (14, 17, 18, 20):
    T, S = moved_leaf(n)
    r = r_vector(lengths(T, n), lengths(S, n))
    order = n - 5
    fixed = r[1] ** 2 * (order - 1) < 2 * order * r[0] * r[2]
    any_order = r[1] ** 2 < 2 * r[0] * r[2]
    plain = all(r[j] ** 2 >= r[j - 1] * r[j + 1] for j in range(1, len(r) - 1))
    print(f"   n={n} r={r[:4]}... order n-5 violated: {fixed}, every order violated: {any_order}, plain log-concave: {plain}")
    assert fixed and plain and any_order == (n >= 18)
    assert r[0] == n - 3 and r[1] == (n - 3) * (n - 5) and 3 * r[2] == 2 * n**3 - 33 * n**2 + 178 * n - 315

print("2. Negative type (squared distance) fails for four trees with six leaves, k = 1")
trees = [(((0, ((1, 2), 3)), 4), 5), (((0, (1, 2)), (3, 4)), 5), ((((0, 1), 2), (3, 4)), 5), (((((0, 1), 3), 2), 4), 5)]
ls = [lengths(t, 6) for t in trees]
E = [[lead(a, b, 1) + lead(b, a, 1) for b in ls] for a in ls]
c = (-2, 3, -3, 2)
value = sum(c[i] * c[j] * E[i][j] for i in range(4) for j in range(4))
print("   E =", E, " weights", c, " sum c_i c_j E_ij =", value, "(negative type needs <= 0)")
assert sum(c) == 0 and value > 0

print("3. Fourier signs on four leaves: a sum of cuts would need all of them <= 0")
t = lengths(((0, 1), (2, 3)), 4)
x = np.arange(8)
odd = np.array([bin(i).count("1") & 1 for i in x])
four = int((t * (1 - 2 * odd)).sum())
print("   8 * coefficient of the full set {0,1,2,3} =", four)
assert four > 0

print("4. Joint law of (t, s) is not TP2, smallest case found: six leaves")
found = None
a = lengths(trees[0], 6)
for perm in itertools.permutations(range(6)):
    b = lengths(caterpillar(list(perm)), 6)
    m = [[int(((a == i) & (b == j)).sum()) for j in (0, 1, 2, 3)] for i in (0, 1, 2, 3)]
    if any(m[i][j] * m[i + 1][j + 1] < m[i][j + 1] * m[i + 1][j] for i in range(3) for j in range(3)):
        found = perm, m
        break
print("   T =", trees[0], " S = caterpillar", found[0], " table t by s:", found[1])

print("5. Linear recoding of the characters (sieve A), n = 9, k = 2")
tree = (0, ((((1, 4), 8), (((2, 6), 3), 5)), 7))
cols = [93, 58, 59, 226, 43, 21, 61, 162]
t = lengths(tree, 9)
image = np.zeros(256, dtype=np.int64)
for i, col in enumerate(cols):
    image ^= np.where((np.arange(256) >> i) & 1, col, 0)
assert sorted(image) == list(range(256))
s = t[image]
print("   same distribution:", sorted(t) == sorted(s), " lead D_2 =", 2 * lead(t, s, 2))
assert sorted(t) == sorted(s) and lead(t, s, 2) < 0

print("6. Quartets on which two trees differ are not the bases of a matroid (six leaves)")


def split(tree, q):
    n = 6
    l = lengths(tree, n)

    def value(pair):
        # quartet split = the pair with cost 1 when the other leaves are chosen best
        best = 99
        rest = [i for i in range(n) if i not in q]
        for bits in itertools.product((0, 1), repeat=len(rest)):
            col = {**{i: int(i in pair) for i in q}, **dict(zip(rest, bits))}
            if col[0]:
                col = {i: 1 - v for i, v in col.items()}
            best = min(best, int(l[sum(col[i] << (i - 1) for i in range(1, n))]))
        return best

    return [p for p in itertools.combinations(q, 2) if q[0] in p and value(p) == 1]


bad = None
for order in itertools.permutations(range(6)):
    T6, S6 = trees[0], caterpillar(list(order))
    B = {frozenset(q) for q in itertools.combinations(range(6), 4) if split(T6, q) != split(S6, q)}
    for P, Q in itertools.permutations(B, 2):
        for i in P - Q:
            if not any(P - {i} | {j} in B for j in Q - P):
                bad = order, sorted(P), sorted(Q), i
    if bad:
        break
print("   T =", trees[0], " S = caterpillar", bad[0], ": from", bad[1], "leaf", bad[3], "has no replacement in", bad[2])

print("7. Controls: the known loser at n = 8, k = 2, and the caterpillar family inside the range")
T8, S8 = (((0, 1), (2, 3)), ((4, 5), (6, 7))), (((0, 1), (4, 5)), ((2, 3), (6, 7)))
r = r_vector(lengths(T8, 8), lengths(S8, 8))
print("   r =", r, " D_2 =", 2 * (r[1] - r[0]))
for n in range(9, 17):
    T, S = moved_leaf(n)
    a, b = lengths(T, n), lengths(S, n)
    assert all(lead(a, b, k) > 0 for k in range(1, n // 3))
print("8. Local exchange by single leaves stops at n = 4v: blocks 0011 joined to a tree, no flip raises t")


def one_length(tree, colour):
    def rec(t):
        if isinstance(t, int):
            return {colour[t]}, 0
        (a, x), (b, y) = rec(t[0]), rec(t[1])
        return (a & b, x + y) if a & b else (a | b, x + y + 1)
    return rec(tree)[1]


for v in (2, 3, 6, 10):
    n = 4 * v
    blocks = [((4 * i, 4 * i + 1), (4 * i + 2, 4 * i + 3)) for i in range(v)]
    tree = caterpillar(blocks)
    colour = [0, 0, 1, 1] * v
    base = one_length(tree, colour)
    after = {one_length(tree, colour[:i] + [1 - colour[i]] + colour[i + 1:]) for i in range(n)}
    k = v + 1
    print(f"   n={n} t={base} after one flip: {sorted(after)}  k={k} inside n >= 3k+3: {n >= 3 * k + 3}")
    assert base == v and max(after) <= v
print("ALL CHECKS PASSED")
