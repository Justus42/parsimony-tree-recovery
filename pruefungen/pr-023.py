"""Reviewer's check of the algebra in nachbarweg/BEWEIS.md sections 2 to 4 (pull request 23), exact integers.
Shares no code with nachbarweg/.  Run: python3 pr-023.py   (under two seconds)"""
from functools import lru_cache
from itertools import product
from math import comb


def add(p, q, c=1):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + c * (q[i] if i < len(q) else 0) for i in range(n)]


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


@lru_cache(None)
def XY(d):
    """(X_d, Y_d) by joining two subtrees at the root; asserts that every way of splitting d gives the same"""
    if d == 1:
        return (1,), (0,)
    res = set()
    for a in range(1, d // 2 + 1):                       # every split of the root must give the same answer
        (X, Y), (U, V) = XY(a), XY(d - a)
        res.add((tuple(trim(add(add(mul(X, U), mul(X, V)), mul(Y, U)))),
                 tuple(trim(add(mul(Y, V), mul([0, 2], mul(X, U))))) or (0,)))
    assert len(res) == 1
    return res.pop()


@lru_cache(None)
def I(m):
    return (1,) if m == 0 else (1, 2) if m == 1 else tuple(trim(add(I(m - 1), mul([0, 2], I(m - 2)))))


def co(p, j):
    return p[j] if 0 <= j < len(p) else 0


for d in range(1, 41):
    assert XY(d)[0] == I(max(d - 2, 0))
    assert trim(XY(d)[1]) == ([] if d == 1 else trim(mul([0, 2], XY(d - 1)[0])))
for m in range(60):
    assert all(co(I(m), j) == (2**j * comb(m + 1 - j, j) if j <= m + 1 else 0) for j in range(m + 5))
print("X_d, Y_d independent of shape for d <= 40, equal to (1) and I_max(d-2,0); coefficient formula for m < 60")

for a, b in product(range(2, 41), repeat=2):
    assert trim(mul(I(a), I(b))) == trim(add(I(a + b), mul([0, 0, 4], mul(I(a - 2), I(b - 2)))))
assert trim(mul(I(1), I(1))) == trim(add(I(2), [0, 0, 4]))
for b in range(2, 60):
    assert trim(mul(I(1), I(b))) == trim(add(I(b + 1), mul([0, 0, 4], I(b - 2))))
print("identity (2) for 2 <= a, b <= 40, the two cases with a = 1")


@lru_cache(None)
def cone(a, b):
    """I_a I_b as a list of terms (c, s, m) by the recursion of (3b)"""
    if a > b:
        return cone(b, a)
    if a == 0:
        return ((1, 0, b),)
    if a == 1:
        return ((1, 0, b + 1), (4, 2, max(b - 2, 0)))
    return ((1, 0, a + b),) + tuple((4 * c, s + 2, m) for c, s, m in cone(a - 2, b - 2))


for a, b in product(range(41), repeat=2):
    tot = []
    for c, s, m in cone(a, b):
        assert c > 0 and s >= 0 and m >= 0 and m >= a + b - 3 * s
        tot = add(tot, [0] * s + [c * v for v in I(m)])
    assert trim(tot) == trim(mul(I(a), I(b)))
print("(3b): explicit cone terms for I_a I_b, 0 <= a, b <= 40")

for j in range(1, 60):
    for s in range(j + 3):                               # a term z^s I_m with the smallest m allowed for N = 3j - 2, and larger
        for m in range(max(0, 3 * j - 2 - 3 * s), max(0, 3 * j - 2 - 3 * s) + 6):
            g = co(I(m), j - s) - co(I(m), j - s - 1)
            assert g >= 0 and (g > 0 or s > 0) and (g > 0) == (j >= s)
    assert co(I(3 * j - 3), j) < co(I(3 * j - 3), j - 1)     # one step below the bound it fails
print("(3c) for j < 60 at and just above the bound; fails one step below, so n = 3k+2 loses with sizes (2,2,2,n-6) for k = 2..60")


def parts(n, m, mx):
    if m == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(mx, n - m + 1), 0, -1):
        for r in parts(n - a, m - 1, a):
            yield (a,) + r


# the theorem from (4) and (5) at the edge n = 3k+3, all size multisets, much further than direct counting
cnt, low5 = 0, {}
for k in range(1, 13):
    n = 3 * k + 3
    K = k + 1
    cut = lambda p: p[:K]
    for sz in parts(n, 4, n):
        r = [1]
        for d in sz:
            r = cut(mul(r, XY(d)[0]))
        assert co(r, k - 1) > co(r, k - 2)
        cnt += 1
    for sz in parts(n, 5, n):
        xs, ys = [XY(d)[0] for d in sz], [XY(d)[1] for d in sz]
        y_terms = []
        full = [2]
        for i in range(5):
            full = cut(mul(full, xs[i]))
            t = ys[i]
            for j in range(5):
                if j != i:
                    t = cut(mul(t, xs[j]))
            y_terms.append(t)
        allr = full
        for t in y_terms:
            allr = add(allr, t)
        for miss in [None] + list(range(5)):
            r = allr if miss is None else add(allr, y_terms[miss], -1)
            g = co(r, k - 1) - co(r, k - 2)
            assert g > 0
            low5[k] = min(low5.get(k, g), g)
            cnt += 1
print("theorem at n = 3k+3 from (4), (5), k <= 12, all size multisets and all choices of the missing term:", cnt, "cases positive")
print("smallest 2*(difference) for five blocks without common split:", {k: 2 * v for k, v in low5.items()})
