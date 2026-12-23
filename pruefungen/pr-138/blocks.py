"""Review of pull request 138: theorem 2, its lemma, truncated binomials, limit of G_K, named examples. Exact integers.

R of a pair with common blocks is computed twice: from block polynomials and the sum over decided sets K (as in the proof),
and by counting all characters of the full trees (Sankoff costs).  Block polynomials come from counting too, not from
the recursion.
"""
import random
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, factorial, sqrt

rng = random.Random(138)


def upow(e, k):
    if k == 0:
        return Fr(1)
    p = Fr(e, factorial(k))
    for i in range(1, k):
        p *= 3 * k + e - 2 * i
    return p


def wcoef(poly, e, k):
    """[w^k] poly(z) u^e, z = w u^3."""
    return sum(c * upow(3 * j + e, k - j) for j, c in enumerate(poly[:k + 1]))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def cost(t, col):
    if isinstance(t, int):
        return (0, 99) if col[t] == 0 else (99, 0)
    a, b = cost(t[0], col), cost(t[1], col)
    return tuple(min(a[s], a[1 - s] + 1) + min(b[s], b[1 - s] + 1) for s in (0, 1))


def rand_tree(items):
    items = list(items)
    while len(items) > 1:
        a = items.pop(rng.randrange(len(items)))
        b = items.pop(rng.randrange(len(items)))
        items.append((a, b))
    return items[0]


def r_poly(T, S):
    """R from Sum_x z^t (s-t) = 2z(1-z)R over all characters."""
    X = sorted(leaves(T))
    d = [0] * (len(X) + 2)
    for bits in product((0, 1), repeat=len(X) - 1):
        col = dict(zip(X, (0,) + bits))
        t = min(cost(T, col))
        d[t] += min(cost(S, col)) - t
    out, a = [], 0
    for x in d[1:]:
        a += x
        out.append(a)
    assert a == 0 and d[0] == 0
    while out and out[-1] == 0:
        out.pop()
    return out


def block_polys(t):
    """(characters sending state 1, characters undecided) of a rooted block, by number of changes."""
    X = leaves(t)
    x, y = [0] * (len(X) + 1), [0] * (len(X) + 1)
    for bits in product((0, 1), repeat=len(X)):
        a, b = cost(t, dict(zip(X, bits)))
        if a == b:
            y[a] += 1
        elif b < a:
            x[b] += 1
    return x, y


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def restrict(t, K):
    if isinstance(t, int):
        return t if t in K else None
    a, b = restrict(t[0], K), restrict(t[1], K)
    return (a, b) if a is not None and b is not None else a if b is None else b


def fill(t, blocks):
    return blocks[t] if isinstance(t, int) else (fill(t[0], blocks), fill(t[1], blocks))


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def lemma():
    xs, ys = {}, {}
    for d in range(1, 10):
        got = {tuple(map(tuple, (trim(p) for p in block_polys(rand_tree(range(d)))))) for _ in range(6)}
        assert len(got) == 1  # independent of the shape of the block
        xs[d], ys[d] = map(list, got.pop())
    N = 40
    hat = {d: [wcoef(xs[d], 2 - d, k) for k in range(N)] for d in xs}
    for d in xs:
        assert all(c > 0 for c in hat[d]) if d != 2 else hat[d] == [1] + [0] * (N - 1)
        if d >= 4:
            assert all(hat[d][k] == hat[d - 2][k] + (2 * hat[d - 3][k - 1] if k else 0) for k in range(N))
        y = [wcoef(ys[d], -d, k) for k in range(N)]
        assert y == ([0] + [2 * c for c in hat[d - 1][:-1]] if d > 1 else [0] * N)
    assert hat[1] == hat[3] == [upow(1, k) for k in range(N)]
    print("lemma: d <= 9, 40 orders in w, any shape of the block: ok")


def theorem2(count=120, most=12):
    done = kleine = zero = sharp = 0
    while done < count:
        m = rng.choice((4, 5, 6, 7, 8))
        A, B = rand_tree(range(m)), rand_tree(range(m))
        sizes = [rng.choice((1, 1, 2, 2, 2, 3, 4, 5)) for _ in range(m)]
        n = sum(sizes)
        if n > most or not any(r_poly(A, B)):
            continue
        blocks, at = {}, 0
        for i, d in enumerate(sizes):
            blocks[i] = rand_tree(range(at, at + d))
            at += d
        r = r_poly(fill(A, blocks), fill(B, blocks))
        polys = [block_polys(blocks[i]) for i in range(m)]
        total = [0] * (n + 5)
        for size in range(4, m + 1):
            for K in combinations(range(m), size):
                part = r_poly(restrict(A, K), restrict(B, K))
                assert all(c >= 0 for c in part)
                for i in range(m):
                    part = mul(part, polys[i][0 if i in K else 1]) if part else part
                for i, c in enumerate(part):
                    if c:
                        total[i] += c
        assert trim(total) == r
        low = [wcoef(r, 8 - n + 2 * m - 8, k) for k in range(40)]
        assert min(low) >= 0
        zero += 0 in low
        sharp += min(wcoef(r, 8 - n + 2 * m - 9, k) for k in range(40)) < 0
        for k in range(1, (n - 2 * m + 5) // 3 + 1):
            kleine += 1
            assert (r[k - 1] if k <= len(r) else 0) > (r[k - 2] if 2 <= k <= len(r) + 1 else 0)
        done += 1
    print(f"theorem 2: {done} pairs, decomposition over decided sets exact, F u^(2m-8) >= 0 (40 orders), {kleine} cases (n,k) positive;"
          f" zero coefficients in {zero} pairs; one exponent lower is negative for {sharp} pairs")


def binomials():
    for n in (8, 9, 12, 15, 20, 24):
        good = []
        for J in range(n // 2 - 1):
            r = [comb(n - 5, j) * 2**j for j in range(J + 1)]
            assert all((j + 1) * r[j + 1] == 2 * (n - 5 - j) * r[j] for j in range(J))
            g = [wcoef(r, 8 - n, k) / upow(n - 2, k) for k in range(80)]
            if all(a >= b for a, b in zip(g, g[1:])):
                good.append(J)
        print(f"truncated binomials n = {n}: V for J in {good}, (n-6)/3 = {(n - 6) / 3:.2f}")


def named():
    r = [1]  # (2,2,2,2)
    A, B = ((0, 1), (2, 3)), ((0, 2), (1, 3))
    pair = {i: (2 * i, 2 * i + 1) for i in range(4)}
    got = r_poly(fill(A, pair), fill(B, pair))
    print("(2,2,2,2): R =", got, " 3R'(1) - (n-8)R(1) =", sum(3 * j * c for j, c in enumerate(got)),
          " G_0.. =", [str(wcoef(got, 0, k) / upow(6, k)) for k in range(4)])
    assert got == r
    for n, r in ((9, [5, 23, 27]), (9, [1, 6, 4]), (10, [16, 90, 100]), (12, [16, 112, 317, 293, 59])):
        M = sum((3 * j + 8 - n) * c for j, c in enumerate(r))
        lim = M * 3.0 ** (5 - n) / (n - 2)
        g = [float(wcoef(r, 8 - n, k) / upow(n - 2, k)) for k in (200, 800, 3200)]
        print(f"limit n = {n}, r = {r}: G_200, G_800, G_3200 = {g}, formula {lim}")
    for e, n, r in ((1, 10, [1, 6, 4]), (4, 12, [16, 112, 317, 293, 59])):
        print(f"e = {e}, n = {n}:", [round(float(wcoef(r, 8 - n, k) / upow(e, k)), 4) for k in range(7)])
    g = [wcoef([1, 4], 1, k) / upow(5, k) for k in range(4)]
    print("n = 7, r = (1,4): G =", [str(x) for x in g], "second difference", g[0] - 2 * g[1] + g[2])


lemma()
theorem2()
binomials()
named()
