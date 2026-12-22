"""Checks for BEWEIS.md sections 2 to 5: block formula against direct counting on real trees,
the three formulas for R, the positive cone, and the range of the theorem."""
import random
from itertools import product
from blocklib import all_trees, leaves, splits
from polys import X, Y, add, mul, coef, growth, compositions, regraft, regraft_closed


def fitch(t, x):
    if isinstance(t, int):
        return x[t], 0
    (a, ca), (b, cb) = fitch(t[0], x), fitch(t[1], x)
    return (a & b, ca + cb) if a & b else (a | b, ca + cb + 1)


def expand(t, sub):
    return sub[t] if isinstance(t, int) else (expand(t[0], sub), expand(t[1], sub))


def random_rooted(ls):
    ls = list(ls)
    while len(ls) > 1:
        a = ls.pop(random.randrange(len(ls)))
        b = ls.pop(random.randrange(len(ls)))
        ls.append((a, b))
    return ls[0]


def direct(T, S, n):
    """Delta_k for all k, by listing all characters"""
    out = [0] * (n // 2 + 2)
    for bits in product((1, 2), repeat=n - 1):
        x = (1,) + bits
        t = fitch(T, x)[1]
        out[t] += 2 * (fitch(S, x)[1] - t)
    return out


def R_blocks(T, S, sz):
    """R from the case distinction in section 4"""
    m = len(sz)
    full = (1 << m) - 1
    sT, sS = splits(T, m), splits(S, m)
    if m == 4:
        return mul(*[X(p) for p in sz])
    common = sT & sS
    if common:
        c = next(iter(common))
        c = c if bin(c).count("1") == 2 else full & ~c
        return mul(X(sum(sz[i] for i in range(m) if c >> i & 1)), *[X(sz[i]) for i in range(m) if not c >> i & 1])
    # no common split: block i contributes a Y term unless removing it makes T and S equal
    terms = mul([2], *[X(p) for p in sz])
    for i in range(5):
        if same_without(T, S, i):
            continue
        terms = add(terms, mul(Y(sz[i]), *[X(sz[j]) for j in range(5) if j != i]))
    return terms


def same_without(T, S, i):
    def rem(t):
        if isinstance(t, int):
            return None if t == i else t
        a, b = rem(t[0]), rem(t[1])
        return b if a is None else a if b is None else (a, b)

    def quartet(t):
        a, b = t
        while True:
            A, B = leaves(a), leaves(b)
            if len(A) == 2:
                return frozenset((frozenset(A), frozenset(B)))
            if len(A) < 2:
                a, b = b, a
                A, B = B, A
            u, v = a
            a, b = (u, (v, b)) if len(leaves(u)) == 2 else (v, (u, b)) if len(leaves(v)) == 2 else ((u, b), v) \
                if len(leaves(u)) + len(B) == 2 else ((v, b), u)
    return quartet(rem(T)) == quartet(rem(S))


def main():
    random.seed(1)
    cases = 0
    for m in (4, 5):
        trees = all_trees(m)
        for _ in range(260):
            n = random.randint(m, 11)
            cuts = sorted(random.sample(range(1, n), m - 1))
            sz = [b - a for a, b in zip([0] + cuts, cuts + [n])]
            T, S = random.sample(trees, 2)
            lab = list(range(n))
            random.shuffle(lab)
            sub = []
            for p in sz:
                sub.append(random_rooted(lab[:p]))
                lab = lab[p:]
            d = direct(expand(T, sub), expand(S, sub), n)
            f = mul([0, 2, -2], R_blocks(T, S, sz))
            assert all(d[k] == coef(f, k) for k in range(len(d))) and sum(map(abs, f[len(d):])) == 0, (T, S, sz)
            cases += 1
    print("R against direct counting of all characters, n <= 11:", cases, "pairs, no deviation")

    cnt = 0
    for _ in range(150):
        l = random.randint(3, 6)
        d = [random.choice((1, 1, 2, 2, 3)) for _ in range(l)]
        B = random.choice((1, 2, 3))
        n = B + sum(d)
        if n > 12:
            continue
        lab = list(range(n))
        random.shuffle(lab)
        sub = []
        for p in [B] + d:
            sub.append(random_rooted(lab[:p]))
            lab = lab[p:]
        near = sub[-1]
        for u in reversed(sub[2:-1]):
            near = (u, near)
        far = sub[1]
        for u in sub[2:-1]:
            far = (far, u)
        T, S = ((sub[0], sub[1]), near), ((sub[0], sub[-1]), far)
        e = direct(T, S, n)
        for f in (mul([0, 2, -2], regraft(B, d)), regraft_closed(B, d)):
            assert all(e[k] == coef(f, k) for k in range(len(e)))
        cnt += 1
    print("regraft formulas (section 6) against direct counting, 3 to 6 parts, n <= 12:", cnt, "pairs, no deviation")

    pairs = 0
    equal = 0
    for m in (4, 5):
        trees = all_trees(m)
        T = (((0, 1), 2), 3) if m == 4 else (((0, 1), 2), (3, 4))
        ST = [S for S in trees if splits(S, m) != splits(T, m)]
        for n in range(m, 25 if m == 5 else 41):
            for sz in compositions(n, m):
                for S in ST:
                    R = R_blocks(T, S, sz)
                    pairs += 1
                    for k in range(1, (n - 3) // 3 + 1):
                        assert growth(R, k - 1) > 0
                    if n % 3 == 2 and n >= 8 and growth(R, (n - 2) // 3 - 1) <= 0:
                        equal += 1
    print("theorem, all sizes: 4 blocks n <= 40, 5 blocks n <= 24:", pairs, "size patterns, always positive for n >= 3k+3;",
          equal, "patterns are not positive at n = 3k+2")


main()
