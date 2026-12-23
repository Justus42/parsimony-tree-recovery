"""Independent checks for BEWEIS.md, integers only.  usage: check.py [quick | exact m [first step] | excess m [first step] | three m]

quick: (1) for random pairs with one block of 4 to 6 leaves, Delta from counting all characters;  (2) rows.py against direct expansion;
       (3) controls: P* fails for the pair (2,2,2,2) and, one step outside the range, for known pairs, and is then not proved
exact: P* for all pairs on m blocks with sizes 1, 2, 3 with integers only (m <= 8)
excess: H'(1)/H(1) - (n-5)/3 >= 2/15 for all pairs on m blocks with 9 <= n <= 11 and some block of 4 or more leaves
"""
import functools
import itertools
import os
import random
import subprocess
import sys
from fractions import Fraction
from math import factorial

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "verschmelzen")]
import merge_check as mc  # noqa: E402
import rows as rw  # noqa: E402
from merge_check import add  # noqa: E402

rows = functools.lru_cache(None)(rw.rows)


def cost(t, x):
    """Sankoff: (cheapest cost with root colour 0, with root colour 1)"""
    if isinstance(t, int):
        return (0, 99) if x >> t & 1 == 0 else (99, 0)
    a, b = cost(t[0], x), cost(t[1], x)
    return tuple(min(a[c], a[1 - c] + 1) + min(b[c], b[1 - c] + 1) for c in (0, 1))


def count(T, S, n):
    p = [0] * (n + 1)
    for x in range(1 << n):
        a = min(cost(T, x))
        p[a] += min(cost(S, x)) - a
    return add((), p)


def inflate(t, sub):
    return sub[t] if isinstance(t, int) else (inflate(t[0], sub), inflate(t[1], sub))


def rooted(rng, leaves):
    """random rooted tree"""
    pool = list(leaves)
    while len(pool) > 1:
        a = pool.pop(rng.randrange(len(pool)))
        b = pool.pop(rng.randrange(len(pool)))
        pool.append((a, b))
    return pool[0]


def pair_with_sizes(rng, T, S, sizes):
    off, sub = 0, []
    for d in sizes:
        sub.append(rooted(rng, range(off, off + d)))
        off += d
    return inflate(T, sub), inflate(S, sub), off


def h_of(p):
    h, s = [], 0
    for x in p:
        s += x
        h.append(s)
    assert s == 0
    while h and h[-1] == 0:
        h.pop()
    return tuple(h)


def prove(p, n):
    h = h_of(p)
    return any(all(sum(x * y for x, y in zip(r, h)) > 0 for r in rows(n, len(h), len(h) * f)) for f in (1, 3, 8))


def violated(p, n, amax=60):
    """first (a, k) with n + 2a >= 3k + 3 and [z^k](1+2z)^a p <= 0"""
    q = p
    for a in range(amax):
        for k in range(1, (n + 2 * a) // 3):
            if k >= len(q) or q[k] <= 0:
                return a, k
        q = add(q, q, 2, 1)
    return None


def lines(m):
    name = os.path.join(HERE, "..", *(("verschmelzen", "pairs_4.txt") if m == 4 else ("sieben-bloecke", f"pairs_{m}.txt")))
    if m == 8:
        return subprocess.run([sys.executable, os.path.join(HERE, "..", "sieben-bloecke", "pairs.py"), "8"], capture_output=True, text=True, check=True).stdout.splitlines()
    return open(name).read().splitlines()


def values(F, m, sizes):
    for i in reversed(range(m)):
        F = mc.fix(mc.shifted(F, i + 1, i, sizes[i] - 1), i + 1, i)
    return F[0]


def quick():
    rng = random.Random(3)
    for _ in range(12):                                                  # reduction step and start values against counting
        m = rng.choice((4, 5, 6))
        T, S = mc.parse(rng.choice(lines(m)))
        d = rng.choice((4, 5, 6)) if m < 6 else 4
        rest = [rng.choice((1, 2)) for _ in range(m - 1)]
        i = rng.randrange(m)
        p = {}
        for e in (d, d - 2, d - 3):
            sizes = rest[:i] + [e] + rest[i:]
            p[e] = count(*pair_with_sizes(rng, T, S, sizes))
            assert p[e] == values(mc.start(T, S, m), m, sizes)
        assert p[d] == add(add(p[d - 2], p[d - 2], 2, 1), p[d - 3], 2, 1)
    print("12 random pairs: Delta(d) = (1+2z) Delta(d-2) + 2z Delta(d-3), all three by counting characters")
    for _ in range(200):                                                 # rows.normal is a positive multiple of rows.direct
        length = rng.randrange(1, 9)
        k = rng.randrange(length, 30)
        a = rng.randrange(k, 60)
        u, v = rw.direct(9, length, a, k), rw.normal(length, a, k)
        c = Fraction(factorial(k) * factorial(a - k + length) * 2 ** length, factorial(a) * 2 ** k)
        assert v == [c * x for x in u]
    print("200 random (a, k): the normalised linear forms are positive multiples of the coefficients")
    T, S = mc.parse(lines(4)[0])
    F = mc.start(T, S, 4)
    p = values(F, 4, (2, 2, 2, 2))
    print("control: sizes (2,2,2,2):", "P* violated at (a, k) =", violated(p, 8), "| proved:", prove(p, 8))
    assert violated(p, 8) and not prove(p, 8)
    for d in (4, 5):
        for i in range(4):
            sizes = tuple(d if j == i else 2 for j in range(4))
            assert prove(values(F, 4, sizes), 6 + d)
    print("sizes (2,2,2,4) and (2,2,2,5), all positions: P* proved")
    seen = 0
    for m in (5, 6):
        for line in lines(m)[:6]:
            T, S = mc.parse(line)
            F = mc.start(T, S, m)
            for sizes in itertools.product((1, 2, 3), repeat=m):
                p, n = values(F, m, sizes), sum(sizes)
                bad = violated(p, n + 1)                                  # the range n + 2a >= 3k + 2 is too large
                assert violated(p, n) is None and prove(p, n)
                if bad:
                    seen += 1
                    assert not prove(p, n + 1)
    print(f"control: {seen} pairs violate the statement for n + 2a >= 3k + 2; none of them is 'proved'")


def exact(m, first=0, step=1):
    total = bad = 0
    todo = lines(m)[first::step]
    for line in todo:
        T, S = mc.parse(line)
        level = {(): mc.start(T, S, m)}
        for i in range(m):                                               # fix the first variable at t = 0, 1, 2
            new = {}
            for sizes, F in level.items():
                for t in (0, 1, 2):
                    new[sizes + (t + 1,)] = mc.fix(mc.shifted(F, m - i, 0, t), m - i, 0)
            level = new
        for sizes, F in level.items():
            total += 1
            if not prove(F[0], sum(sizes)):
                bad += 1
                print("not proved:", line, sizes)
    print(f"m = {m} [{first}::{step}]: {len(todo)} pairs of trees, {total} choices of sizes, {bad} not proved (exact integers)")


def compositions(m, n):
    if m == 1:
        yield (n,)
        return
    for d in range(1, n - m + 2):
        for rest in compositions(m - 1, n - d):
            yield (d,) + rest


def excess(m, first=0, step=1):
    low = None
    total = 0
    todo = lines(m)[first::step]
    for line in todo:
        T, S = mc.parse(line)
        F = mc.start(T, S, m)
        for n in range(max(9, m + 3), 12):
            for sizes in compositions(m, n):
                if max(sizes) >= 4:
                    h = h_of(values(F, m, sizes))
                    e = Fraction(sum(i * x for i, x in enumerate(h)), sum(h)) - Fraction(n - 5, 3)
                    low = e if low is None else min(e, low)
                    total += 1
    assert low is None or low >= Fraction(2, 15)
    print(f"m = {m} [{first}::{step}]: {total} choices of sizes with 9 <= n <= 11 and a block of at least 4 leaves, smallest excess {low}")


def three(m):
    """is the excess at block size 3 ever below both values at sizes 1 and 2?"""
    gap = None
    for line in lines(m):
        T, S = mc.parse(line)
        F = mc.start(T, S, m)
        e = {}
        for sizes in itertools.product((1, 2, 3), repeat=m):
            h = h_of(values(F, m, sizes))
            e[sizes] = Fraction(sum(i * x for i, x in enumerate(h)), sum(h)) - Fraction(sum(sizes) - 5, 3)
        for sizes in e:
            for i in range(m):
                if sizes[i] == 3:
                    g = e[sizes] - min(e[sizes[:i] + (d,) + sizes[i + 1:]] for d in (1, 2))
                    gap = g if gap is None else min(g, gap)
    print(f"m = {m}: smallest value of e(3) - min(e(1), e(2)) over all pairs: {gap}")


if __name__ == "__main__":
    if sys.argv[1] == "quick":
        quick()
    else:
        {"exact": exact, "excess": excess, "three": three}[sys.argv[1]](*map(int, sys.argv[2:]))
