"""Checks from the definitions.  usage: check.py brute|control|mean|exception|list ...

brute   PLANS DUMP COUNT NMAX  Delta of the C++ program against counting ALL characters on whole trees
                               (random block shapes, Fitch), and P* by plain expansion for a <= 40
control PLANS DUMP R [A]        verdict of the C++ program for the range n + 2a >= 3k + R against plain expansion
                               (a <= 150, rejected cases without a violation there: further along the edge of the range)
mean    FOLDER                 Delta(d) = (1+2z)Delta(d-2) + 2z Delta(d-3) and the weighted mean of the excess, counted
exception                      the pair (2,2,2,2) and the pairs (2,2,2,4), (2,2,2,5)
list    PLANS THEIRS           their list of pairs (postfix) against mine
"""
import itertools
import random
import sys
from fractions import Fraction

import numpy as np


def read_plans(name):
    out = []
    for line in open(name):
        a, b = line.split(";")
        out.append((tuple(map(int, a.split())), tuple(map(int, b.split()))))
    return out


def read_dump(name):
    out = []
    for line in open(name):
        if line.startswith("D "):
            a, b = line[2:].split(":")
            a = list(map(int, a.split()))
            out.append((a[0], a[1], a[2:], list(map(int, b.split()))))
        elif line.startswith("NOT PROVED"):          # output of pstar with option v
            w = line.split()
            i, j = w.index("sizes"), w.index("Delta")
            out.append((int(w[3]), 0, list(map(int, w[i + 1:j])), list(map(int, w[j + 1:]))))
    return out


def nest(splits, m):
    """rooted at leaf 0: nested tuples of block numbers"""
    nodes = {1 << i: i for i in range(1, m)}
    top = {1 << i for i in range(1, m)}
    for f in sorted(list(splits) + [(1 << m) - 2], key=lambda x: bin(x).count("1")):
        kids = [g for g in top if g & ~f == 0]
        assert len(kids) == 2 and kids[0] | kids[1] == f
        top -= set(kids)
        top.add(f)
        nodes[f] = (nodes[kids[0]], nodes[kids[1]])
    return 0, nodes[(1 << m) - 2]


def random_block(rng, leaves):
    pool = list(leaves)
    while len(pool) > 1:
        rng.shuffle(pool)
        pool.append((pool.pop(), pool.pop()))
    return pool[0]


def put(t, blocks):
    return blocks[t] if isinstance(t, int) else (put(t[0], blocks), put(t[1], blocks))


def fitch(t, chars):
    """root sets as two boolean arrays, and the number of unions, for all characters at once"""
    if isinstance(t, int):
        one = (chars >> t & 1).astype(bool)
        return ~one, one, 0
    p0, p1, c = fitch(t[0], chars)
    q0, q1, d = fitch(t[1], chars)
    i0, i1 = p0 & q0, p1 & q1
    empty = ~(i0 | i1)
    return i0 | empty, i1 | empty, c + d + empty.astype(np.int8)


def count(T, S, n):
    chars = np.arange(1 << n, dtype=np.int32)
    t, s = fitch(T, chars)[2], fitch(S, chars)[2]
    return [int((s[t == k].astype(np.int64) - k).sum()) for k in range(n // 2 + 1)]


def build(rng, plan, sizes):
    m = len(sizes)
    off, blocks = 0, []
    for d in sizes:
        blocks.append(random_block(rng, range(off, off + d)))
        off += d
    return put(nest(plan[0], m), blocks), put(nest(plan[1], m), blocks), off


def violation(delta, n, r, amax):
    """first (a, k) with n + 2a >= 3k + r and [z^k](1+2z)^a Delta <= 0"""
    q = list(delta)
    for a in range(amax + 1):
        for k in range(1, (n + 2 * a - r) // 3 + 1):
            if k >= len(q) or q[k] <= 0:
                return a, k, q[k] if k < len(q) else 0
        q = [x + 2 * y for x, y in zip(q + [0], [0] + q)]
    return None


def far_violation(delta, n, r, kmax=2000):
    """the same on the two lines n + 2a = 3k + r + (0 or 1) only, each coefficient times k! (a-k+L)! 2^(L-k) / a!"""
    L = len(delta) - 1
    for k in range(1, kmax):
        for s in (0, 1):
            a, odd = divmod(3 * k + r + s - n, 2)
            if odd or a < k:
                continue
            v = 0
            for i, x in enumerate(delta):
                x *= 2 ** (L - i)
                for q in range(i):
                    x *= k - q
                for q in range(i + 1, L + 1):
                    x *= a - k + q
                v += x
            if v <= 0:
                return a, k, v
    return None


def excess(delta, n):
    d1 = sum(i * x for i, x in enumerate(delta))
    d2 = sum(i * (i - 1) * x for i, x in enumerate(delta))
    return Fraction(d2, 2 * d1) - Fraction(n - 5, 3), -d1


def brute(plans, dump, want, nmax):
    rng = random.Random(78)
    plans, dump = read_plans(plans), read_dump(dump)
    rng.shuffle(dump)
    done, seen = 0, set()
    for p, ok, sizes, delta in dump:
        if sum(sizes) > nmax or done == want:
            continue
        T, S, n = build(rng, plans[p], sizes)
        assert count(T, S, n) == delta, (p, sizes)
        assert (violation(delta, n, 3, 40) is None) == bool(ok)
        done += 1
        seen.add(n)
    print(f"m={len(sizes)}: {done} cases, n in {sorted(seen)}: Delta equals the count over all 2^n characters; P* expanded for a <= 40")


def control(plans, dump, r, deep=30):
    good = bad = 0
    zero = late = 0
    for p, ok, sizes, delta in read_dump(dump):
        v = violation(delta, sum(sizes), r, 150 if not ok else deep)
        if v is None and not ok:
            v = far_violation(delta, sum(sizes), r)
            late = max(late, v[0])
        assert (v is None) == bool(ok), (p, sizes, v)
        good += ok
        bad += 1 - ok
        zero += (not ok) and v[2] == 0
    print(f"r={r}: {good} proved (no violation for a <= {deep}), {bad} rejected, each with a real violation (first one is equality in {zero})" + (f", latest first violation at a = {late}" if late else ""))


def mean(folder):
    rng = random.Random(5)
    done = 0
    for m in (4, 5, 6):
        plans = read_plans(f"{folder}/plans{m}.txt")
        for _ in range(12):
            plan = rng.choice(plans)
            sizes = [rng.choice((1, 2, 3)) if m < 6 else rng.choice((1, 2)) for _ in range(m)]
            i, d = rng.randrange(m), rng.choice((4, 5, 6))
            D = {}
            for e in (d, d - 2, d - 3):
                sizes[i] = e
                T, S, n = build(rng, plan, sizes)
                D[e] = (count(T, S, n), n)
            A, B, C = (D[e][0] + [0] * 20 for e in (d, d - 2, d - 3))
            for j in range(20):
                assert A[j] == B[j] + (2 * B[j - 1] + 2 * C[j - 1] if j else 0)
            (ea, ha), (eb, hb), (ec, hc) = (excess(*D[e]) for e in (d, d - 2, d - 3))
            assert min(ha, hb, hc) > 0 and ha == 3 * hb + 2 * hc and ea * ha == 3 * hb * eb + 2 * hc * ec
            done += 1
    print(f"{done} random cases: identity (1), H(1) > 0 and the weighted mean of the excess, all Delta counted")


def exception():
    base = [0, 2, -2]
    fails = []
    q = base
    for a in range(200):
        for k in range(1, (8 + 2 * a - 3) // 3 + 1):
            v = q[k] if k < len(q) else 0
            assert v >= 0
            if v == 0:
                fails.append((a, k))
        q = [x + 2 * y for x, y in zip(q + [0], [0] + q)]
    assert fails == [(a, (2 * a + 5) // 3) for a in range(2, 200, 3)]
    print("(2,2,2,2): never negative in the range, zero exactly for 3k = 2a + 5, a = 2, 5, 8, ... (a < 200)")
    for name, d, n in (("(2,2,2,4)", [0, 2, 6, -8], 10), ("(2,2,2,5)", [0, 2, 10, -4, -8], 11)):
        assert violation(d, n, 3, 200) is None
        print(name, "Delta", d, "no violation for a <= 200")


def theirs_to_splits(tokens, m):
    st, out = [], []
    for x in tokens:
        if x >= 0:
            st.append(1 << x)
        else:
            b, a = st.pop(), st.pop()
            st.append(a | b)
            out.append(a | b)
    full = (1 << m) - 1
    s = {full ^ f if f & 1 else f for f in out if f != full}
    return tuple(sorted(f for f in s if 2 <= bin(f).count("1") <= m - 2))


def listing(plans, theirs):
    mine = read_plans(plans)
    m = len(mine[0][0]) + 3
    full = (1 << m) - 1
    perms = np.array(list(itertools.permutations(range(m))), dtype=np.int64)

    def image(f, ps):
        g = np.zeros(len(ps), dtype=np.int64)
        for i in range(m):
            if f >> i & 1:
                g |= 1 << ps[:, i]
        return np.where(g & 1, full ^ g, g)

    def isos(A, B):
        im = np.sort(np.stack([image(f, perms) for f in A], 1), 1)
        return perms[(im == np.array(sorted(B))).all(1)]
    reps = sorted({T for T, _ in mine})
    auts = {T: isos(T, T) for T in reps}
    cache = {}

    def canon(S, ps):
        im = np.sort(np.stack([image(f, ps) for f in S], 1), 1)
        return min(map(tuple, im.tolist()))
    have = {(T, canon(S, auts[T])) for T, S in mine}
    assert len(have) == len(mine)
    got = set()
    lines = 0
    for line in open(theirs):
        a, b = line.split("|")
        A, B = (theirs_to_splits(list(map(int, x.split())), m) for x in (a, b))
        if A not in cache:
            for T in reps:
                ps = isos(A, T)
                if len(ps):
                    cache[A] = (T, ps)
                    break
        T, ps = cache[A]
        got.add((T, canon(B, ps)))
        lines += 1
    assert got == have and lines == len(have)
    print(f"m={m}: their {lines} pairs are exactly my {len(have)} classes, each once")


if __name__ == "__main__":
    c, a = sys.argv[1], sys.argv[2:]
    if c == "brute":
        brute(a[0], a[1], int(a[2]), int(a[3]))
    elif c == "control":
        control(a[0], a[1], *map(int, a[2:]))
    elif c == "list":
        listing(*a)
    else:
        {"mean": mean, "exception": exception}[c](*a)
