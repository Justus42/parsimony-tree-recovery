"""Review of pull request 140: lemma 1, its remark, block reduction, smallest a, lemma 2. Exact except lemma 2 (floating point)."""
import cmath
import math
import random
from fractions import Fraction as Fr
from itertools import product

rng = random.Random(140)


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def fitch(t, col):
    if isinstance(t, int):
        return {col[t]}, 0
    (a, x), (b, y) = fitch(t[0], col), fitch(t[1], col)
    return (a & b, x + y) if a & b else (a | b, x + y + 1)


def drop(t, out):
    if isinstance(t, int):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def rand_tree(items):
    items = list(items)
    while len(items) > 1:
        a = items.pop(rng.randrange(len(items)))
        b = items.pop(rng.randrange(len(items)))
        items.append((a, b))
    return items[0]


def table(t, order):
    return {x: fitch(t, dict(zip(order, x)))[1] for x in product((0, 1), repeat=len(order))}


def delta(T, S, size=16):
    d = [0] * size
    if T is None or isinstance(T, int):
        return d
    order = sorted(leaves(T))
    t, s = table(T, order), table(S, order)
    for x in t:
        d[t[x]] += s[x] - t[x]
    return d


def shift(p, c, m=1):
    return [0] * m + [c * x for x in p[:-m]]


def add(*ps):
    return [sum(x) for x in zip(*ps)]


def neg(p):
    return [-x for x in p]


def V(P, k, a):
    return sum(math.comb(a, i) * 2**i * P[k - i] for i in range(min(a, k) + 1) if k - i < len(P))


def lemma1(count=80):
    seen_o = 0
    for _ in range(count):
        n = rng.randrange(5, 10)
        T, S = rand_tree(range(n)), rand_tree(range(n))
        i, order = rng.randrange(n), list(range(n))
        t, s = table(T, order), table(S, order)
        total, D1 = [0] * 16, delta(drop(T, {i}), drop(S, {i}))
        for x in t:
            if x[i]:
                continue
            y = x[:i] + (1,) + x[i + 1:]
            tp, tm, sp = max(t[x], t[y]), min(t[x], t[y]), max(s[x], s[y])
            assert tp - tm <= 1 and sp - min(s[x], s[y]) <= 1
            total[tp] += sp - tp
            if (t[x] - t[y]) * (s[x] - s[y]) < 0:
                total[tm] += 1
                total[tm + 1] -= 1
                seen_o += 1
        assert delta(T, S) == add(D1, total)
    print(f"lemma 1: {count} pairs exact, {seen_o} colourings in case O")


def graft(t, at, new):
    return new if t == at else t if isinstance(t, int) else (graft(t[0], at, new), graft(t[1], at, new))


def remark(count=40):
    """Common cherry {i,j}: the difference in J* equals the difference in M* for leaf i without j."""
    for _ in range(count):
        n = rng.randrange(4, 9)
        T1, S1 = rand_tree(range(n)), rand_tree(range(n))
        T, S = graft(T1, 0, (0, 99)), graft(S1, 0, (0, 99))
        D2 = delta(drop(T1, {0}), drop(S1, {0}))
        assert add(delta(T, S), neg(D2), shift(neg(D2), 2)) == add(delta(T1, S1), neg(D2))
    print(f"common cherry, J* = M* one leaf down: {count} pairs exact")


def blocks(count=30):
    """G(d) = (1+2z) G(d-2) + 2z G(d-3) for the difference G in J*; cherry inside the block: G = 2z Delta(d-3)."""
    inside = 0
    for _ in range(count):
        m = rng.randrange(5, 7)
        rest = rand_tree(range(1, m))
        T0, S0 = (0, rest), rand_tree(range(m))
        ch = next((u for u in subtrees(T0) if u != T0 and not isinstance(u, int) and all(isinstance(c, int) for c in u) and 0 not in u), None)
        if ch is None:
            continue

        def G(d, cut):
            b = None if d == 0 else 0
            for q in range(1, d):
                b = (b, 50 + q) if q > 1 else (0, 51)
            T = drop(T0, {0}) if d == 0 else graft(T0, 0, b)
            S = drop(S0, {0}) if d == 0 else graft(S0, 0, b)
            D, E = delta(T, S), delta(drop(T, set(cut)), drop(S, set(cut)))
            return add(D, neg(E), shift(neg(E), 2)), D
        d = rng.randrange(3, 5)
        a, b, c = (G(e, ch)[0] for e in (d, d - 2, d - 3))
        assert a == add(b, shift(b, 2), shift(c, 2))
        assert G(d, (0, 51))[0] == shift(G(d - 3, ch)[1], 2)
        inside += 1
    print(f"block reduction and cherry inside a block, d = 3, 4: {inside} pairs exact")


def subtrees(t):
    yield t
    if not isinstance(t, int):
        yield from subtrees(t[0])
        yield from subtrees(t[1])


def smallest_a():
    for _ in range(200):
        P = [0] + [rng.randrange(-9, 10) for _ in range(6)]
        for k in range(1, 9):
            for a in range(9):
                assert V(P, k, a + 1) == V(P, k, a) + 2 * V(P, k - 1, a)
    for n in range(4, 40):
        for k in range(1, 40):
            for a in range(40):
                if n + 2 * a >= 3 * k + 3:
                    assert n + 2 * a >= 3 * (k - 1) + 3 and (n - 2) + 2 * (a + 1) >= 3 * k + 3 and (n - 3) + 2 * a >= 3 * (k - 1) + 3
    print("smallest a: recursion exact, ranges ok")


def lemma2():
    worst = 0
    for n in (6, 7, 8, 9, 10, 11):
        T, S = rand_tree(range(n)), rand_tree(range(n))
        D = delta(T, S)
        R, acc = [], 0
        for x in D[1:]:
            acc += x
            R.append(acc / 2)
        for k in range(1, 7):
            N, tot = 20000, 0.0
            for m in range(N):  # tanh-sinh free: phi = pi/3 (1 - v^2) removes the end singularity
                v = (m + 0.5) / N
                f = math.pi / 3 * (1 - v * v)
                g = 1 + 2 * math.cos(2 * f)
                u = math.sqrt(g) * cmath.exp(1j * f)
                z = (u * u - 1) / 2
                w = z / u**3
                assert abs(w.imag) < 1e-9 * abs(w) and w.real > 0
                dw = w.real * (6 * math.sin(2 * f) / g - math.tan(f))
                assert dw > 0
                val = sum(c * z**i for i, c in enumerate(R)) * u ** (5 - 3 * k)
                tot += val.imag * w.real**-k * dw * math.pi / 3 * 2 * v / N
            worst = max(worst, abs(2 / math.pi * tot - D[k]) / (1 + abs(D[k])))
    print(f"lemma 2: 6 pairs, k = 1..6 (also outside the range), largest relative error {worst:.1e}")


lemma1()
remark()
blocks()
smallest_a()
lemma2()
