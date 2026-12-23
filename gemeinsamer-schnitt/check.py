"""Exact checks for BEWEIS.md (integers only).  usage: check.py [formula | prove m first step]

formula: decomposition at a common split and start values, compared with counting all 2^n characters; negative control
prove:   the merging induction with the exact program ../verschmelzen/merge_check.py on instances_m (made by instances.py)
"""
import itertools
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "verschmelzen"))
import merge_check as mc  # noqa: E402
from merge_check import add  # noqa: E402


def message(t, msg):
    if isinstance(t, int):
        return msg[t], 0
    (a, x), (b, y) = message(t[0], msg), message(t[1], msg)
    return (0, x + y + 1) if a and b and a != b else (a or b, x + y)


def mul(p, q):
    r = [0] * (len(p) + len(q))
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return add((), r)


def parse(line):
    out = []
    for part in line.split("|"):
        st = []
        for x in map(int, part.split()):
            if x == -1:
                b = st.pop()
                st.append((st.pop(), b))
            else:
                st.append(x)
        out.append(st[0])
    return out


def instances(m):
    text = subprocess.run([sys.executable, os.path.join(HERE, "instances.py"), str(m)], capture_output=True, text=True, check=True).stdout
    return [parse(line) for line in text.splitlines()]


def start(sides, m):
    """2 Delta(S1 S2) - Delta(T1 S2) - Delta(S1 T2) at block sizes 1 (index bit 0) and 2 (bit 1)"""
    colour = {}
    for msg in itertools.product((0, 1, 2), repeat=m):
        t1, s1, t2, s2 = (message(t, msg) for t in sides)

        def glue(a, b):
            return a[1] + b[1] + (a[0] and b[0] and a[0] != b[0])
        w = 2 * glue(s1, s2) - glue(t1, s2) - glue(s1, t2)
        if w:
            M = sum(1 << i for i in range(m) if msg[i])
            colour[M] = add(colour.get(M, ()), (int(w),), 1, int(glue(t1, t2)))
    F = []
    for eps in range(1 << m):
        p = ()
        for M, q in colour.items():
            rest = ((1 << m) - 1) & ~M
            if rest & ~eps == 0:
                c = bin(rest).count("1")
                p = add(p, q, 2 ** c, c)
        F.append(p)
    return tuple(F)


def evaluate(F, m, sizes):
    for i in reversed(range(m)):
        F = mc.fix(mc.shifted(F, i + 1, i, sizes[i] - 1), i + 1, i)
    return F[0]


def inflate(t, sizes, off):
    """replace block i by a caterpillar with sizes[i] leaves"""
    if isinstance(t, int):
        u = off[t]
        for j in range(1, sizes[t]):
            u = (u, off[t] + j)
        return u
    return inflate(t[0], sizes, off), inflate(t[1], sizes, off)


def count(T, S, n):
    """sum over all 2^n characters of z^l(x,T) (l(x,S) - l(x,T))"""
    p = [0] * (n + 1)
    for x in range(1 << n):
        msg = [1 + (x >> i & 1) for i in range(n)]
        a = message(T, msg)[1]
        p[a] += message(S, msg)[1] - a
    return add((), p)


def side(T, S, leaves):
    """Q, N, C of section 2 for one side, by counting; also P + Q"""
    P, A, N, B = [0] * 40, [0] * 40, [0] * 40, [0] * 40
    for x in itertools.product((1, 2), repeat=len(leaves)):
        msg = dict(zip(leaves, x))
        (u, c), (v, _) = message(T, msg), message(S, msg)
        if u == 1:
            (P if v == 1 else A if v == 0 else N)[c] += 1
        elif u == 0 and v:
            B[c] += 1
    D, C, s = [b - 2 * a for a, b in zip(A, B)], [], 0
    for d in D:
        s += d
        C.append(s)
    assert s == 0
    return [add((), x) for x in (add(A, N), N, C, add(P, add(A, N)))]


def leafset(t):
    return [t] if isinstance(t, int) else leafset(t[0]) + leafset(t[1])


def formula():
    rng = random.Random(6)
    pool = instances(6) + instances(7) + rng.sample(instances(8), 20)
    for no in range(40):
        sides = rng.choice(pool)
        m = 1 + max(max(leafset(t)) for t in sides)
        sizes = [1] * m
        for _ in range(rng.randrange(0, 12 - m)):
            sizes[rng.randrange(m)] += 1
        off = [sum(sizes[:i]) for i in range(m)]
        n = sum(sizes)
        T1, S1, T2, S2 = (inflate(t, sizes, off) for t in sides)
        d, d1, d2 = count((T1, T2), (S1, S2), n), count((T1, T2), (S1, T2), n), count((T1, T2), (T1, S2), n)
        q1, n1, c1, x1 = side(T1, S1, leafset(T1))
        q2, n2, c2, x2 = side(T2, S2, leafset(T2))
        assert x1 == add((), [mc.X(len(leafset(T1)), j) for j in range(n)]) and x2 == add((), [mc.X(len(leafset(T2)), j) for j in range(n)])
        R = add(add((), mul(q1, q2), -2), mul(n1, n2), -2)              # -2 Q1 Q2 - 2 N1 N2 + (1-z) C1 C2 / 2, times (1-z)
        cc = mul(c1, c2)
        twice = add(add((), R, 2), add(cc, cc, -1, 1))
        Z2 = add(twice, twice, -1, 1)                                   # 2 Z
        assert add((), add(add(d, d1, -1), d2, -1), 2) == Z2, (sides, sizes)
        W = add(add(add((), d, 2), d1, -1), d2, -1)
        assert W == evaluate(start(sides, m), m, sizes), (sides, sizes)
    print("40 random instances: decomposition and start values agree with counting all characters")
    # negative control: seven cherries, n = 14 = 3k + 2, k = 4; the statement for n >= 3k + 2 is false and is not proved
    F = start(instances(7)[-1], 7)
    value = evaluate(F, 7, [2] * 7)[4]
    assert mc.claim(F, 7, 7) and value < 0 and not mc.claim(F, 7, 8)
    print(f"negative control: value {value} at n = 14 = 3k + 2, k = 4, and the program does not prove the range n >= 3k + 2")


def prove(m, first, step):
    todo = instances(m)[first::step]
    good = 0
    for sides in todo:
        mc.claim.cache_clear()
        mc.one.cache_clear()
        good += mc.claim(start(sides, m), m, m)
    print(f"m = {m} [{first}::{step}]: {good} of {len(todo)} instances proved exactly, {mc.COUNT[0]} one-variable families")


if __name__ == "__main__":
    if sys.argv[1] == "formula":
        formula()
    else:
        prove(*map(int, sys.argv[2:5]))
