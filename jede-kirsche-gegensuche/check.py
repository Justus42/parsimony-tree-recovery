"""Exact second check (Python integers only, no code shared with the C++ programs).

  A  l(x, tree) for all colourings by Sankoff's cost recursion (numpy int64), then J* / M* with exact integers
  B  large pairs from many.cpp: polynomial recursion over joint messages of both trees, exact integers;
     its counts are compared with A for an expanded pair with 16 leaves
usage: python3 check.py
"""
import math
import pathlib
import re
from fractions import Fraction

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def drop(t, out):
    if isinstance(t, int):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def sankoff(t, pos, x):
    def go(u):
        if isinstance(u, int):
            bit = ((x >> pos[u]) & 1).astype(np.int8)
            return bit * 60, (1 - bit) * 60
        a, b = go(u[0]), go(u[1])
        return tuple(np.minimum(a[c], a[1 - c] + 1) + np.minimum(b[c], b[1 - c] + 1) for c in (0, 1))
    return np.minimum(*go(t))


def delta(T, S):
    """[D_0, D_1, ...], D_k = sum of l(x,S)-k over all 2^n colourings with l(x,T) = k"""
    lv = sorted(leaves(T))
    assert lv == sorted(leaves(S))
    pos = {v: i for i, v in enumerate(lv)}
    x = np.arange(1 << (len(lv) - 1), dtype=np.int64)
    t, s = sankoff(T, pos, x), sankoff(S, pos, x)
    d = s.astype(np.int64) - t
    return [2 * int(d[t == k].sum()) for k in range(int(t.max()) + 1)]


def coeff(D, k, a):
    """[z^k] (1+2z)^a D"""
    return sum(math.comb(a, i) * 2 ** i * D[k - i] for i in range(k + 1) if k - i < len(D))


def table(n, D, D2, k, c, extra):
    a = max(0, -((n - 3 * k - c) // 2))
    v = coeff(D, k, a)
    return v - coeff(D2, k, a + extra), v, a


# ---- B
def add(p, q, shift=0, f=1):
    p.extend([0] * (len(q) + shift - len(p)))
    for i, v in enumerate(q):
        p[i + shift] += f * v


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        if v:
            for j, w in enumerate(q):
                r[i + j] += v * w
    return r


def meet(a, b):
    """messages as sets: 1, 2 or 3"""
    return (a & b, 0) if a & b else (a | b, 1)


def fold(tree, state):
    """message at the top and number of changes for given unit messages"""
    if isinstance(tree, int):
        return state[tree], 0
    a, x = fold(tree[0], state)
    b, y = fold(tree[1], state)
    m, z = meet(a, b)
    return m, x + y + z


LEAF = (1, {(1, 1): ([1], [0]), (2, 2): ([1], [0])})
cache = {}


def combine(T, S, units):
    """joint state of a rooted pair (T,S) over the given units; closes nothing"""
    out = {}

    def go(i, st, N, W):
        if i == len(units):
            a, x = fold(T, [p for p, _ in st])
            b, y = fold(S, [q for _, q in st])
            n, w = out.setdefault((a, b), ([0], [0]))
            add(n, N, x)
            add(w, W, x)
            add(w, N, x, y - x)
            return
        for m, (n, w) in units[i][1].items():
            W2 = mul(W, n)
            add(W2, mul(N, w))
            go(i + 1, st + [m], mul(N, n), W2)
    go(0, [], [1], [0])
    return sum(u[0] for u in units), out


def block(s):
    if s == "x":
        return LEAF
    if s not in cache:
        parts, depth, cur = [], 0, ""
        for ch in s[1:-1]:
            depth += (ch in "(<") - (ch in ")>")
            if ch == "," and not depth:
                parts.append(cur)
                cur = ""
            else:
                cur += ch
        u = [block(p) for p in parts + [cur]]
        cache[s] = combine((0, 1), (0, 1), u) if len(u) == 2 else combine(((0, 1), 2), ((0, 2), 1), u)
    return cache[s]


def big(T, S, units):
    n, out = combine(T, S, units)
    d = [0]
    for _, w in out.values():
        add(d, w)
    return n, d


def relabel(t, m):
    return m[t] if isinstance(t, int) else (relabel(t[0], m), relabel(t[1], m))


def expand(s, start):
    """(T, S) with leaves start, start+1, ... for a block string"""
    if s == "x":
        return start, start, start + 1
    parts, depth, cur = [], 0, ""
    for ch in s[1:-1]:
        depth += (ch in "(<") - (ch in ")>")
        if ch == "," and not depth:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    r = []
    for p in parts + [cur]:
        a, b, start = expand(p, start)
        r.append((a, b))
    if len(r) == 2:
        return (r[0][0], r[1][0]), (r[0][1], r[1][1]), start
    return ((r[0][0], r[1][0]), r[2][0]), ((r[0][1], r[2][1]), r[1][1]), start


def subst(t, m):
    return m[t] if isinstance(t, int) else (subst(t[0], m), subst(t[1], m))


def tree(s):
    return eval(s, {"__builtins__": {}})


def main():
    print("control, n = 8, k = 2, range 3k+2 (outside J*): gain must be negative for some pair")
    T, S = tree(CONTROL[0]), tree(CONTROL[1])
    D = delta(T, S)
    for ij in ((a, b) for a in range(8) for b in range(a) if cherry(T, a, b)):
        g, v, a = table(8, D, delta(drop(T, ij), drop(S, ij)), 2, 2, 1)
        print(f"  cherry {ij}: gain {g}, value {v}, a = {a}")
    print("tightest pairs found (J*, cherry {0,1} or as named)")
    for name, n, ij, k, T, S in SMALL:
        T, S = tree(T), tree(S)
        g, v, a = table(n, delta(T, S), delta(drop(T, ij), drop(S, ij)), k, 3, 1)
        assert g > 0
        print(f"  {name}: n={n} k={k} a={a} gain {g if g < 10**12 else '%.4g' % g} gain/value {float(Fraction(g, v)):.5f}")
    print("large pairs of many.cpp, exact")
    for line in (HERE / "ergebnisse" / "many_check.txt").read_text().splitlines():
        m = re.match(r"\s*\d+\.\. (\S+) N=(\d+) k=(\d+) (\S+) \| (\S+) units (.*)", line)
        if not m:
            continue
        want, N, k, T, S, units = float(m[1]), int(m[2]), int(m[3]), tree(m[4]), tree(m[5]), m[6].split()
        bl = [block(u) for u in units]
        n, D = big(T, S, bl)
        assert n == N
        keep = [i for i in range(len(units)) if i > 1]
        ren = {v: i for i, v in enumerate(keep)}
        _, D2 = big(relabel(drop(T, (0, 1)), ren), relabel(drop(S, (0, 1)), ren), [bl[i] for i in keep])
        g, v, a = table(N, D, D2, k, 3, 1)
        got = float(Fraction(g, v))
        extra = ""
        if N <= 20:
            pos, mT, mS = 0, {}, {}
            for i, u in enumerate(units):
                mT[i], mS[i], pos = expand(u, pos)
            E = delta(subst(T, mT), subst(S, mS))
            extra = "  recursion and Sankoff agree" if E == D[:len(E)] and not any(D[len(E):]) else "  MISMATCH"
        print(f"  N={N} k={k} a={a} gain/value {got:.5f} (search said {want:.5f}){extra}")
    print("large common blocks of blk.cpp, exact")
    for name in ("blocks_N32", "blocks_N50"):
        text = (HERE / "ergebnisse" / f"{name}.txt").read_text()
        d = [int(v) for v in re.search(r"blocks([ \d]*) evals", text)[1].split()]
        m = int(re.search(r"m=(\d+)", text)[1])
        k, T, S = re.search(r"\n  k=(\d+) (\S+) \| (\S+)", text).groups()
        want = float(re.search(rf" k={k}:(\S+)", text)[1])
        names = ["x"] * (m - 1 - len(d)) + ["(" * (v - 1) + "x" + ",x)" * (v - 1) for v in d] + ["x"]
        g, v, a, N = big_gain(tree(T), tree(S), [block(u) for u in names], int(k))
        print(f"  N={N} blocks {d} k={k} a={a} gain/value {float(Fraction(g, v)):.5f} (search said {want:.5f})")


def big_gain(T, S, bl, k):
    """fixes the colour of the last unit (a single leaf) to save half of the work"""
    bl = bl[:-1] + [(1, {(1, 1): ([1], [0])})]
    N, D = big(T, S, bl)
    ren = {v: v - 2 for v in range(2, len(bl))}
    _, D2 = big(relabel(drop(T, (0, 1)), ren), relabel(drop(S, (0, 1)), ren), bl[2:])
    return (*table(N, D, D2, k, 3, 1), N)


def cherry(t, a, b):
    lv = sorted(leaves(t))
    rest = [v for v in lv if v not in (a, b)]

    def go(u):
        s = sorted(leaves(u))
        return s in (sorted((a, b)), rest) or (not isinstance(u, int) and (go(u[0]) or go(u[1])))
    return go(t)


CONTROL = ("(7,((((0,4),(3,6)),(2,5)),1))", "(7,((((0,4),(2,5)),(3,6)),1))")
SMALL = [
    ("search", 12, (0, 1), 3, "(11,((8,(2,(6,(((3,(0,1)),7),10)))),((5,9),4)))",
     "(11,(((((9,5),3),(1,0)),4),(((6,(10,7)),2),8)))"),
    ("search", 15, (0, 1), 4, "(14,((7,8),(3,((5,(13,11)),((2,(((12,(4,(0,1))),9),10)),6)))))",
     "(14,(((4,(8,7)),(0,1)),(3,(((13,11),5),(6,(2,(10,(9,12))))))))"),
    ("search", 18, (0, 1), 5, "(17,(((11,12),8),((10,(2,16)),((((5,(((((0,1),6),14),4),7)),15),(3,9)),13))))",
     "(17,(((10,(16,2)),(13,((3,9),(15,(((14,4),7),5))))),((6,((0,1),(12,11))),8)))"),
    ("search", 21, (0, 1), 6, "(20,(12,((11,8),(((3,16),(19,(((4,(((0,1),14),18)),6),(9,13)))),((5,((7,10),(2,15))),17)))))",
     "(20,(((((3,16),(((6,(4,18)),(9,13)),19)),((5,((7,10),(((2,15),(1,0)),14))),17)),(11,8)),12))"),
    ("search", 13, (0, 1), 40, "(12,(((8,(9,(2,7))),3),((((((0,1),5),4),10),6),11)))",
     "(12,((((10,4),6),11),(3,(8,(((0,1),((2,7),5)),9)))))"),
    ("search", 14, (0, 1), 9, "(13,((10,((11,(4,(8,(((3,(2,(0,1))),9),6)))),5)),(7,12)))",
     "(13,((10,(5,((4,(8,((3,9),6))),11))),(2,((12,7),(0,1)))))"),
    ("search", 16, (0, 1), 9, "(15,((3,(12,((5,8),((6,((((10,(0,1)),4),2),13)),9)))),((7,14),11)))",
     "(15,((3,(((5,8),(((13,(2,4)),6),9)),12)),((10,((7,14),(0,1))),11)))"),
]
if __name__ == "__main__":
    main()
