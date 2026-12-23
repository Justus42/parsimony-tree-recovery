"""Independent exact check (Python integers and fractions, Sankoff's cost recursion, no code shared with the C++ files).

  1  J* for all pairs with n = 5, 6, 7 leaves, every shape of T, every S, every cherry, k <= 14
     and the leaf version M* for every leaf
  2  the recursion H(T,S) = H(T-i,S-i) + H+ + O and the reduction formula for common blocks, random pairs
  3  the known pairs that refute "every cherry" for the power series version (n = 15, 18, 22)
  4  the family with a longer and longer common chain (n = 26 ... 50), k <= 4
  5  inequality (E) of pull request 134 with 3/2 instead of 2 fails in order 3 (common chain, n = 60, 100)
  6  the integral formula for D_k (floating point)
"""
import cmath
import itertools
import math
import os
import random
import sys
from fractions import Fraction as Fr
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "ordnung-eins"))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def drop(t, out):
    if isinstance(t, int):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def splits(t):
    allv, res = frozenset(leaves(t)), set()

    def go(u):
        s = frozenset(leaves(u))
        res.add(min(s, allv - s, key=lambda q: (len(q), sorted(q))))
        if not isinstance(u, int):
            go(u[0]), go(u[1])
    go(t)
    return res


def lengths(t, order):
    """Array of l(x,t) over all 2^n colourings of the leaves in `order` (Sankoff)."""
    n = len(order)
    x = np.arange(1 << n)

    def go(u):
        if isinstance(u, int):
            bit = (x >> order.index(u)) & 1
            return bit * 99, (1 - bit) * 99
        a, b = go(u[0]), go(u[1])
        return tuple(np.minimum(a[c], a[1 - c] + 1) + np.minimum(b[c], b[1 - c] + 1) for c in (0, 1))
    c = go(t)
    return np.minimum(*c)


def delta(T, S):
    order = sorted(leaves(T))
    if len(order) < 4 or splits(T) == splits(S):
        return [0]
    t, s = lengths(T, order), lengths(S, order)
    return [int((s - t)[t == k].sum()) for k in range(int(t.max()) + 1)]


def coeff(G, k, a):
    """[z^k] (1+2z)^a G"""
    return sum(math.comb(a, i) * 2 ** i * G[k - i] for i in range(min(a, k) + 1) if k - i < len(G))


def minus(A, B, f):
    """A - f*B for polynomials"""
    out = [0] * (max(len(A), len(B) + len(f)) + 1)
    for i, v in enumerate(A):
        out[i] += v
    for i, v in enumerate(B):
        for j, c in enumerate(f):
            out[i + j] -= v * c
    return out


def cherries(t):
    """Cherries of the unrooted tree: pairs of leaves whose split {i,j} | rest is an edge."""
    return [tuple(sorted(s)) for s in splits(t) if len(s) == 2]


def least(n, k, c):
    return max(0, -((n - 3 * k - c) // 2))


def gains(T, S, kmax):
    n, D, res = len(leaves(T)), delta(T, S), {}
    for i, j in cherries(T):
        G = minus(D, delta(drop(T, {i, j}), drop(S, {i, j})), [1, 2])
        res[i, j] = [coeff(G, k, least(n, k, 3)) for k in range(1, kmax + 1)], D
    return res


def all_trees(n):
    def ins(t, x):
        yield (t, x)
        if not isinstance(t, int):
            for a in ins(t[0], x):
                yield (a, t[1])
            for b in ins(t[1], x):
                yield (t[0], b)
    cur = [1]
    for l in range(2, n):
        cur = [u for t in cur for u in ins(t, l)]
    return [(0, t) for t in cur]


def shape(t):
    adj, cnt = {}, itertools.count(100)

    def go(u):
        if isinstance(u, int):
            adj.setdefault(u, [])
            return u
        v = next(cnt)
        adj[v] = []
        for c in u:
            w = go(c)
            adj[v].append(w)
            adj[w].append(v)
        return v
    a, b = go(t[0]), go(t[1])
    adj[a].append(b), adj[b].append(a)

    def code(v, p):
        return "(" + "".join(sorted(code(w, v) for w in adj[v] if w != p)) + ")"
    return min(code(v, None) for v in adj)


def part1():
    for n in (5, 6, 7):
        trees, seen, cache = all_trees(n), {}, {}
        for t in trees:
            seen.setdefault(shape(t), t)

        def dl(T, S):
            key = (frozenset(splits(T)), frozenset(splits(S))) if len(leaves(T)) >= 4 else 0
            if key not in cache:
                cache[key] = delta(T, S)
            return cache[key]
        pairs = cher = leaf = 0
        for T in seen.values():
            st = splits(T)
            for S in trees:
                if splits(S) == st:
                    continue
                pairs += 1
                D = delta(T, S)
                for i, j in cherries(T):
                    G = minus(D, dl(drop(T, {i, j}), drop(S, {i, j})), [1, 2])
                    assert all(coeff(G, k, least(n, k, 3)) >= 0 for k in range(1, 15)), (T, S, i, j)
                    cher += 1
                for i in range(n):
                    G = minus(D, dl(drop(T, {i}), drop(S, {i})), [1])
                    assert all(coeff(G, k, least(n, k, 2)) >= 0 for k in range(1, 15)), (T, S, i)
                    leaf += 1
        print(f"1  n={n}: {len(seen)} shapes, {pairs} pairs, {cher} cherries, {leaf} leaves, no violation")


def random_tree(lv, rng):
    t = [*lv]
    while len(t) > 1:
        a = t.pop(rng.randrange(len(t)))
        i = rng.randrange(len(t))
        t[i] = (t[i], a)
    return t[0]


def poly(vals, w, m=30):
    out = [0] * m
    for v, c in zip(vals, w):
        out[int(v)] += int(c)
    return out


def part2():
    rng = random.Random(4)
    for _ in range(150):
        n = rng.randrange(5, 10)
        T, S = random_tree(range(n), rng), random_tree(range(n), rng)
        order = list(range(n))
        t, s = lengths(T, order), lengths(S, order)
        i = rng.randrange(n)
        x = np.arange(1 << n)
        y = x[(x >> i) & 1 == 0]
        t0, t1, s0, s1 = t[y], t[y | 1 << i], s[y], s[y | 1 << i]
        tp, sp = np.maximum(t0, t1), np.maximum(s0, s1)
        tm, sm = np.minimum(t0, t1), np.minimum(s0, s1)
        Dp, Dm = poly(tp, sp - tp), poly(tm, sm - tm)
        O = poly(tm, (t1 - t0) * (s1 - s0) == -1)
        D = poly(t, s - t)
        assert Dm == [*delta(drop(T, {i}), drop(S, {i})), *[0] * 30][:30]
        assert D == [a + b + c - (O[k - 1] if k else 0) for k, (a, b, c) in enumerate(zip(Dp, Dm, O))]
        # H = Delta/(1-z) has coefficients >= 0, for (t,s) as well as for (t+,s+)
        assert min(np.cumsum(D)) >= 0 and min(np.cumsum(Dp)) >= 0
    # common block: g(d) = (1+2z) g(d-2) + 2z g(d-3)
    for _ in range(40):
        m = rng.randrange(4, 7)
        T, S = random_tree(range(m), rng), random_tree(range(m), rng)

        def blow(t, d):
            if isinstance(t, int):
                b = 0
                for q in range(1, d):
                    b = (b, 50 + q)
                return b if t == 0 else t
            return (blow(t[0], d), blow(t[1], d))
        d = rng.randrange(4, 6)
        g = {e: delta(blow(T, e), blow(S, e)) for e in (d, d - 2, d - 3)}
        rest = minus(minus(g[d], g[d - 2], [1, 2]), g[d - 3], [0, 2])
        assert not any(rest)
    print("2  recursion with H+ and O: 150 pairs, block recursion: 40 pairs, all exact")


KNOWN = [
    ((0, (3, ((5, 13), (((6, (9, (((((11, 10), 7), 12), 8), 4))), 1), (14, 2))))),
     (0, (3, (((2, 14), (12, (8, ((9, (6, 1)), 4)))), (7, ((11, 10), (5, 13))))))),
    ((15, (((((((((0, 16), 9), 14), 2), 12), 6), 7), 8), (((((((1, 17), 11), 3), 5), 4), 10), 13))),
     (15, ((13, 10), ((((12, (2, (((4, 5), (((0, 16), (9, (1, 17))), (3, 11))), 14))), 6), 7), 8)))),
    ((21, ((((((((0, 1), 18), 7), 8), 6), 12), 9), ((((((((((((2, 3), 17), 11), 19), 14), 10), 15), 13), 16), 5), 4), 20))),
     (21, ((9, (12, (6, ((7, (((((3, 2), 1), (0, 18)), (11, 17)), (14, 19))), 8)))), (((((13, (10, 15)), 16), 5), 4), 20)))),
]


def part3():
    for T, S in KNOWN:
        n = len(leaves(T))
        low = {}
        for c, (g, D) in gains(T, S, 40).items():
            assert min(g) > 0
            low[c] = round(min(float(Fr(g[k - 1], coeff(D, k, least(n, k, 3)))) for k in range(1, 41)), 4)
        print(f"3  n={n}: J* holds for every cherry, k <= 40; smallest gain/value per cherry {low}")


def part4():
    import higher_orders as ho
    for extra in (0, 12, 24):
        new = list(range(26, 26 + extra))
        T, S = ho.lengthen(ho.T26, new), ho.lengthen(ho.S26, new)
        n = 26 + extra

        def low(T, S):
            acc = [0] * 5
            for (k, _), xs in ho.few_changes(T, 4).items():
                acc[k] += ho.total_length(S, xs) - k * len(xs)
            return acc
        D = low(T, S)
        for c in ((0, 24), (1, 25)):
            G = minus(D, low(drop(T, set(c)), drop(S, set(c))), [1, 2])
            assert all(G[k] > 0 for k in range(1, 5))
            print(f"4  n={n} cherry {c}: gain for k=1..4 {G[1:5]}, value {D[1:5]}")


def u_coeff(e, k):
    v = Fr(1) if k == 0 else Fr(e)
    for i in range(1, k):
        v *= 3 * k + e - 2 * i
    return v / math.factorial(k)


def part5():
    """T a caterpillar with cherries {0,1} and {2,3} at its ends, in S the cherry {2,3} hangs at leaf 0."""
    def low(n_chain, pair, kmax):
        # states: (Sankoff cost vectors of T and S, normalised) -> {(cost T, cost S): count}
        inf = 99
        lf = lambda c: (0, inf) if c == 0 else (inf, 0)

        def join(a, b):
            v = [min(a[c], a[1 - c] + 1) + min(b[c], b[1 - c] + 1) for c in (0, 1)]
            m = min(v)
            return (min(v[0] - m, 2), min(v[1] - m, 2)), m
        D = [0] * (kmax + 1)
        for col in itertools.product((0, 1), repeat=4 if pair else 2):
            c2, c3 = col[-2:]
            k23, cost23 = join(lf(c2), lf(c3))
            if pair:
                a, ca = join(lf(col[0]), lf(col[1]))
                b, cb = join(lf(col[0]), k23)
                b, cb2 = join(b, lf(col[1]))
                states = {(a, b): {(ca, cost23 + cb + cb2): 1}}
            else:
                states = {((0, 0), k23): {(0, cost23): 1}}
            for _ in range(n_chain):
                new = {}
                for (a, b), d in states.items():
                    for c in (0, 1):
                        a2, x = join(a, lf(c))
                        b2, y = join(b, lf(c))
                        tgt = new.setdefault((a2, b2), {})
                        for (t, s), m in d.items():
                            if t + x <= kmax:
                                tgt[t + x, s + y] = tgt.get((t + x, s + y), 0) + m
                states = new
            for (a, b), d in states.items():
                _, x = join(a, k23)
                for (t, s), m in d.items():
                    if t + x + cost23 <= kmax:
                        D[t + x + cost23] += m * (s - t - x - cost23)
        return D

    def F(D, n, J):
        R, acc = [], 0
        for k in range(1, J + 2):
            acc += D[k]
            R.append(Fr(acc, 2))
        return [sum(R[i] * u_coeff(3 * i + 8 - n, j - i) for i in range(j + 1)) for j in range(J + 1)]
    for m in (6, 56, 96):
        n = m + 4
        a, b, c = F(low(m, 1, 4), n, 3), F(low(m, 0, 4), n - 2, 3), F(low(m - 1, 0, 4), n - 3, 3)
        br = [a[j] - b[j] - (2 * c[j - 1] if j else 0) for j in range(4)]
        print(f"5  n={n}: F_1={a[1]}, Br_1={br[1]}, F_3={a[3]}, Br_3={br[3]}, Br_3/F_3 = {float(br[3] / a[3]):.4f}")


def part6():
    rng = random.Random(1)
    for n, k in ((9, 2), (12, 3), (13, 3), (14, 3), (11, 2)):
        T, S = random_tree(range(n), rng), random_tree(range(n), rng)
        D = delta(T, S)
        N, total = 200000, 0.0
        for m in range(N):                       # midpoint rule in phi on (0, pi/3)
            f = (m + 0.5) * math.pi / 3 / N
            u = math.sqrt(1 + 2 * math.cos(2 * f)) * cmath.exp(1j * f)
            z = (u * u - 1) / 2
            R = sum(d * z ** i for i, d in enumerate(D)) / (2 * z * (1 - z))
            g = 1 + 2 * math.cos(2 * f)
            w = math.cos(f) * g ** -1.5
            dw = -math.sin(f) * g ** -1.5 + 6 * math.cos(f) * math.sin(2 * f) * g ** -2.5
            total += (R * u ** (5 - 3 * k)).imag * w ** -k * dw
        total *= 2 / math.pi * math.pi / 3 / N
        print(f"6  n={n} k={k}: D_k = {D[k]}, integral = {total:.4f}")


if __name__ == "__main__":
    todo = sys.argv[1:] or list("123456")
    for p in todo:
        globals()["part" + p]()
