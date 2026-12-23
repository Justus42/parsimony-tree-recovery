"""Exact check of the pairs quoted in BERICHT.md (integers and fractions only).

Three ways to count, written independently of the C++ search:
  A  all colourings with at most K changes in T are generated, changes counted with Fitch's rule
  B  the same colourings, changes counted as the largest number of edge-disjoint paths (Menger, augmenting paths)
  C  all 2^(n-1) colourings, changes counted with Sankoff's cost recursion, all orders in w
"""
import random
import sys
from collections import deque
from fractions import Fraction as Fr
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else [x for c in t for x in leaves(c)]


def remove(t, gone):
    if isinstance(t, int):
        return None if t in gone else t
    c = [y for y in (remove(x, gone) for x in t) if y is not None]
    return None if not c else c[0] if len(c) == 1 else tuple(c)


def few_changes(t, K):
    """[(set of leaves with colour 1 as bit mask, changes)] for all colourings with at most K changes."""
    def go(t):
        if isinstance(t, int):
            return [(0, 0, 1), (1 << t, 0, 2)]
        acc = go(t[0])
        for c in t[1:]:
            new = []
            right = go(c)
            for a, x, m in acc:
                for b, y, k in right:
                    cost = x + y + (0 if m & k else 1)
                    if cost <= K:
                        new.append((a | b, cost, (m & k) or 3))
            acc = new
        return acc
    return [(a, x) for a, x, _ in go(t)]


def fitch(t, masks):
    total = np.zeros(len(masks), dtype=np.int64)

    def go(t):
        nonlocal total
        if isinstance(t, int):
            return np.array([2 if m >> t & 1 else 1 for m in masks], dtype=np.int8)
        a = go(t[0])
        for c in t[1:]:
            i = a & go(c)
            total = total + (i == 0)
            a = np.where(i == 0, 3, i)
        return a
    go(t)
    return [int(x) for x in total]


def graph(t):
    adj, count = {}, [1000]

    def go(t):
        if isinstance(t, int):
            adj.setdefault(t, [])
            return t
        v = count[0]
        count[0] += 1
        adj[v] = []
        for c in t:
            u = go(c)
            adj[v].append(u)
            adj[u].append(v)
        return v
    go(t)
    return adj


def menger(adj, mask, lv):
    """Largest number of edge-disjoint paths between leaves of different colour."""
    flow, src, snk = {}, [x for x in lv if mask >> x & 1], {x for x in lv if not mask >> x & 1}
    used, value = set(), 0
    while True:
        prev = {s: None for s in src if s not in used}
        queue, end = deque(prev), None
        while queue and end is None:
            v = queue.popleft()
            for u in adj[v]:
                if u not in prev and flow.get((v, u), 0) < 1:
                    prev[u] = v
                    if u in snk and u not in used:
                        end = u
                        break
                    queue.append(u)
        if end is None:
            return value
        used.add(end)
        while prev[end] is not None:
            v = prev[end]
            flow[v, end] = flow.get((v, end), 0) + 1
            flow[end, v] = flow.get((end, v), 0) - 1
            end = v
        used.add(end)
        value += 1


def delta_few(T, S, K, how):
    d = [0] * (K + 1)
    chars = few_changes(T, K)
    masks = [m for m, _ in chars]
    if how == "A":
        s = fitch(S, masks)
        t = [x for _, x in chars]
    else:
        lv, gt, gs = leaves(T), graph(T), graph(S)
        t = [menger(gt, m, lv) for m in masks]
        s = [menger(gs, m, lv) for m in masks]
    for a, b in zip(t, s):
        d[a] += b - a
    return d


def sankoff(t, idx, n):
    N = 1 << (n - 1)
    x = np.arange(N, dtype=np.int64)

    def go(t):
        if isinstance(t, int):
            one = (x >> idx[t] & 1).astype(bool) if idx[t] < n - 1 else np.zeros(N, dtype=bool)
            return np.where(one, 60, 0).astype(np.int8), np.where(one, 0, 60).astype(np.int8)
        a = b = np.zeros(N, dtype=np.int8)
        for c in t:
            p, q = go(c)
            a, b = np.minimum(a + np.minimum(p, q + 1), 60), np.minimum(b + np.minimum(q, p + 1), 60)
        return a, b
    a, b = go(t)
    return np.minimum(a, b)


def delta_all(T, S):
    lv = sorted(leaves(T))
    idx = {l: i for i, l in enumerate(lv)}
    t, s = sankoff(T, idx, len(lv)).astype(np.int64), sankoff(S, idx, len(lv)).astype(np.int64)
    return [2 * int((s - t)[t == k].sum()) for k in range(int(t.max()) + 1)]


def binom(e, d):
    r = Fr(1)
    for i in range(d):
        r = r * (e - i) / (i + 1)
    return r


def series(d, n, orders):
    """[w^j] F = 1/2 [z^(j+1)] Delta(z) (1+2z)^((3j+6-n)/2), j < orders."""
    return [sum(Fr(d[k]) * binom(Fr(3 * j + 6 - n, 2), j + 1 - k) * 2 ** (j + 1 - k)
                for k in range(1, min(len(d), j + 2))) / 2 for j in range(orders)]


def gain(T, S, pair, delta, orders):
    n = len(leaves(T))
    a = series(delta(T, S), n, orders)
    b = series(delta(remove(T, pair), remove(S, pair)), n - 2, orders)
    return [x - y for x, y in zip(a, b)], a


PAIRS = [
    ("known counterexample to 'every cherry', n = 15", (0, (3, ((5, 13), (((6, (9, (((((11, 10), 7), 12), 8), 4))), 1), (14, 2))))),
     (0, (3, (((2, 14), (12, (8, ((9, (6, 1)), 4)))), (7, ((11, 10), (5, 13)))))), {(10, 11): -1, (0, 3): 19, (2, 14): 19, (5, 13): 25}),
    ("two cherries, S has both, n = 18",
     (15, (((((((((0, 16), 9), 14), 2), 12), 6), 7), 8), (((((((1, 17), 11), 3), 5), 4), 10), 13))),
     (15, ((13, 10), ((((12, (2, (((4, 5), (((0, 16), (9, (1, 17))), (3, 11))), 14))), 6), 7), 8))), {(0, 16): -1}),
    ("two cherries, S has both, n = 26",
     (23, (((((((((((((((((((((0, 24), 4), 7), 15), 8), 13), 3), 6), 14), 12), 18), 9), 5), 16), 10), 22), 17), 20), 19), 2), (((1, 25), 11), 21))),
     (23, ((((15, (((3, (6, (14, (12, ((9, (5, (((22, (17, (20, 19))), 10), 16))), 18))))), 13), 8)), 7), ((((0, 24), (1, 25)), 4), (21, 11))), 2)),
     {(0, 24): -9, (1, 25): 58}),
    ("two cherries, S has neither, n = 22",
     (21, ((((((((0, 1), 18), 7), 8), 6), 12), 9), ((((((((((((2, 3), 17), 11), 19), 14), 10), 15), 13), 16), 5), 4), 20))),
     (21, ((9, (12, (6, ((7, (((((3, 2), 1), (0, 18)), (11, 17)), (14, 19))), 8)))), (((((13, (10, 15)), 16), 5), 4), 20))),
     {(0, 1): -1, (2, 3): 46}),
    ("both cherries equally weak, n = 24",
     (23, ((((((((((((((((((((0, 1), 7), 22), 9), 14), 21), 13), 6), 12), 17), 15), 20), 11), 4), 18), 10), 5), 19), 8), ((2, 3), 16))),
     (23, (8, ((2, (0, ((3, 16), (1, 7)))), (5, ((10, ((4, (11, ((15, (((6, (13, (21, (14, (22, 9))))), 12), 17)), 20))), 18)), 19))))),
     {(0, 1): 11, (2, 3): 11}),
]


def caterpillar(blocks):
    t = blocks[0]
    for b in blocks[1:-1]:
        t = (t, b)
    return (t, blocks[-1])


def random_pair(rng, n):
    def insert(t, l):
        spots = 2 * len(leaves(t)) - 1
        def go(t, k):
            if k == 0:
                return (t, l)
            k -= 1
            for i, c in enumerate(t):
                size = 2 * len(leaves(c)) - 1
                if k < size:
                    return t[:i] + (go(c, k),) + t[i + 1:]
                k -= size
        return go(t, rng.randrange(spots))
    T = S = 1
    for l in range(2, n):
        T = insert(T, l)
        S = insert(S, l)
    if rng.random() < 0.5:                      # S close to T: three leaves are moved
        S = T
        for l in rng.sample(range(1, n), 3):
            S = insert(remove(S, {l}), l)
    return (0, T), (0, S)


def cherries(t):
    out = []
    def go(t):
        if isinstance(t, int):
            return
        if len(t) == 2 and all(isinstance(c, int) for c in t):
            out.append(t)
        for c in t:
            go(c)
    go(t[1])
    if isinstance(t[1], tuple):
        out += [(t[0], c) for c in t[1] if isinstance(c, int)]
    return out


def high_orders(count):
    rng, done, bad_single = random.Random(1), 0, 0
    while done < count:
        n = rng.randrange(9, 13)
        T, S = random_pair(rng, n)
        if not any(delta_few(T, S, 1, "A")):
            continue
        ok = []
        for pair in cherries(T):
            if any(delta_few(remove(T, pair), remove(S, pair), 1, "A")):
                g, _ = gain(T, S, pair, lambda a, b: delta_few(a, b, n, "A"), 121)
                ok.append(min(g) >= 0)
        assert any(ok), (T, S)
        bad_single += not all(ok)
        done += 1
    return f"one good cherry in each pair, pairs with a bad cherry {bad_single}"


def main():
    for name, T, S, want in PAIRS:
        n = len(leaves(T))
        print(f"{name}\n  T = {T}\n  S = {S}")
        assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
        for pair, first in want.items():
            res = {h: gain(T, S, pair, lambda a, b, h=h: delta_few(a, b, 2, h), 2) for h in "AB"}
            assert res["A"] == res["B"] and res["A"][0][1] == first, (name, pair, res)
            line = f"  {pair}: orders 0, 1 = {[str(x) for x in res['A'][0]]} (A = B)"
            if n <= 22:
                g, f = gain(T, S, pair, delta_all, 40)
                assert g[:2] == res["A"][0]
                line += f"; all 40 orders by C, negative at {[j for j, x in enumerate(g) if x < 0]}, orders 0-4 {[str(x) for x in g[:5]]}"
            print(line)
        print(f"  F orders 0, 1 = {[str(x) for x in res['A'][1]]}")
    print("family: {2,3} moved from the far end to the leaf 0 of the cherry {0,1}; only {0,1} is suitable")
    for n in (12, 16, 20, 30, 40):
        row = list(range(4, n))
        T = caterpillar([(0, 1)] + row + [(2, 3)])
        S = caterpillar([((0, (2, 3)), 1)] + row)
        g, f = gain(T, S, (0, 1), lambda a, b: delta_few(a, b, 2, "A"), 2)
        assert g == [2, 4] and f[0] == n - 4
        print(f"  n = {n}: gain {[str(x) for x in g]}, F {[str(x) for x in f]}")
    print("orders 0-120, 80 random pairs with 9 to 12 leaves, exact:", high_orders(80))
    print("all assertions hold")


if __name__ == "__main__":
    sys.exit(main())
