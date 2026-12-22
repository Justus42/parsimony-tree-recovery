"""End-to-end check of Lemmas 3 to 6 of BEWEIS.md: build many disjoint test places for a pair of trees and check on random outside
messages that flipping the marked blocks shifts s - t independently by exactly +-1.  Exact integers.
Sizes of the forcing sets come from a small dynamic program, not from the constant W = 384 of the proof.
python3 check_disjoint_places.py [seed]"""
import random, sys
import check_steps as cs
from functools import lru_cache
sys.setrecursionlimit(100000)

def forcing(t):                                                # smallest set of our type forcing the message of (v seen from p)
    @lru_cache(None)
    def f(v, p):
        if len(t[v]) == 1: return frozenset([v])
        a, b = t[v] - {p}; best = f(a, v) | f(b, v)
        for x, y in ((a, b), (b, a)):
            if len(t[y]) == 3:
                for z in t[y] - {v}:
                    c = f(x, v) | f(z, y)
                    if len(c) < len(best): best = c
        return best
    return f

def window_place(bt, bs, i, r=4):                              # chain place at i: colours of both windows, found by random search
    w, v = cs.window(bt, i, r), cs.window(bs, i, r)
    if not w or not v or {w[0][0], w[1][0]} == {v[0][0], v[1][0]}: return None
    def forced(sides, col):
        res = set()
        for m in range(3):
            for q in range(3):
                e = [m, q]
                for s in (0, 1):
                    for l in reversed(sides[s]): e[s] = cs.join(e[s], col[l])
                res.add(cs.join(*e))
        return res.pop() if len(res) == 1 else None
    L = sorted(set(sum(w, []) + sum(v, [])))
    for _ in range(20000):
        col = {l: cs.rng.choice([1, 2]) for l in L}; p = forced(w, col)
        if p is None: continue
        q = forced(v, col)
        if q is not None and p != q: return col
    raise AssertionError("no colouring found")

def run(n, moves, kind):
    t = cs.random_tree(range(n), kind); s = t
    for _ in range(moves): s = cs.spr(s)
    if moves == 0: s = cs.random_tree(range(n), kind)
    if cs.splits(t, n) == cs.splits(s, n): return None
    bt, bs = cs.reduce(t, s); L = cs.leaves(bt); places = []
    b = sum(not ((w := cs.window(bt, i, 4)) and (v := cs.window(bs, i, 4)) and {w[0][0], w[1][0]} == {v[0][0], v[1][0]}) for i in L)
    ft, fs = forcing(bt), forcing(bs)
    for A, B, fa, fb in ((bt, bs, ft, fs), (bs, bt, fs, ft)):
        for i, j in cs.cherries(A):
            (c,) = A[i]; (d,) = A[c] - {i, j}; (a,) = B[j]; u, v = B[a] - {j}
            if i in cs.under(B, v, a): u, v = v, u
            e, f = B[u] - {a}
            if i in cs.under(B, f, u): e, f = f, e
            col = {x: 1 for x in fa(d, c) | fb(v, a) | fb(f, u)}; col[i] = 2; places.append((len(col), j, col))
    for i in L:
        col = window_place(bt, bs, i)
        if col: places.append((len(col), i, col))
    used = set(); chosen = []
    for size, j, col in sorted(places, key=lambda q: q[:2]):
        N = set(col) | {j}
        if not N & used: used |= N; chosen.append((j, col))
    root = L[0]; ot, tt = cs.order(bt, root); os, ts = cs.order(bs, root); W = lambda c: cs.score(os, ts, root, c) - cs.score(ot, tt, root, c)
    for _ in range(3):
        c = {l: cs.rng.choice([0, 1, 2]) for l in L}
        for j, col in chosen: c.update(col); c[j] = 1
        w0 = W(c); d = {}
        for j, _ in chosen: c[j] = 2; d[j] = W(c) - w0; c[j] = 1; assert abs(d[j]) in (1, 2)
        pick = [j for j, _ in chosen if cs.rng.random() < .5]
        for j in pick: c[j] = 2
        assert W(c) - w0 == sum(d[j] for j in pick)
    return len(L), b, len(chosen), max((len(c) for _, c in chosen), default=0)

if __name__ == "__main__":
    for n, moves, kind in ((8, 1, "rnd"), (60, 3, "rnd"), (60, 3, "cat"), (200, 0, "rnd"), (200, 0, "cat"), (200, 10, "cat"), (400, 20, "rnd"), (400, 0, "rnd")):
        for _ in range(3): print(f"n={n} moves={moves or 'independent'} {kind}: (blocks, b, disjoint places, largest) =", run(n, moves, kind))
