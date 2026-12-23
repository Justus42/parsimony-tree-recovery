"""verify_d1.py < pairs   ("k sizes T S" per line, S != T on common blocks)

Second, independent count for d1_search.cpp: trees on single leaves, all 2^n characters, Sankoff's cost
recursion (no Fitch sets, no block states, no closed gain formula: every candidate tree is built and counted in full).
Distances come from breadth-first search over the edges of T - B, edges being adjacent when they share a node.
Listed: best gain of moving one maximal common subtree B by distance from its true place, places INSIDE other
blocks included, and E(S) = sum over A_k(T) of l(x,S) - k. Every integer is exact."""
import sys
from collections import deque
import numpy as np


def leaves(t):
    return 1 << t if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def blocks(sizes):
    out, c = [], 0
    for d in sizes:
        t = c
        for q in range(c + 1, c + d):
            t = (t, q)
        out.append(t)
        c += d
    return out


def fill(t, b):
    return b[t] if isinstance(t, int) else (fill(t[0], b), fill(t[1], b))


def cut(t, B):
    if leaves(t) == B:
        return None
    if isinstance(t, int):
        return t
    a, b = cut(t[0], B), cut(t[1], B)
    return b if a is None else a if b is None else (a, b)


def edges(t, everything):
    """Unrooted edges of nested t = (l, r): split -> set of end nodes; a node is named by its three splits."""
    norm = lambda x: min(x, everything ^ x)
    ends = {}

    def go(u, down):                       # down: the split of the edge above u
        if isinstance(u, int):
            return
        three = frozenset([down, norm(leaves(u[0])), norm(leaves(u[1]))])
        for s in three:
            ends.setdefault(s, set()).add(three)
        go(u[0], norm(leaves(u[0])))
        go(u[1], norm(leaves(u[1])))
    top = norm(leaves(t[0]))
    ends.setdefault(top, set())
    go(t[0], top)
    go(t[1], top)
    return ends


def true_place(T, B):
    """split of T - B whose edge carries B in T"""
    rest = leaves(T) ^ B
    r = cut(T, B)
    for s in edges(r, rest):
        for side in (s, rest ^ s):
            if same(attach(r, side, B, None), T):
                return s
    raise ValueError


def attach(t, side, B, b):
    """hang b (leaf set B) on the edge of t with split side | rest; b None: leaf set only"""
    piece = b if b is not None else ("B", B)
    if leaves2(t) == side:
        return (t, piece)
    if isinstance(t, int) or t[0] == "B":
        return t
    return (attach(t[0], side, B, b), attach(t[1], side, B, b))


def leaves2(t):
    return 1 << t if isinstance(t, int) else t[1] if t[0] == "B" else leaves2(t[0]) | leaves2(t[1])


def splits2(t, full):
    out = set()

    def go(u):
        x = leaves2(u)
        out.add(min(x, full ^ x))
        if not isinstance(u, int) and u[0] != "B":
            go(u[0])
            go(u[1])
    go(t)
    return out


def same(a, T):
    full = leaves(T)
    return splits2(a, full) <= splits2(T, full) and leaves2(a) == full and count(a) > 0


def count(t):
    return 1 if isinstance(t, int) or t[0] == "B" else count(t[0]) + count(t[1])


def cost(t, x):
    def go(u):
        if isinstance(u, int):
            c = (x >> u & 1).astype(np.int8)
            return c * 50, (1 - c) * 50
        a, b = go(u[0])
        c, d = go(u[1])
        return np.minimum(a, b + 1) + np.minimum(c, d + 1), np.minimum(b, a + 1) + np.minimum(d, c + 1)
    return np.minimum(*[np.minimum(z, 50) for z in go(t)])


def kept(T, k, n):
    out = []
    for s in range(0, 1 << n - 1, 1 << 20):
        x = np.arange(s, min(s + (1 << 20), 1 << n - 1), dtype=np.int64)
        out.append(x[cost(T, x) == k])
    return np.concatenate(out)


def main():
    for line in sys.stdin:
        w = line.split()
        if len(w) < 4:
            continue
        k, sizes, T, S = int(w[0]), [int(v) for v in w[1].split(",")], eval(w[2]), eval(w[3])
        n, b = sum(sizes), blocks([int(v) for v in w[1].split(",")])
        T, S = fill(T, b), fill(S, b)
        x = kept(T, k, n)
        total = lambda t: 2 * int(cost(t, x).astype(np.int64).sum())
        base, by = total(S), {}
        for piece in b:
            B = leaves(piece)
            rest = leaves(T) ^ B
            eT, eS = edges(cut(T, B), rest), edges(cut(S, B), rest)
            home = true_place(T, B)
            dist, todo = {home: 0}, deque([home])
            while todo:
                s = todo.popleft()
                for q in eT:
                    if q not in dist and eT[q] & eT[s]:
                        dist[q] = dist[s] + 1
                        todo.append(q)
            here = true_place(S, B)
            for s in eS:
                if s in dist and s != here and (len(w) > 4 or dist[s] <= 1):
                    R = cut(S, B)
                    new = attach(R, s, B, piece)
                    if leaves(new) != leaves(T):
                        new = attach(R, rest ^ s, B, piece)
                    assert leaves(new) == leaves(T)
                    by[dist[s]] = max(by.get(dist[s], -10**18), base - total(new))
        print(f"k={k} n={n} |A_k|={2 * len(x)} E(S)={base - 2 * k * len(x)} best gain by distance: {dict(sorted(by.items()))}  {w[1]} {w[2]} {w[3]}", flush=True)


if __name__ == "__main__":
    main()
