"""All shapes of unrooted binary trees T on n leaves, with symmetries, as jobs for exhaust.cpp.

Usage: python3 shapes.py n r > jobs.txt      (the last r leaves are inserted after the symmetry reduction)

A job line is:  digits of T (insertion code, see decode/encode) | generators (permutations of the n leaves).
All generators map {n-r, ..., n-1} to itself, so they act on trees with leaves 0, ..., n-r-1.
"""
import sys
from itertools import combinations


def shapes(n):
    """Rooted trees as nested tuples; unrooted shapes are represented by adjacency lists."""
    start = {0: [1], 1: [0]}
    cur = {canon(start): start}
    for i in range(2, n):
        nxt = {}
        for adj in cur.values():
            for u in adj:
                for v in adj[u]:
                    if u < v:
                        b = {x: list(y) for x, y in adj.items()}
                        p, leaf = max(b) + 1, max(b) + 2
                        b[u][b[u].index(v)] = p
                        b[v][b[v].index(u)] = p
                        b[p] = [u, v, leaf]
                        b[leaf] = [p]
                        nxt.setdefault(canon(b), b)
        cur = nxt
    return [cur[c] for c in sorted(cur)]


def rooted(adj, v, par):
    kids = [rooted(adj, w, v) for w in adj[v] if w != par]
    return "(" + "".join(sorted(kids)) + ")"


def canon(adj):
    return min(rooted(adj, v, None) for v in adj if len(adj[v]) == 1)


def side(adj, v, par):
    out, stack = [], [(v, par)]
    while stack:
        x, p = stack.pop()
        if len(adj[x]) == 1:
            out.append(x)
        stack += [(w, x) for w in adj[x] if w != p]
    return out


def iso(adj, v, pv, w, pw):
    """Leaf bijection from the subtree at v (away from pv) to the one at w, or None."""
    if rooted(adj, v, pv) != rooted(adj, w, pw):
        return None
    if len(adj[v]) == 1:
        return {v: w}
    a, b = [x for x in adj[v] if x != pv]
    c, d = [x for x in adj[w] if x != pw]
    if rooted(adj, a, v) != rooted(adj, c, w):
        c, d = d, c
    m = iso(adj, a, v, c, w)
    m.update(iso(adj, b, v, d, w))
    return m


def swaps(adj):
    """Automorphisms swapping two disjoint isomorphic parts hanging off a vertex or an edge."""
    leaves = [v for v in adj if len(adj[v]) == 1]
    out = []
    for v in adj:
        if len(adj[v]) == 3:
            for a, b in combinations(adj[v], 2):
                m = iso(adj, a, v, b, v)
                if m:
                    out.append(m)
        for w in adj[v]:
            if v < w and len(adj[v]) == len(adj[w]) == 3:
                m = iso(adj, v, w, w, v)
                if m:
                    out.append(m)
    res = []
    for m in out:
        g = {x: x for x in leaves}
        for x, y in m.items():
            g[x], g[y] = y, x
        res.append(g)
    return res


def encode(adj, order):
    """Insertion digits of the tree when the leaves are inserted in the given order (order[0] is the root)."""
    n = len(order)
    par, kids = {}, {}
    stack = [(adj[order[0]][0], order[0])]
    while stack:
        v, p = stack.pop()
        par[v] = p
        kids[v] = [w for w in adj[v] if w != p]
        stack += [(w, v) for w in kids[v]]
    name, sib = {order[i]: i for i in range(1, n)}, [None] * n
    for i in range(n - 1, 1, -1):
        leaf = order[i]
        p = par[leaf]
        c = [w for w in kids[p] if w != leaf][0]
        name[p] = n + i
        sib[i] = c
        g = par[p]
        par[c] = g
        if g in kids:
            kids[g][kids[g].index(p)] = c
    digits = []
    for i in range(2, n):
        x = name[sib[i]]
        digits.append(x - 1 if x < n else (i - 1) + (x - n - 2))
    return digits


def jobs(n, r):
    for adj in shapes(n):
        leaves = sorted(v for v in adj if len(adj[v]) == 1)
        sw = swaps(adj)
        best = None
        for last in combinations(leaves, r):
            s = set(last)
            good = [g for g in sw if {g[x] for x in s} == s and any(g[x] != x for x in leaves if x not in s)]
            if best is None or len(good) > len(best[1]):
                best = (last, good)
        last, good = best
        order = [x for x in leaves if x not in last] + list(last)
        pos = {x: i for i, x in enumerate(order)}
        gens = [[pos[g[x]] for x in order] for g in good]
        yield encode(adj, order), gens


if __name__ == "__main__":
    n, r = int(sys.argv[1]), int(sys.argv[2])
    for d, gens in jobs(n, r):
        print(" ".join(map(str, d)), "|", " ; ".join(" ".join(map(str, g)) for g in gens))
