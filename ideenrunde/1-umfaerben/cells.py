"""Exact recount of the cell counterexample: Fitch on all colourings, and max number of edge disjoint paths (Menger)."""
import numpy as np
from lib import *
from test2 import table, checks


def expand(t, sizes, root):
    """Replace block b by a caterpillar of its size; last block goes to the root side."""
    lab, c = {}, 0
    for b, a in enumerate(sizes):
        lab[b] = list(range(c, c + a)); c += a
    cat = lambda l: l[0] if len(l) == 1 else (cat(l[:-1]), l[-1])
    go = lambda u: cat(lab[u]) if isinstance(u, int) else (go(u[0]), go(u[1]))
    u, last = go(t), lab[root]
    for i in last[:-1]:
        u = (u, i)
    return u, c


def menger(t, n, x):
    """Max number of edge disjoint paths between colour classes, by unit capacity augmentation."""
    adj, cnt = {}, [n]
    def go(u):
        if isinstance(u, int): return u
        v = cnt[0]; cnt[0] += 1
        for c in u:
            w = go(c); adj.setdefault(v, {})[w] = 1; adj.setdefault(w, {})[v] = 1
        return v
    r = go(t); adj.setdefault(r, {})[n - 1] = 1; adj.setdefault(n - 1, {})[r] = 1
    src = [i for i in range(n) if x >> i & 1]; snk = {i for i in range(n) if not x >> i & 1}
    f = 0
    while True:
        par = {i: None for i in src}; q = list(src); hit = None
        for v in q:
            if v in snk: hit = v; break
            for w, c in adj[v].items():
                if c and w not in par: par[w] = v; q.append(w)
        if hit is None: return f
        while par[hit] is not None:
            p = par[hit]; adj[p][hit] -= 1; adj[hit][p] += 1; hit = p
        f += 1


if __name__ == '__main__':
    T, n = expand((0, (((1, 3), 4), 2)), [2] * 6, 5)
    S, _ = expand(((((0, 1), 2), 4), 3), [2] * 6, 5)
    t, s = Tree(T, n).len, Tree(S, n).len
    N = table(t, s, n); k = 3
    print('T', T, 'S', S, 'n', n, 'k', k, 'D/diag/cell/tail', checks(N, k))
    print('row t=3, s=0..7:', N[3, :8], ' row t=2:', N[2, :8], ' row t=1:', N[1, :8])
    assert all(menger(T, n, x) == t[x] and menger(S, n, x) == s[x] for x in range(1 << (n - 1)))
    print('Menger agrees on all', 1 << (n - 1), 'colourings')
