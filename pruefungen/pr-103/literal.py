"""Theorem F word for word on real trees: random tree T, random path W, random set K of inner edges of types (i)-(iii), no
vertex of W taken twice, random exchange at every edge of K.  Everything is done on the graph, all 2^(n-1) characters counted.
usage: literal.py PAIRS [outside]
"outside": only the edges of K must be disjoint, a vertex of W may be taken twice (an exchange at an edge of W and one of type
(iii) beside the same vertex).  This is NOT covered by theorem F; only pairs that break its condition are counted."""
import random, sys
from collections import Counter
from multiprocessing import Pool
import numpy as np
from core import *


def rtree(n, rnd, cat):
    """unrooted binary tree as adjacency lists, leaves 0..n-1; cat: prefer long paths"""
    adj = {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}; nx = n + 1
    for v in range(3, n):
        E = [(a, b) for a in adj for b in adj[a] if a < b]
        if rnd.random() < cat:
            E = [(a, b) for a, b in E if a in (0, v - 1) or b in (0, v - 1)] or E
        a, b = rnd.choice(E); m = nx; nx += 1
        adj[a][adj[a].index(b)] = m; adj[b][adj[b].index(a)] = m
        adj[m] = [a, b, v]; adj[v] = [m]
    return adj


def path(adj, s, t):
    st = [(s, [s])]
    while st:
        v, p = st.pop()
        if v == t: return p
        st += [(w, p + [w]) for w in adj[v] if len(p) < 2 or w != p[-2]]


def exchange(adj, e, rnd):
    a, b = e
    x = rnd.choice([v for v in adj[a] if v != b]); y = rnd.choice([v for v in adj[b] if v != a])
    adj[a][adj[a].index(x)] = y; adj[b][adj[b].index(y)] = x
    adj[x][adj[x].index(a)] = b; adj[y][adj[y].index(b)] = a


def length(adj, chars):
    """Fitch, rooted at leaf 0, all characters at once"""
    cost = np.zeros(chars.shape[1], dtype=np.int64)

    def go(v, p):
        if len(adj[v]) == 1: return chars[v]
        x, y = [go(w, v) for w in adj[v] if w != p]
        i = x & y; z = i == 0; cost[z] += 1
        return np.where(z, x | y, i)
    r = go(adj[0][0], 0); cost[(r & chars[0]) == 0] += 1
    return cost


def one(a):
    seed, out = a; rnd = random.Random(seed); n = rnd.choice((6, 7, 8, 9, 9, 10, 10, 11, 12, 13))
    T = rtree(n, rnd, rnd.choice((0, .5, .9))); leaf = [v for v in T if len(T[v]) == 1]
    W = max((path(T, *rnd.sample(leaf, 2)) for _ in range(rnd.choice((1, 6)))), key=len); on = set(W)
    cand = []
    for a in T:
        for b in T[a]:
            if a < b and len(T[a]) == 3 == len(T[b]):
                k = (a in on) + (b in on)
                if k == 2: cand.append(((a, b), 'i', (a, b)))
                elif k == 1: cand.append(((a, b), 'ii', (a if a in on else b,)))
                else:
                    o = [w for v in (a, b) for w in T[v] if w in on]
                    if o: cand.append(((a, b), 'iii', tuple(o)))
    rnd.shuffle(cand); K, occ, twice = [], set(), False; p = rnd.choice((.6, 1, 1))
    for e, t, o in cand:
        if not (any(set(e) & set(x[0]) for x in K) if out else occ & set(o)) and rnd.random() < p:
            twice |= bool(occ & set(o)); K.append((e, t, sorted(W.index(v) for v in o))); occ |= set(o)
    if not K or (out and not twice): return None
    S = {v: list(x) for v, x in T.items()}; order = K[:]; rnd.shuffle(order)
    for e, _, _ in order: exchange(S, e, rnd)
    ch = np.array([[1 + ((i >> (v - 1)) & 1) if v else 1 for i in range(2 ** (n - 1))] for v in range(n)])
    t, s = length(T, ch), length(S, ch)
    H = [2 * int(x) for x in np.bincount(t, weights=(s - t), minlength=n)]
    q, r = divmod(fmpz_poly(H), fmpz_poly([0, 2, -2])); assert not r
    c = wcoef(inz(q, 8 - n), 60)
    occs = sorted(o for _, _, o in K); adjc = sum(x[-1] + 1 == y[0] for x, y in zip(occs, occs[1:]))
    viol = any(H[k] <= 0 for k in range(1, (n - 3) // 3 + 1))
    k = (n - 2) // 3
    return len(K), adjc, viol, not q, min(c) <= 0, Counter(t for _, t, _ in K), n % 3 == 2, n % 3 == 2 and H[k] <= 0, sum(x for x in H)


if __name__ == '__main__':
    with Pool(4) as p: R = [x for x in p.map(one, [(i, len(sys.argv) > 2) for i in range(int(sys.argv[1]))], chunksize=50) if x]
    ty = sum((x[5] for x in R), Counter())
    print('pairs', len(R), '| number of exchanges', dict(sorted(Counter(x[0] for x in R).items())), '| types', dict(ty))
    print('with at least two exchanges directly side by side', sum(x[1] > 0 for x in R), ', with three or more in a row or two such places', sum(x[1] > 1 for x in R))
    print('T = S', sum(x[3] for x in R), '| conjecture violated', sum(x[2] for x in R), '| P+ violated (60 coefficients)', sum(x[4] for x in R),
          'of these with one exchange', sum(x[4] and x[0] == 1 for x in R))
    print('control n = 3k+2: not positive %d of %d' % (sum(x[7] for x in R), sum(x[6] for x in R)))
