"""Pairs straight from the wording of section 1: random T, swaps at random inner edges, common edges, pieces, H and its
branchings read off the leaf splits, excess over all 2^n characters. No plan, no recursion."""
import random, sys
from fractions import Fraction as Fr
from collections import defaultdict
import numpy as np


def random_tree(n, rng):
    adj, nxt = {0: {n}, 1: {n}, 2: {n}, n: {0, 1, 2}}, n + 1
    for x in range(3, n):
        a, b = rng.choice([(a, b) for a in adj for b in adj[a] if a < b])
        adj[a].remove(b); adj[b].remove(a)
        adj[nxt] = {a, b, x}; adj[a].add(nxt); adj[b].add(nxt); adj[x] = {nxt}
        nxt += 1
    return adj


def swap(adj, a, b, rng):
    adj = {k: set(v) for k, v in adj.items()}
    x, y = rng.choice(sorted(adj[a] - {b})), rng.choice(sorted(adj[b] - {a}))
    adj[a] ^= {x, y}; adj[b] ^= {x, y}
    adj[x] ^= {a, b}; adj[y] ^= {a, b}
    return adj


def splits(adj, n):
    """dict: side without leaf 0 -> edge"""
    out = {}

    def down(v, p):
        s = frozenset([v]) if v < n else frozenset().union(*[down(w, v) for w in adj[v] if w != p])
        out[s] = (p, v)
        return s
    r = next(iter(adj[0]))
    down(r, 0)
    return out


def classify(T, S, n):
    """number of branchings of H, or None if a piece is no swap / has four neighbours in H"""
    sT, sS = splits(T, n), splits(S, n)
    common = [s for s in sT if s in sS]
    piece = {}                                                 # pieces = components of T after cutting the common edges
    cut = {frozenset(sT[s]) for s in common}

    def mark(v, k):
        piece[v] = k
        for w in T[v]:
            if frozenset((v, w)) not in cut and w not in piece:
                mark(w, k)
    for v in T:
        if v >= n and v not in piece:
            mark(v, v)
    legs, nb = defaultdict(int), defaultdict(set)
    for e in cut:
        a, b = e
        for x, y in ((a, b), (b, a)):
            if x >= n:
                legs[piece[x]] += 1
                if y >= n:
                    nb[piece[x]].add(piece[y])
    P = set(piece.values())
    grp = {p for p in P if legs[p] > 3}
    if any(legs[p] > 4 for p in grp) or not grp:
        return None
    H = set(P)                                                 # prune leaves of the tree of pieces that are no groups
    while True:
        drop = [p for p in H if p not in grp and len(nb[p] & H) <= 1]
        if not drop:
            break
        H -= set(drop)
    deg = [len(nb[p] & H) for p in H]
    return None if max(deg) > 3 else sum(d == 3 for d in deg)


def lengths(adj, n, X):
    r = next(iter(adj[0]))
    cost = np.zeros(X.shape[1], int)

    def down(v, p):
        nonlocal cost
        if v < n:
            return 1 + X[v]
        a, b = [down(w, v) for w in adj[v] if w != p]
        c = a & b
        cost += c == 0
        return np.where(c == 0, a | b, c)
    cost += (down(r, 0) & (1 + X[0])) == 0
    return cost


def excess(T, S, n):
    X = (np.arange(2**(n - 1))[None] >> np.arange(n)[:, None]) & 1       # leaf n - 1 fixed, colours can be swapped
    t, s = lengths(T, n, X), lengths(S, n, X)
    h = int((t * (t - s)).sum())
    h2 = int((t * (t - 1) * (t - s)).sum())
    return Fr(h2, 2 * h) - Fr(n - 5, 3)


rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
low, cnt = {}, defaultdict(int)
for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 6000):
    n = rng.randint(9, 13)
    T = S = random_tree(n, rng)
    inner = [(a, b) for a in T for b in T[a] if n <= a < b]
    rng.shuffle(inner)
    used, k = set(), rng.randint(3, 4)
    for a, b in inner:                                         # no two swapped edges touch
        if k and a not in used and b not in used:
            S = swap(S, a, b, rng)
            used |= {a, b}
            k -= 1
    if k:
        continue
    c = classify(T, S, n)
    if c is None:
        cnt["outside"] += 1
        continue
    cnt[c] += 1
    e = excess(T, S, n)
    assert e >= Fr(1, 100)
    if c not in low or e < low[c][0]:
        low[c] = (e, n)
print("pairs by number of branchings:", dict(cnt))
for c in sorted(low):
    print("  %d branchings: smallest e = %.4f at n = %d" % (c, float(low[c][0]), low[c][1]))
