"""Two-character obstruction WITH leaf pairs (eta), for a tree shape T against itself.

sigma = tau = t, except sigma(x0) = k (x0 has t = k-1) and sigma(x1) = k-1 (x1 has t = k).
If the pair statistics of (t, sigma) and (sigma, t) agree at distance 0, 1 (theta) and 2 (eta), binned by
(w(x), w(y) - w(x)), then E = -1 and c = 1, so by Lemma 3 of ../BERICHT.md there is no table (g, phi, theta, eta, eps)
for T against itself, for no eps > 0.

Conditions used for the fast search (derived in README.md, section 2):
  x0: t = k-1, every single flip gives t >= k-1 (local minimum), w(x0) >= k
  x1: t = k,   every single flip gives t <= k   (local maximum), w(x1) = w(x0)
  for every distance d in {1, 2} and every change dw != 0 of w: the same number of neighbours with each value of t
  for dw = 0: the same number of neighbours with each value of t outside {k-1, k}
  x0 and x1 at distance >= 3.
Every hit is re-checked by verify() with an independent recursive Fitch and the definition of the pair statistics.

usage: python3 two_char_eta.py k tree [tree ...]      tree as nested tuple with leaves 0..n-1, or 'rand:n:seed'
"""
import sys, itertools, random
from collections import Counter
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else [v for c in t for v in leaves(c)]


def score_all(tree, n):
    """t(x) for all x in [0, 2^(n-1)) (leaf n-1 has colour 0), Fitch with bit sets."""
    x = np.arange(1 << (n - 1), dtype=np.int64)

    def rec(u):
        if isinstance(u, int):
            return ((x >> u & 1) + 1).astype(np.int8), np.zeros(len(x), np.int8)
        (a, c), (b, d) = rec(u[0]), rec(u[1])
        m = a & b
        z = m == 0
        m[z] = (a | b)[z]
        return m, c + d + z.astype(np.int8)

    if not isinstance(tree, int) and len(tree) == 3:
        tree = ((tree[0], tree[1]), tree[2])
    return rec(tree)[1]


def popcount(a):
    a = a.copy()
    c = np.zeros(len(a), np.int64)
    while a.any():
        c += a & 1
        a >>= 1
    return c


def search(tree, k, maxhits=3, rad=2):
    n = len(leaves(tree))
    H = 1 << (n - 1)
    full = (1 << n) - 1
    t = score_all(tree, n).astype(np.int64)
    x = np.arange(H, dtype=np.int64)
    p = popcount(x)
    w = np.minimum(p, n - p)
    t[0] = 0
    norm = lambda y: np.where(y & H, full ^ y, y)
    singles = [1 << i for i in range(n)]
    pairs = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(n), 2)]
    # local minima at k-1 and local maxima at k
    lo = (t == k - 1) & (w >= max(k, 3))
    hi = (t == k) & (w >= max(k, 3))
    for m in singles:
        ty = t[norm(x ^ m)]
        lo &= ty >= k - 1
        hi &= ty <= k
    c0, c1 = np.nonzero(lo)[0], np.nonzero(hi)[0]
    if len(c0) == 0 or len(c1) == 0:
        return n, len(c0), len(c1), []
    C = np.concatenate([c0, c1])
    NB = 2 * 5 * 7                                    # d in {1,2}, dw in -2..2, v-k in -3..3
    sig = np.zeros(len(C) * NB, np.int32)
    row = np.arange(len(C)) * NB
    for d, masks in ((1, singles), (2, pairs)):
        if d > rad:
            continue
        for m in masks:
            y = norm(C ^ m)
            v = t[y]
            dw = w[y] - w[C]
            b = ((d - 1) * 5 + dw + 2) * 7 + (v - k + 3)
            np.add.at(sig, row + b, 1)
    sig = sig.reshape(len(C), NB)
    for d in (1, 2):
        for v in (k - 1, k):
            sig[:, ((d - 1) * 5 + 2) * 7 + (v - k + 3)] = 0          # dw = 0: k-1 and k may trade
    sig = np.column_stack([w[C], sig])
    key = {}
    for i in range(len(c0)):
        key.setdefault(sig[i].tobytes(), []).append(int(C[i]))
    hits = []
    for i in range(len(c0), len(C)):
        L = key.get(sig[i].tobytes())
        if not L:
            continue
        a = int(C[i])
        for b0 in L:
            dist = bin(a ^ b0).count('1')
            dist = min(dist, n - dist)
            if dist >= rad + 1:
                hits.append((b0, a))
                break
        if len(hits) >= maxhits:
            break
    return n, len(c0), len(c1), hits


# ---------------- independent check ----------------
def fitch(tree, col):
    """col: dict leaf -> 0/1. Plain recursive Fitch, returns (set, changes)."""
    if isinstance(tree, int):
        return {col[tree]}, 0
    parts = [fitch(c, col) for c in tree]
    S, c = parts[0]
    for S2, c2 in parts[1:]:
        I = S & S2
        if I:
            S = I
        else:
            S = S | S2
            c += 1
        c += c2
    return S, c


def verify(tree, k, x0, x1, rad=2):
    n = len(leaves(tree))
    lv = leaves(tree)
    tt = tree if (isinstance(tree, int) or len(tree) == 2) else ((tree[0], tree[1]), tree[2])

    def canon(bits):
        bits = tuple(bits)
        return bits if bits[n - 1] == 0 else tuple(1 - b for b in bits)

    def l(bits):
        if len(set(bits)) == 1:
            return 0
        return fitch(tt, {i: bits[i] for i in lv})[1]

    def W(bits):
        s = sum(bits)
        return min(s, n - s)

    def flip(bits, I):
        b = list(bits)
        for i in I:
            b[i] ^= 1
        return canon(b)

    X0 = canon([(x0 >> i) & 1 for i in range(n)])
    X1 = canon([(x1 >> i) & 1 for i in range(n)])
    assert l(X0) == k - 1 and l(X1) == k
    sigma = {X0: k, X1: k - 1}
    sv = lambda b: sigma.get(b, l(b))
    # admissibility of sigma at x0, x1: 1 <= sigma <= w and steps of at most 1
    for X in (X0, X1):
        assert 1 <= sv(X) <= W(X)
        for i in range(n):
            y = flip(X, [i])
            if len(set(y)) > 1:
                assert abs(sv(X) - sv(y)) <= 1, 'not admissible'
    # pair statistics: only pairs (x, y) with x or y in {x0, x1} change
    N1, N2 = Counter(), Counter()
    rel = []
    for X in (X0, X1):
        rel.append((0, X, X))
        for d in range(1, rad + 1):
            for I in itertools.combinations(range(n), d):
                y = flip(X, I)
                if len(set(y)) > 1:
                    rel.append((d, X, y))
                    rel.append((d, y, X))
    rel = set(rel)
    for d, a, b in rel:
        key = lambda u, v: (d, u, v, W(a), W(b) - W(a))
        N1[key(l(a), sv(b))] += 1
        N1[key(l(a), l(b))] -= 1
        N2[key(sv(a), l(b))] += 1
        N2[key(l(a), l(b))] -= 1
    D = Counter(N1)
    D.subtract(N2)
    ok = all(v == 0 for v in D.values())
    E = sum(sv(X) - k for X in (X0, X1) if l(X) == k)
    c = sum(1 for X in (X0, X1) if l(X) < k <= sv(X))
    return ok, E, c


def rand_tree(n, seed):
    r = random.Random(seed)
    nodes = list(range(n))
    while len(nodes) > 1:
        a, b = r.sample(range(len(nodes)), 2)
        u = (nodes[a], nodes[b])
        nodes = [v for i, v in enumerate(nodes) if i not in (a, b)] + [u]
    return nodes[0]


if __name__ == '__main__':
    k = int(sys.argv[1])
    for arg in sys.argv[2:]:
        if arg.startswith('rand:'):
            _, n, seed = arg.split(':')
            tree = rand_tree(int(n), int(seed))
        else:
            tree = eval(arg)
        n, a, b, hits = search(tree, k)
        line = f'k={k} n={n} tree={tree} lowmin={a} highmax={b} hits={len(hits)}'
        for x0, x1 in hits:
            ok, E, c = verify(tree, k, x0, x1)
            line += f' | x0={x0} x1={x1} verified={ok} E={E} c={c}'
        print(line, flush=True)
