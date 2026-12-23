"""Exact check of the certificates in pseudo/: no table with statistics over distances 0 and 1 exists for the shape against itself.

usage: check_pseudo.py FILE...        exit code 0 iff every file is accepted

A file holds a tree with leaves 0..n-1, k, a denominator den, and weights: "s u X V" says that sigma(x) = t(x) + 1 with
probability V / den for the character X (bit i = colour of leaf i; swapping the two colours changes nothing) and all its images under the
symmetries of the tree; "s d" is t(x) - 1.  "t u", "t d" is the same for tau against s.  T = S = the tree, so s = t.
Everything is recomputed on all 2^(n-1) - 1 characters with integers (weights are Python integers of any size)."""
import sys
import numpy as np


def fitch(tree, n):
    x = np.arange(1 << (n - 1), dtype=np.int64)
    def rec(u):
        if isinstance(u, int): return ((x >> u & 1) + 1).astype(np.int8), np.zeros(len(x), np.int8)
        if len(u) == 3: return rec(((u[0], u[1]), u[2]))              # unrooted tree given at an inner node
        (a, c), (b, d) = rec(u[0]), rec(u[1]); m = a & b
        return np.where(m == 0, a | b, m), c + d + (m == 0)
    return rec(tree)[1]


def leaves(u): return [u] if isinstance(u, int) else [i for v in u for i in leaves(v)]


def shape(u): return 'x' if isinstance(u, int) else '(' + ''.join(sorted(map(shape, u))) + ')'


def aligned(u): return [u] if isinstance(u, int) else [i for v in sorted(u, key=shape) for i in aligned(v)]


def swaps(u):
    if isinstance(u, int): return []
    out = [g for v in u for g in swaps(v)]
    return out + [list(zip(aligned(a), aligned(b))) for i, a in enumerate(u) for b in u[:i] if shape(a) == shape(b)]


def check(fn):
    f = open(fn).read().split('\n'); n, k, den = map(int, f[0].split()); tree = eval(f[1], {'__builtins__': {}})
    assert sorted(leaves(tree)) == list(range(n))
    H = 1 << (n - 1); full = 2 * H - 1; x = np.arange(H, dtype=np.int64); half = lambda y: np.where(y & H, full ^ y, y)
    t = fitch(tree, n); w = np.zeros(H, np.int8)
    for i in range(n): w += (x >> i & 1).astype(np.int8)
    w = np.minimum(w, n - w); L = n // 2 + 2
    gens = []
    for g in swaps(tree):
        def act(y, g=g):
            y = y.copy()
            for a, b in g: d = (y >> a ^ y >> b) & 1; y ^= d << a | d << b
            return half(y)
        assert (t[act(x)] == t).all(); gens.append(act)
    val = [0]; idx = {(a, b): np.zeros(H, np.int32) for a in 'st' for b in 'ud'}      # index into val, 0 = weight zero
    for line in f[2:]:
        if not line: continue
        a, b, X, V = line.split(); X, V = int(half(np.int64(int(X)))), int(V); assert 0 < X < H and V > 0
        orb = new = np.array([X])
        while len(new):
            im = np.unique(np.concatenate([g(new) for g in gens])) if gens else new
            new = np.setdiff1d(im, orb); orb = np.union1d(orb, new)
        assert (idx[a, b][orb] == 0).all(); val.append(V); idx[a, b][orb] = len(val) - 1
    order = sorted(set(val)); rank = {v: i for i, v in enumerate(order)}; r = np.array([rank[v] for v in val])
    idx = {c: r[v].astype(np.int32) for c, v in idx.items()}; K = len(order)          # now ordered like the weights
    c0 = np.arange(H) > 0; stat = {}
    def add(sign, D, a, b, wx, wy, v, m):
        """statistic (D, a, b, wx, wy), counted with the weights order[v] over the places m"""
        key = np.full(m.sum(), D, np.int64)
        for z in (a, b, wx, wy): z = z[m].astype(np.int64); assert ((z >= 0) & (z < L)).all(); key = key * L + z
        q, cnt = np.unique(key * K + v[m], return_counts=True)
        for z, c in zip(q.tolist(), cnt.tolist()): stat[z // K] = stat.get(z // K, 0) + sign * c * order[z % K]
    for a in 'st':
        u, d = idx[a, 'u'], idx[a, 'd']; assert order[u.max()] + order[d.max()] <= den
        assert (u[(t >= w) & c0] == 0).all() and (d[(t <= 1) & c0] == 0).all() and u[0] == d[0] == 0
    for i in range(-1, n):
        y = x if i < 0 else half(x ^ (1 << i)); ok = c0 & (y > 0); D = int(i >= 0); ty, wy = t[y], w[y]
        if i >= 0:
            assert (np.abs(ty - t)[ok] <= 1).all()
            for a in 'st':
                u, d = idx[a, 'u'], idx[a, 'd']
                assert (u <= u[y])[ok & (ty == t - 1)].all() and (d <= d[y])[ok & (ty == t + 1)].all()
        # y carries the changed value, x the true one; first level is t or tau, second is s or sigma
        for a in 'st':
            for b, e in (('u', 1), ('d', -1)):
                v = idx[a, b][y]; m = ok & (v > 0)
                for lev, sg in ((ty + e, 1), (ty, -1)):
                    if a == 's': add(sg, D, t, lev, w, wy, v, m)
                    else: add(-sg, D, lev, t, wy, w, v, m)
    assert all(v == 0 for v in stat.values()), 'statistics differ'
    tot = lambda a, m: sum(int(c) * order[j] for j, c in enumerate(np.bincount(a[m & c0], minlength=K)))
    E = tot(idx['s', 'u'], t == k) - tot(idx['s', 'd'], t == k); c = tot(idx['s', 'u'], t == k - 1)
    good = E <= 0 and c >= den
    print('%s: n = %d, k = %d, characters %d, statistics compared %d, E/c = %.6f, c = %.4f: %s' % (fn, n, k, H - 1, len(stat), E / c, c / den, 'NO TABLE EXISTS' if good else 'not conclusive'), flush=True)
    return good


if __name__ == '__main__': sys.exit(0 if all([check(f) for f in sys.argv[1:]]) else 1)
