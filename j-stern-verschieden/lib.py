# Copy of ../kirsche-von-s/lib.py (Pull Request 155), unchanged except this line.
"""Small exact helpers (Python, numpy, integers). Independent of the C++ code in ../jede-kirsche.
Trees: nested tuples of leaf labels 0..n-1 (unrooted, given rooted at any point). Characters: all 2^n colourings,
x_i = bit i of the index. l(x, T) by Fitch, vectorised over all colourings."""
import itertools, random
import numpy as np

def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])

def fitch_all(t, n, fixed=None):
    """Return array L[x] = parsimony length of colouring x (0..2^n-1) on tree t (rooted binary nested tuple;
    a root of degree 2 is fine: Fitch on the rooted tree = unrooted length)."""
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    def rec(v):
        if isinstance(v, int):
            b = (idx >> v) & 1
            return (1 << b).astype(np.int8), np.zeros(N, dtype=np.int16)
        a, ca = rec(v[0]); b, cb = rec(v[1])
        i = a & b
        u = a | b
        st = np.where(i != 0, i, u).astype(np.int8)
        return st, ca + cb + (i == 0)
    return rec(t)[1].astype(np.int64)

def delta_poly(T, S, n):
    t = fitch_all(T, n); s = fitch_all(S, n)
    d = np.zeros(n + 1, dtype=object)
    for k in range(n + 1):
        m = t == k
        d[k] = int((s[m] - k).sum())
    return d

def remove(t, X):
    if isinstance(t, int):
        return None if t in X else t
    a, b = remove(t[0], X), remove(t[1], X)
    if a is None: return b
    if b is None: return a
    return (a, b)

def relabel(t, mp):
    return mp[t] if isinstance(t, int) else (relabel(t[0], mp), relabel(t[1], mp))

def compact(t):
    """relabel leaves to 0..m-1 keeping order"""
    L = sorted(leaves(t)); mp = {v: i for i, v in enumerate(L)}
    return relabel(t, mp), mp

def splits(t, n):
    full = (1 << n) - 1
    out = set()
    def rec(v):
        if isinstance(v, int):
            m = 1 << v
        else:
            m = rec(v[0]) | rec(v[1])
        c = min(m, full ^ m)
        if bin(c).count('1') >= 2: out.add(c)
        return m
    rec(t)
    return frozenset(out)

def cherries(t, n):
    """unordered leaf pairs {i,j} that are cherries of the unrooted tree"""
    sp = splits(t, n)
    out = []
    for c in sp:
        for m in (c, ((1 << n) - 1) ^ c):
            if bin(m).count('1') == 2:
                out.append(tuple(i for i in range(n) if m >> i & 1))
    return sorted(set(out))

def same(T, S, n):
    return splits(T, n) == splits(S, n)

def random_tree(n, rng):
    t = (0, 1)
    for l in range(2, n):
        # insert leaf l on a random edge (as nested tuple): pick random subtree and replace by (sub, l)
        subs = []
        def coll(v, path):
            subs.append(path)
            if not isinstance(v, int):
                coll(v[0], path + (0,)); coll(v[1], path + (1,))
        coll(t, ())
        p = rng.choice(subs)
        def rep(v, path):
            if not path: return (v, l)
            return (rep(v[0], path[1:]), v[1]) if path[0] == 0 else (v[0], rep(v[1], path[1:]))
        t = rep(t, p)
    return t

def all_trees(n):
    """all unrooted binary trees on 0..n-1 (as nested tuples), (2n-5)!! of them"""
    res = [(0, (1, 2))]
    for l in range(3, n):
        new = []
        for t in res:
            def coll(v, path, acc):
                acc.append(path)
                if not isinstance(v, int):
                    coll(v[0], path + (0,), acc); coll(v[1], path + (1,), acc)
            acc = []
            coll(t, (), acc)
            for p in acc:
                if p == (): continue  # root edge of (0, rest) counted via the child edge
                def rep(v, path):
                    if not path: return (v, l)
                    return (rep(v[0], path[1:]), v[1]) if path[0] == 0 else (v[0], rep(v[1], path[1:]))
                new.append(rep(t, p))
        seen = {}
        for t in new:
            seen.setdefault(splits(t, l + 1), t)
        res = list(seen.values())
    return res

def a_coef(G, k, a):
    """[z^k] (1+2z)^a G(z), exact"""
    from math import comb
    return sum(comb(a, i) * 2 ** i * G[k - i] for i in range(0, k + 1) if 0 <= k - i < len(G))
