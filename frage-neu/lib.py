"""Small helpers, independent of the C++ code. Trees: nested tuples rooted at leaf 0; tree = child below leaf 0."""
import numpy as np, itertools, random
def inserts(t, l):
    yield (t, l)
    if isinstance(t, tuple):
        for a in inserts(t[0], l): yield (a, t[1])
        for b in inserts(t[1], l): yield (t[0], b)
def all_trees(n):
    ts = [1]
    for l in range(2, n): ts = [s for t in ts for s in inserts(t, l)]
    return ts
def leaves(t): return leaves(t[0]) + leaves(t[1]) if isinstance(t, tuple) else [t]
def canon(t):
    if not isinstance(t, tuple): return t
    a, b = canon(t[0]), canon(t[1])
    return (a, b) if min(leaves(a)) < min(leaves(b)) else (b, a)
def colour(n, r=2):
    """all colourings with leaf 0 = colour 0, as bit sets"""
    m = r ** (n - 1); x = np.arange(m); c = [np.ones(m, np.int64)]
    for i in range(1, n): c.append(1 << (x // r ** (i - 1) % r)); 
    return c
def fitch(t, c, masks=False):
    """length for every colouring; optionally the list of conflict arrays (one per inner vertex, last = root leaf)"""
    conf = []
    def f(v):
        if not isinstance(v, tuple): return c[v]
        a, b = f(v[0]), f(v[1]); i = a & b; q = i == 0; conf.append(q); return np.where(q, a | b, i)
    s = f(t); conf.append((s & c[0]) == 0)
    return conf if masks else sum(q.astype(np.int64) for q in conf)
def shape(t, n):
    """unrooted shape key"""
    adj = {}; cnt = [n]
    def e(a, b): adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    def g(v):
        if not isinstance(v, tuple): return v
        k = cnt[0]; cnt[0] += 1; e(k, g(v[0])); e(k, g(v[1])); return k
    e(0, g(t))
    def f(v, p):
        s = sorted(f(w, v) for w in adj[v] if w != p); return '(' + ''.join(s) + ')' if s else 'x'
    return min(f(v, -1) for v in range(n, cnt[0]))
def shapes(n, ts=None):
    d = {}
    for t in (ts or all_trees(n)): d.setdefault(shape(t, n), t)
    return list(d.values())
def randtree(n, rng):
    t = 1
    for l in range(2, n): t = rng.choice(list(inserts(t, l)))
    return t
