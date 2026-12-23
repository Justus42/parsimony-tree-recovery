"""Cross-check of the bookkeeping behind check_cert.cpp on real tree pairs (numpy only, no code shared).

usage: selftest.py SHAPES CERT [PAIRS] [SEED]
For random pairs (T, S), S near T or far away, all characters are scored directly and
  cost_T(actual s) + cost_S(actual t) = Q * sum_{t=k} (s-k) - eps * #{t < k <= s}
is checked exactly, together with 1 <= s, t <= w and steps <= 1.  Every second pair has shapes covered by the certificate;
then each of the two costs must respect its proven lower bound."""
import random, sys
import numpy as np

def cert(fn):
    p, q, r = {}, {}, {}
    for z in open(fn):
        a = z.split()
        if a[0] == 'g': g = [0] + list(map(int, a[1:]))
        elif a[0] == 'p': p[tuple(map(int, a[1:4]))] = int(a[4])
        elif a[0] == 'q': q[tuple(map(int, a[1:5]))] = int(a[5])
        elif a[0] == 'r': r[tuple(map(int, a[1:5]))] = int(a[5])
        elif a[0] in 'TS': globals()['idx' + a[0]] = list(map(int, a[1:]))
        else: n, k, Q, eps = map(int, a)
    return n, k, Q, eps, g, p, q, r

def score(tree, n):
    x = np.arange(1 << n)
    def rec(u):
        if isinstance(u, int): return 1 + (x >> u & 1), 0
        (a, c), (b, d) = rec(u[0]), rec(u[1]); m = a & b
        return np.where(m == 0, 3, m), c + d + (m == 0)
    return rec(tree)[1]

def regraft(tree):
    """move a random subtree"""
    def subs(u): return [u] + (subs(u[0]) + subs(u[1]) if not isinstance(u, int) else [])
    def cut(u, v):
        if isinstance(u, int): return u
        for i in (0, 1):
            if u[i] is v: return u[1 - i]
        return (cut(u[0], v), cut(u[1], v))
    v = random.choice([s for s in subs(tree) if s is not tree]); rest = cut(tree, v)
    if isinstance(rest, int): return tree
    e = random.choice(subs(rest))
    def ins(u):
        if u is e: return (u, v)
        return u if isinstance(u, int) else (ins(u[0]), ins(u[1]))
    return ins(rest)

def relabel(u, p): return p[u] if isinstance(u, int) else (relabel(u[0], p), relabel(u[1], p))

shapes = [eval(z) for z in open(sys.argv[1])]
n, k, Q, eps, g, phi, th, eta = cert(sys.argv[2])
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1); L = n // 2; N = 1 << n; x = np.arange(N)
pc = np.array([bin(v).count('1') for v in range(N)]); w = np.minimum(pc, n - pc)
P = np.zeros((L + 1,) * 3, dtype=np.int64); H = np.zeros((L + 1,) * 3 + (3,), dtype=np.int64)
for c, v in phi.items(): P[c] = v
for (a, b, c, d), v in th.items(): H[a, b, c, d + 1] = v
E = np.zeros((L + 1,) * 3 + (5,), dtype=np.int64)
for (a, b, c, d), v in eta.items(): E[a, b, c, d + 2] = v
G = np.array(g, dtype=np.int64); inner = w > 0; least = None
for it in range(int(sys.argv[3]) if len(sys.argv) > 3 else 20):
    T = shapes[random.choice(idxT)]
    if it % 2: S = relabel(shapes[random.choice(idxS)], random.sample(range(n), n))
    else:
        S = T
        for _ in range(random.randint(1, 4)): S = regraft(S)
    t, s = score(T, n), score(S, n)
    assert (t[inner] >= 1).all() and (t <= w).all() and (s[inner] >= 1).all() and (s <= w).all()
    assert (np.bincount(t, minlength=L + 1) == np.bincount(s, minlength=L + 1)).all()
    theta = 0
    for i in range(n):
        y = x ^ (1 << i); assert abs(s[y] - s).max() <= 1
        m = inner & inner[y]; theta += int(H[t[m], s[y][m], w[m], (w[y] - w)[m] + 1].sum())
    if eta:
        for i in range(n):
            for j in range(i):
                y = x ^ (1 << i) ^ (1 << j); m = inner & inner[y]
                theta += int(E[t[m], s[y][m], w[m], (w[y] - w)[m] + 2].sum())
    a = int(P[t[inner], s[inner], w[inner]].sum()) + theta
    ob = int(((s - k) * (t == k)).sum()); c = int(((t < k) & (s >= k)).sum())
    b = Q * ob + int((G[t[inner]] - G[s[inner]]).sum()) - eps * c - int(P[t[inner], s[inner], w[inner]].sum()) - theta
    assert a + b == Q * ob - eps * c
    if it % 2: assert min(a, b) > -eps * 2          # both shapes are covered by the certificate; full cube = twice the half cube
    if (t != s).any(): least = (ob, c) if least is None else min(least, (ob, c)); assert ob > 0
    print(it, 'sum(s-k) =', ob, ' cost_T/Q = %.3f' % (a / Q), ' cost_S/Q = %.3f' % (b / Q), flush=True) if it < 6 else None
print('ok, smallest sum(s-k) and c:', least)
