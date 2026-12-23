"""Where the conjecture fails: for every shape T look at all S that arise by regrafting one subtree and have the same shape.
usage: counterexamples.py N K SHAPES      prints the smallest sum_{t=k} (s-k) over all 2^n characters and one S attaining it"""
import sys
import numpy as np

def score(tree, n):
    x = np.arange(1 << (n - 1))
    def rec(u):
        if isinstance(u, int): return 1 + (x >> u & 1), 0
        (a, c), (b, d) = rec(u[0]), rec(u[1]); m = a & b
        return np.where(m == 0, 3, m), c + d + (m == 0)
    return rec(tree)[1]

def splits(tree, n):
    out = set()
    def rec(u):
        if isinstance(u, int): return 1 << u
        m = rec(u[0]) | rec(u[1]); out.add(min(m, (1 << n) - 1 - m)); return m
    rec(tree); return frozenset(m for m in out if 2 <= bin(m).count('1') <= n - 2)

def shape(tree, n):
    """canonical text of the unrooted shape: smallest rooting at a leaf"""
    def txt(u): return 'x' if isinstance(u, int) else '(' + ''.join(sorted(map(txt, u))) + ')'
    def root(u, up):                    # all rootings at leaves; up = text of the rest
        if isinstance(u, int): return [up]
        a, b = txt(u[0]), txt(u[1])
        return root(u[0], '(' + ''.join(sorted((b, up))) + ')') + root(u[1], '(' + ''.join(sorted((a, up))) + ')')
    return min(root(tree[0], txt(tree[1])) + root(tree[1], txt(tree[0])))

def regrafts(tree):
    def subs(u): return [u] + (subs(u[0]) + subs(u[1]) if not isinstance(u, int) else [])
    def cut(u, v):
        if isinstance(u, int): return u
        for i in (0, 1):
            if u[i] is v or u[i] == v: return u[1 - i]
        return cut(u[0], v), cut(u[1], v)
    def ins(u, e, v): return (u, v) if u == e else u if isinstance(u, int) else (ins(u[0], e, v), ins(u[1], e, v))
    for v in subs(tree)[1:]:
        rest = cut(tree, v)
        if not isinstance(rest, int):
            for e in subs(rest): yield ins(rest, e, v)

n, k = int(sys.argv[1]), int(sys.argv[2])
for i, l in enumerate(open(sys.argv[3])):
    T = eval(l); t = score(T, n); own, me = splits(T, n), shape(T, n); A = np.nonzero(t == k)[0]; best = None; seen = {own}
    for S in regrafts(T):
        z = splits(S, n)
        if z in seen or shape(S, n) != me: continue
        seen.add(z); e = 2 * int((score(S, n)[A] - k).sum())
        if best is None or e < best[0]: best = (e, S)
    print('shape', i, T, ' smallest sum' , *(best or ('-', '')), ' <-- conjecture fails' if best and best[0] <= 0 else '')
