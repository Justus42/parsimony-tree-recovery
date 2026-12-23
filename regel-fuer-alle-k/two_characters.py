"""Shapes for which two characters rule out every table without pairs of leaves (Satz 1 in BEWEIS.md); integers only.

usage: two_characters.py K SHAPES [PROCS]      SHAPES: one tree per line as nested pairs of leaves 0..n-1

x0 has t = k-1 and no neighbour with t = k-2, x1 has t = k and no neighbour with t = k+1, w(x0) = w(x1), and for each
change e = -1, +1 of w both have the same number of neighbours with t = k-1 and that change.  c counts x0 and x1 with
weight 1/2 per orbit member; it is at least 1 as soon as there are two such x0."""
import multiprocessing as mp
import sys
import numpy as np


def fitch(tree, n):
    x = np.arange(1 << (n - 1), dtype=np.int64)
    def rec(u):
        if isinstance(u, int): return ((x >> u & 1) + 1).astype(np.int8), np.zeros(len(x), np.int8)
        (a, c), (b, d) = rec(u[0]), rec(u[1]); m = a & b
        return np.where(m == 0, 3, m).astype(np.int8), (c + d + (m == 0)).astype(np.int8)
    return rec(tree)[1]


def signatures(t, w, n, lev, side):
    """{signature: characters} for level lev without neighbours at lev + side; the signature counts neighbours at level min(lev, lev + 1) = k-1"""
    H = 1 << (n - 1); full = 2 * H - 1; km1 = lev if side < 0 else lev - 1
    p = np.nonzero(t == lev)[0]; p = p[p > 0]; sig = np.zeros((len(p), 2), np.int64); ok = np.ones(len(p), bool)
    for i in range(n):
        y = p ^ (1 << i); y = np.where(y & H, full ^ y, y); ok &= (y == 0) | (t[y] != lev + side); d = w[y].astype(int) - w[p]
        for j, e in enumerate((-1, 1)): sig[:, j] += (y > 0) & (d == e) & (t[y] == km1)
        ok &= (y > 0)
    out = {}
    for q, z in zip(p[ok], sig[ok]): out.setdefault((int(w[q]), int(z[0]), int(z[1])), []).append(int(q))
    return out


def one(a):
    i, line, k = a; tree = eval(line, {'__builtins__': {}}); n = 1 + max(map(int, line.replace('(', ' ').replace(')', ' ').replace(',', ' ').split()))
    x = np.arange(1 << (n - 1)); w = np.zeros(len(x), np.int8)
    for j in range(n): w += (x >> j & 1).astype(np.int8)
    w = np.minimum(w, n - w); t = fitch(tree, n)
    A, B = signatures(t, w, n, k - 1, -1), signatures(t, w, n, k, 1); S = sorted(set(A) & set(B))
    return i, n, [(s, len(A[s]), len(B[s]), A[s][0], B[s][0]) for s in S]


if __name__ == '__main__':
    k = int(sys.argv[1]); L = [l.strip() for l in open(sys.argv[2]) if l.strip()]; hit = []
    with mp.Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as p:
        for i, n, S in p.imap(one, [(i, l, k) for i, l in enumerate(L)], chunksize=8):
            if S: hit.append((i, S[0]))
    print('n = %d, k = %d: %d of %d shapes have such a pair' % (n, k, len(hit), len(L)))
    for i, (s, a, b, x0, x1) in hit[:40]: print('  shape', i, 'w, counts for e = -1, +1:', s, 'x0:', a, 'x1:', b, 'first', x0, x1)
