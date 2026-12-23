"""Second method for the large balanced trees: path packing (Menger) instead of Fitch sets, polynomials in z as plain integer lists.  Independent of exact.py.
2^h copies of a block (leaf 0 = attachment point) at the ends of a balanced tree.  Prints D_k for k = 0..n/2, and
  mode "ratio": A(T,S;k,0) / coin-flip quartet sum at k = (n-3)/3      mode "step": how many (cherry, l) fail the three-leaf step somewhere for k <= K
usage: packing_big.py ratio h < blocks      packing_big.py step h K < blocks"""
import sys, itertools
from fractions import Fraction as Fr
from quartcheck import quartets, A, rng
import menger, numpy as np
def comb2(p, q):  # states are (up0, up1) relative to the best packing without an open path; returns state and number of new paths
    a = max(0, p[0] + q[1] + 1, p[1] + q[0] + 1); u0, u1 = max(p[0], q[0]), max(p[1], q[1]); return (max(u0 - a, -2), max(u1 - a, -2)), a
def leafstate(c): return (0, -2) if c == 0 else (-2, 0)
def run(t, x):
    if type(t) is int: return leafstate(x[t]), 0
    (p, k), (q, l) = run(t[0], x), run(t[1], x); s, a = comb2(p, q); return s, k + l + a
def cut(t, X): return menger.without(t, X)
def block(T, S, X=()):
    T, S = cut(T, X), cut(S, X); L = menger.names(T); d = {}
    for c in itertools.product((0, 1), repeat=len(L)):
        x = dict(zip(L, c)); a, t = run(T, x); b, s = run(S, x); e = d.setdefault((a, b), [{}, {}]); e[0][t] = e[0].get(t, 0) + 1; e[1][t] = e[1].get(t, 0) + s - t
    return {k: [np.array([v[i].get(j, 0) for j in range(max(v[0]) + 1)], dtype=object) for i in (0, 1)] for k, v in d.items()}
def add(r, x, sh): n = max(len(r), len(x) + sh); y = np.zeros(n, dtype=object); y[:len(r)] += r; y[sh:sh + len(x)] += x; return y
def glue(P, Q):
    r = {}
    for (a, b), (p, q) in P.items():
        for (c, d), (u, v) in Q.items():
            s, i = comb2(a, c); o, j = comb2(b, d); e = r.setdefault((s, o), [np.zeros(1, dtype=object)] * 2); w = np.convolve(p, u); e[0] = add(e[0], w, i); e[1] = add(e[1], np.convolve(p, v) + np.convolve(q, u) + (j - i) * w, i)
    return r
def total(v, sib):
    for s in sib: v = glue(v, s)
    r = np.zeros(1, dtype=object)
    for x in v.values(): r = add(r, x[1], 0)
    return [int(x) for x in r]
if __name__ == '__main__':
    mode, h = sys.argv[1], int(sys.argv[2])
    for line in sys.stdin:
        T, S = [eval(x) for x in line.split()[:2]]; TB, SB = T[1], S[1]; m = len(menger.names(TB)); n = m * 2 ** h; b = block(TB, SB); c = [b]
        for _ in range(h - 1): c.append(glue(c[-1], c[-1]))
        D = total(b, c)
        if mode == 'ratio':
            k = (n - 3) // 3; Q = [x * 2 ** h for x in quartets(T, S, 'coin', n - m)]; print('n', n, 'k', k, 'a 0  F/Q = %.6f' % float(Fr(D[k]) / Q[k]), ' D_k =', D[k]); continue
        ks = rng(n, int(sys.argv[3])); fails = tot = 0
        for ch in [c2 for c2 in menger.cherries(T) if 0 not in c2]:
            b2 = block(TB, SB, ch); D2 = total(b2, c)
            for l in menger.names(TB):
                for lev in range(h + 1):
                    if lev == 0 and l in ch: continue
                    if lev == 0: D3 = total(block(TB, SB, ch + (l,)), c)
                    else:
                        y = block(TB, SB, (l,))
                        for q in range(lev - 1): y = glue(y, c[q])
                        D3 = total(b2, c[:lev - 1] + [y] + c[lev:])
                    tot += 1; fails += any(A(D, k, a) - A(D2, k, a + 1) - 2 * A(D3, k - 1, a) < 0 for k, a in ks)
        print('n', n, '(cherry, l) up to symmetry:', tot, 'failing:', fails)
