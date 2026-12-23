"""Exact test of the three-leaf step for the large balanced composites found by comp.cpp (integer polynomials in z, python-flint).
2^h copies of a rooted block pair (T_B,S_B) hang at the ends of a balanced tree.  By symmetry the cherry may be taken in one fixed copy; the third leaf l
runs over the own copy and over one copy at each distance level 1..h.   usage: exact.py h K < file with lines  "T S"  (leaf 0 = attachment point)"""
import sys, itertools
from math import comb
from flint import fmpz_poly as P
z = P([0, 1]); O = P([0])
def rem(t, X):
    if isinstance(t, int): return None if t in X else t
    a, b = rem(t[0], X), rem(t[1], X); return b if a is None else a if b is None else (a, b)
def lv(t): return [t] if isinstance(t, int) else lv(t[0]) + lv(t[1])
def msg(t, x):   # Fitch set as bit mask, number of changes
    if isinstance(t, int): return 1 << x[t], 0
    a, k = msg(t[0], x); b, l = msg(t[1], x); return (a & b, k + l) if a & b else (3, k + l + 1)
def block(T, S, X=()):   # dict (set in T, set in S) -> (sum z^t, sum z^t (s-t))
    T, S = rem(T, X), rem(S, X); l = lv(T); d = {}
    for c in itertools.product((0, 1), repeat=len(l)):
        x = dict(zip(l, c)); a, t = msg(T, x); b, s = msg(S, x); e = d.setdefault((a, b), ({}, {})); e[0][t] = e[0].get(t, 0) + 1; e[1][t] = e[1].get(t, 0) + s - t
    f = lambda q: P([q.get(i, 0) for i in range(max(q) + 1)]); return {k: (f(v[0]), f(v[1])) for k, v in d.items()}
def glue(A, B):
    r = {}
    for (a, b), (p, q) in A.items():
        for (c, d), (u, v) in B.items():
            t, s = int(not a & c), int(not b & d); w = z if t else P([1]); k = ((a & c) or 3, (b & d) or 3); pu = p * u * w; e = r.get(k, (O, O)); r[k] = (e[0] + pu, e[1] + (p * v + q * u) * w + (s - t) * pu)
    return r
def total(A): return sum((v[1] for v in A.values()), O)
def kirschen(t):
    if isinstance(t, int): return []
    if isinstance(t[0], int) and isinstance(t[1], int): return [t]
    return kirschen(t[0]) + kirschen(t[1])
def rows(D, n, K, D2=None, D3=None):  # list of c_k = [z^k](1+2z)^a (D - (1+2z)D2 - 2z D3), smallest a >= 0 with n+2a >= 3k+3
    R = D if D2 is None else D - (1 + 2 * z) * D2 - 2 * z * D3; c = R.coeffs(); g = lambda i: int(c[i]) if 0 <= i < len(c) else 0; o = []
    for k in range(1, K + 1):
        a = max(0, (3 * k + 4 - n) // 2); o.append(sum(comb(a, q) * 2 ** q * g(k - q) for q in range(k + 1)))
    return o
if __name__ == '__main__':
    h, K = int(sys.argv[1]), int(sys.argv[2])
    for line in sys.stdin:
        T, S = [eval(x)[1] for x in line.split()[:2]]; m = len(lv(T)); n = m * 2 ** h; b = block(T, S); c = [b]
        for _ in range(h - 1): c.append(glue(c[-1], c[-1]))
        def close(v, sib):
            for s in sib: v = glue(v, s)
            return total(v)
        D = close(b, c); base = rows(D, n, K); print('n', n, 'min c_k(Delta) > 0:', min(base) > 0); fails = 0; tot = 0; best = None
        for ch in kirschen(T):
            b2 = block(T, S, ch); D2 = close(b2, c)
            for l in sorted(lv(T)):
                for lev in range(0, h + 1):
                    if lev == 0:
                        if l in ch: continue
                        D3 = close(block(T, S, ch + (l,)), c)
                    else:
                        y = block(T, S, (l,))
                        for q in range(lev - 1): y = glue(y, c[q])
                        D3 = close(b2, c[:lev - 1] + [y] + c[lev:])
                    r = rows(D, n, K, D2, D3); tot += 1; bad = [k + 1 for k in range(K) if r[k] < 0]; q = min((r[k] / base[k] * 2 ** h, k + 1) for k in range(K)); fails += bool(bad); best = max(best or (-9e9,), (q[0], q[1], ch, l, lev))
                    if len(sys.argv) > 3: print(ch, l, 'level', lev, 'min %.5f at k=%d' % q, 'first bad k', bad[:1])
        print('  (cherry, l) up to symmetry:', tot, 'failing:', fails, '| best (value, k, cherry, l, level):', best, '| COUNTEREXAMPLE up to K' if fails == tot else '')
