"""Exact recount of quartet ratios (Fractions and integers, python-flint for large trees), independent of jq.cpp / ratio.cpp / per.cpp / one.cpp.
quartcheck.py pair K coin|H  < pairs        F/Q for ordinary pairs, advantage counted by menger.py
quartcheck.py cherry K       < pairs        gain F / gain Q (H-weights) for every cherry
quartcheck.py big h K        < block pairs  F/Q (coin) for 2^h copies of a block (leaf 0 = attachment point) on a balanced tree"""
import sys, itertools
from fractions import Fraction as Fr
from math import comb
import menger
def padd(a, b): n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
H = [[Fr(1)], [Fr(1, 2)]]; P = [[0], [1], [1]]
for d in range(40): H.append(padd(H[-1], [0] + [2 * x for x in H[-2]])); P.append(padd(P[-1], [0] + [2 * x for x in P[-2]]))
def graph(t):   # unrooted adjacency; inner vertices are fresh tuples ('v', i)
    ad = {}; c = itertools.count()
    def e(a, b): ad.setdefault(a, []).append(b); ad.setdefault(b, []).append(a)
    def f(s):
        if type(s) is int: return s
        v = ('v', next(c)); e(v, f(s[0])); e(v, f(s[1])); return v
    e(f(t[0]), f(t[1])); return ad
def side(ad, v, p):  # leaves behind v seen from p, each with the list of subtree leaf sets passed on the way
    if type(v) is int: return [(v, [])]
    a, b = [w for w in ad[v] if w != p]; A, B = side(ad, a, v), side(ad, b, v); return [(l, [len(B)] + s) for l, s in A] + [(l, [len(A)] + s) for l, s in B]
def dist(ad, leaves):
    d = {}
    for a in leaves:
        st = [(a, None, 0)]
        while st:
            v, p, k = st.pop(); d[a, v] = k; st += [(w, v, k + 1) for w in ad[v] if w != p]
    return d
def quartets(T, S, kind, outside=0):
    """polynomial sum over quartets; outside > 0: leaf 0 stands for that many leaves (coin weights only)"""
    aT, aS = graph(T), graph(S); d = dist(aS, menger.names(S)); tot = [Fr(0)]
    for v in aT:
        for w in aT[v]:
            if type(v) is int or type(w) is int or v > w: continue
            b = [side(aT, x, v) for x in aT[v] if x != w] + [side(aT, x, w) for x in aT[w] if x != v]; pr = Fr(0)
            for q in itertools.product(*b):
                l = [x[0] for x in q]
                if d[l[0], l[1]] + d[l[2], l[3]] < d[l[0], l[2]] + d[l[1], l[3]]: continue
                if kind == 'coin': pr += Fr(1, 2 ** sum(len(x[1]) for x in q))
                else:
                    m = [Fr(1)]
                    for x in q:
                        for s in x[1]: m = pmul(m, H[s])
                    tot = padd(tot, m)
            if kind == 'coin' and pr:
                m = [pr]
                for x in b: m = pmul(m, P[len(x) + (outside - 1 if outside and any(y[0] == 0 for y in x) else 0)] if not outside else PB(len(x) + (outside - 1 if any(y[0] == 0 for y in x) else 0)))
                tot = padd(tot, m)
    return pmul(tot, [0, 2, -2])
_pb = {}
def PB(m):
    if m not in _pb: _pb[m] = [comb(m - j - 1, j) * 2 ** j for j in range((m - 1) // 2 + 1)] if m > 0 else [0]
    return _pb[m]
def A(c, k, a): return sum(comb(a, q) * 2 ** q * c[k - q] for q in range(0, k + 1) if k - q < len(c))
def rng(n, K): return [(k, max(0, (3 * k + 4 - n) // 2)) for k in range(1, K + 1)]
def lst(D): return [D.get(i, 0) for i in range(max(D) + 1)] if D else [0]
if __name__ == '__main__':
    mode = sys.argv[1]
    for line in sys.stdin:
        T, S = [eval(x) for x in line.split()[:2]]; n = len(menger.names(T))
        if mode == 'pair':
            K = int(sys.argv[2]); D = lst(menger.adv(T, S, ())); Q = quartets(T, S, sys.argv[3]); r = [(Fr(A(D, k, a)) / A(Q, k, a), k, a) for k, a in rng(n, K) if A(Q, k, a) > 0]; m = min(r); half = [x[1:] for x in r if x[0] < Fr(1, 2)]
            print('n', n, 'min F/Q = %.6f' % float(m[0]), 'at (k,a) =', m[1:], '| Q <= 0 at', [ka for ka in rng(n, K) if A(Q, *ka) <= 0][:3], '| first (k,a) with F/Q < 1/2:', half[:1], [str(x[0]) for x in r if x[0] < Fr(1, 2)][:1])
        elif mode == 'cherry':
            K = int(sys.argv[2]); D = lst(menger.adv(T, S, ())); Q = quartets(T, S, 'H'); out = []
            for c in menger.cherries(T):
                T2, S2 = menger.without(T, c), menger.without(S, c); same = not any(quartets(T2, S2, 'H')); D2 = lst(menger.adv(T, S, c)); Q2 = [0] if same else quartets(T2, S2, 'H')
                for k, a in rng(n, K):
                    g, q = A(D, k, a) - A(D2, k, a + 1), A(Q, k, a) - A(Q2, k, a + 1)
                    if q > 0: out.append((Fr(g) / q, k, a, c))
                    elif g < 0: print('VIOLATION with gain Q <= 0', k, a, c)
            m = min(out); print('n', n, 'min gain F / gain Q = %.6f' % float(m[0]), m[1:])
        else:
            import exact
            h, K = int(sys.argv[2]), int(sys.argv[3]); m = n - 1; N = m * 2 ** h; b = exact.block(T[1], S[1]); c = [b]
            for _ in range(h - 1): c.append(exact.glue(c[-1], c[-1]))
            v = b
            for s in c: v = exact.glue(v, s)
            D = [int(x) for x in exact.total(v).coeffs()]; Q = [x * 2 ** h for x in quartets(T, S, 'coin', N - m)]; ks = rng(N, K)[-2:] if K > 400 else rng(N, K); r = min((Fr(A(D, k, a)) / A(Q, k, a), k, a) for k, a in ks); print('n', N, 'min F/Q = %.6f' % float(r[0]), 'at (k,a) =', r[1:])
