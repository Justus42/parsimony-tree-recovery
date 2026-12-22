"""Linear program behind the tables of BEWEIS.md (needs numpy, scipy).  Nothing here has to be trusted, see check_tables.py.

Classes (i, j) = (t - k, s - k) with i, j in [-L, R].  The ends stand for everything beyond.  For i = 0..R etc. and j = -L the values
are affine:  value(j) = base + m * slope  with  j = -L - m, m >= 0  (needed because (s - k) at t = k is unbounded below).
Charges l, a, b are stored times k.  T-flow f (flip raises t), S-flow h (flip raises s).  g: one number per level.
"""
import os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

NAMES = ('l', 'a', 'b', 'f', 'h')


class LP:
    def __init__(self):
        self.lo, self.hi, self.I, self.J, self.W, self.rhs = [], [], [], [], [], []

    def var(self, lo, hi):
        self.lo.append(lo); self.hi.append(hi)
        return len(self.lo) - 1

    def ge(self, ex, c):
        m = {}
        for q, w in ex:
            if q is not None and w: m[q] = m.get(q, 0) + w
        for q, w in m.items():
            if w: self.I.append(len(self.rhs)); self.J.append(q); self.W.append(-w)
        self.rhs.append(-c)

    def solve(self, cost, tl):
        A = coo_matrix((self.W, (self.I, self.J)), shape=(len(self.rhs), len(self.lo))).tocsr()
        r = linprog(cost, A_ub=A, b_ub=self.rhs, bounds=np.c_[self.lo, self.hi], method='highs-ipm', options=dict(time_limit=tl))
        return r.x if r.status == 0 else None


def build(k0, k1, L, R, sigma, C, samples=4, slack=1e-3, zone=0):
    """all k in [k0, k1] (k1 = 0: no upper end), n >= sigma k + C.  L = k0 - 1 with k0 = k1: no lower tail."""
    single = k0 == k1
    tail = not (single and L == k0 - 1)
    assert not tail or k0 >= L + 2
    us = [1 / k0] if single else list(np.linspace(1 / k1 if k1 else 0, 1 / k0, samples))
    lp = LP(); inf = np.inf
    EPS = lp.var(0, .05)
    rng = range(-L, R + 1)
    flow_ok = lambda i: (sigma - 4) * k0 + C - 2 >= 4 * i - 1e-9
    plus = lambda i: 1 if (sigma - 4) * k0 + C > 4 * i + 1e-9 else 0
    v, sl = {}, {}
    is_zero = lambda i, j: i == j or i * j > 0 and (zone == 0 or min(abs(i), abs(j)) > zone or max(i, j) == R or min(i, j) == -L and tail)
    for i in rng:
        for j in rng:
            c = i, j
            zero = is_zero(i, j)                             # includes the corner classes
            it, jt = i == R, j == R
            nof = zero or it or not flow_ok(i) or 0 <= j - i <= 2 or (i == R - 1 and j == R)
            noh = zero or jt or not flow_ok(j) or 0 <= i - j <= 2 or (j == R - 1 and i == R)
            if tail and i <= -L + 1 and j <= -L + 1: nof = noh = True
            if tail and i == -L + 1 and j <= -L + 1: noh = True
            v[c] = [lp.var(0 if zero else -inf, 0), lp.var(0, 0 if zero or it else inf), lp.var(0, 0 if zero or jt else inf),
                    lp.var(0, 0 if nof else inf), lp.var(0, 0 if noh else inf)]
            if tail and j == -L and not zero:
                sl[c] = [lp.var(-inf, 0), lp.var(0, 0 if it else inf), lp.var(0, inf), lp.var(0, 0 if nof else inf), lp.var(0, 0 if noh else inf)]
    g = {i: lp.var(0 if i == -L else -inf, 0 if i == -L else inf) for i in rng}
    clip = lambda i: min(max(i, -L), R)

    def val(q, i, j, w):                                     # value of quantity q at real class (i, j), times w: base part and slope part
        c = clip(i), clip(j)
        m = max(0, -L - j)
        base = [(v[c][q], w)]
        s = sl.get(c)
        if s: base.append((s[q], w * m))
        return base, ([(s[q], w)] if s and j <= -L else [])

    exists = lambda i: tail or i >= -L
    for i in rng:
        for j in rng:
            c = i, j
            edge = max(i, j) > 0 == min(i, j)          # a flip leads to a zero class, forces l + a + b = 0
            deep = (i, j) in sl
            l, a, b, f, h = v[c]
            z = is_zero(i, j)
            if not z: lp.ge([(l, 1), (a, 1), (b, 1)], 0 if edge else slack / 10)
            if deep: lp.ge([(sl[c][0], 1), (sl[c][1], 1), (sl[c][2], 1)], slack / 10)
            F, H = lp.var(0, inf), lp.var(0, inf)
            Fs, Hs = (lp.var(0, inf), lp.var(0, inf)) if deep else (None, None)
            reals_i = [i] + ([i - 1] if tail and i == -L else []) + ([i + 1] if i == R else [])
            reals_j = [j] + ([j - 1] if tail and j == -L else []) + ([j + 1] if j == R else [])
            for i1 in reals_i:
                for j1 in reals_j:
                    m = max(0, -L - j1)
                    for d in (-1, 0, 1):
                        for X, Xs, q, src in ((F, Fs, 3, (i1 - 1, j1 + d)), (H, Hs, 4, (i1 + d, j1 - 1))):
                            if exists(src[0]) and exists(src[1]):
                                ba, s = val(q, *src, -1)
                                lp.ge([(X, 1), (Xs, m)] + ba, 0)
                                if deep and m: lp.ge([(Xs, 1)] + s, 0)
                        for e in (-1, 0, 1):
                            if not (exists(i1 + d) and exists(j1 + e)): continue
                            ex, es = [], []
                            for q, w1, w2 in ((0, -1, -1), (1, -d, d), (2, -e, e)):
                                for (cc, w) in (((i1, j1), w1), ((i1 + d, j1 + e), w2)):
                                    ba, s = val(q, *cc, w); ex += ba; es += s
                            lp.ge(ex, 0)
                            if deep and m: lp.ge(es, 0)      # both ends in the tail
            if z:
                lp.ge([(F, -1)], 0); lp.ge([(H, -1)], 0)
                if i != j: lp.ge([(g[i], 1), (g[j], -1)], 0)
                continue

            def inv(x, u):                                   # 1/rho for v = k + x - 1
                if not flow_ok(x - 1) or (not tail and x == -L): return 0
                return (2 + 2 * x * u) / (sigma - 2 + (C - 2 * (x - 1)) * u)
            for u in us:
                A = lambda x: sigma - 4 + (C - 4 * x + plus(x)) * u
                ex = [(f, 1), (h, 1), (l, sigma + C * u), (a, A(i)), (b, A(j)), (F, -inv(i, u)), (H, -inv(j, u)), (g[i], 1), (g[j], -1)]
                if i < 0 <= j: ex.append((EPS, -1))
                lp.ge(ex, slack - (j if i == 0 else 0))
                if deep:                                     # coefficient of m; the m^2 term 4 u b' is >= 0
                    s = sl[c]
                    lp.ge([(s[3], 1), (s[4], 1), (s[0], sigma + C * u), (s[1], A(i)), (s[2], A(j)), (b, 4 * u), (Fs, -inv(i, u)), (Hs, -inv(j, u))],
                          slack + (1 if i == 0 else 0))
    lp.v, lp.sl, lp.g, lp.eps, lp.tail = v, sl, g, EPS, tail
    return lp


def eps(k0, k1, L, R, sigma, C, tl=60, **kw):
    lp = build(k0, k1, L, R, sigma, C, **kw)
    cost = np.zeros(len(lp.lo)); cost[lp.eps] = -1
    x = lp.solve(cost, tl)
    return 0 if x is None else x[lp.eps]
