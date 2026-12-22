"""Find the certificates by linear programming (needs numpy, scipy) and round them to rationals.

Nothing here has to be trusted: check_certificates.py verifies the written files exactly.
Usage: python3 make_certificates.py        writes zertifikate/*.json

Coordinates.  U: r = k - t >= 0, e = s - k >= 0.   L: r = t - k >= 0, e = k - 1 - s >= 0.
Charges are stored multiplied by k.  The last index stands for all larger values
(U: r and e;  L: r only, e is bounded by k - 2).
"""
import json, math, os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

C = 3                                  # n >= 5k + C
HERE = os.path.dirname(os.path.abspath(__file__))


class LP:
    def __init__(self):
        self.names, self.bounds, self.rows, self.rhs = {}, [], [], []
        self.eps = self.var(('eps',), 0, 0.02)

    def var(self, name, lo=0, hi=None):
        if name not in self.names:
            self.names[name] = len(self.names)
            self.bounds.append((lo, hi))
        return {self.names[name]: 1.0}

    def ge(self, expr, const):         # expr >= const
        self.rows.append({q: -w for q, w in expr.items() if w})
        self.rhs.append(-const)

    def solve(self):
        d = [(w, i, q) for i, row in enumerate(self.rows) for q, w in row.items()]
        A = coo_matrix(([x[0] for x in d], ([x[1] for x in d], [x[2] for x in d])),
                       shape=(len(self.rows), len(self.names))).tocsr()
        cost = np.zeros(len(self.names))
        cost[0] = -1
        r = linprog(cost, A_ub=A, b_ub=self.rhs, bounds=self.bounds, method='highs')
        if r.status != 0 or r.x[0] < 1e-5:
            return None
        # second pass: keep half the slack, prefer small numbers
        self.bounds[0] = (r.x[0] / 2, None)
        cost[:] = 1
        for nm, i in self.names.items():
            if nm[0] == 'l': cost[i] = -1
            if nm[0] in ('M', 'eps'): cost[i] = 0
        r = linprog(cost, A_ub=A, b_ub=self.rhs, bounds=self.bounds, method='highs')
        return r if r.status == 0 else None


def lin(*terms):
    out = {}
    for c, e in terms:
        for q, w in e.items():
            out[q] = out.get(q, 0) + c * w
    return out


def is_edge(kind, c, R):
    return c[0] == 0 if kind == 'U' else (c[1] == 0 or c[0] >= R - 1)


def build(kind, k, R, E, uniform):
    """kind 'U' or 'L'; uniform: all k' >= k (U only), otherwise this k at n = 5k + C"""
    lp = LP()
    u0 = 1 / k
    if kind == 'U':
        R = R if uniform else min(R, k - 1)
        cl = [(r, e) for r in range(R + 1) for e in range(E + 1) if (r, e) != (0, 0)]
        rmax = None if uniform else k - 1
    else:
        E = k - 2
        cl = [(r, e) for r in range(R + 1) for e in range(E + 1)]
    S = set(cl)
    v = lambda nm, c: lp.var((nm,) + c)
    for c in cl:
        r, e = c
        zero = kind == 'L' and r == R
        lp.var(('l',) + c, 0 if zero else None, 0)
        lp.var(('a',) + c, 0, 0 if zero else None)
        lp.var(('b',) + c, 0, 0 if zero or (kind == 'U' and e == E) else None)
        if kind == 'U': good = r >= 1 and e < E and k + C - 2 >= 4 * e
        else: good = r < R and e >= 1 and k + C - 2 >= 4 * r
        lp.var(('f',) + c, 0, None if good else 0)
        lp.var(('M',) + c)

    def reals(c):                      # actual (r, e) represented by a class, boundary cases only
        r, e = c
        rs, es = [r], [e]
        if r == R and not (kind == 'U' and rmax == R): rs = [R, R + 1]
        if kind == 'U' and e == E: es = [E, E + 1]
        return [(x, y) for x in rs for y in es]

    clip = lambda p: (min(p[0], R), min(p[1], E) if kind == 'U' else p[1])
    for c in cl:
        r, e = c
        l, a, b, f, M = (v(x, c) for x in 'labfM')
        zero = kind == 'L' and r == R
        # l + a + b >= 0 makes the certificate monotone in n.  On the edge of the region
        # (U: t = k, L: s = k - 1 or next to the empty column) the flip that leaves it forces equality.
        edge = is_edge(kind, c, R)
        lp.ge(lin((1, l), (1, a), (1, b), (0 if zero or edge else -0.001, lp.eps)), 0)
        A = lin((5, l), (1, a), (1, b))
        if kind == 'U':
            B, i = lin((C, l), (C + 4 * r, a), (C - 4 * e, b)), e - 1
            cap = lin((1, {})), e if r == 0 else -1
            D = 0 if r == 0 else -1    # demand is 1 + eps
        else:
            B, i = lin((C, l), (C - 4 * r, a), (C + 4 * (e + 1), b)), r - 1
            cap, D = (None, -e if r == 0 else 1), 0
        cst = cap[1]
        slack = 0 if kind == 'L' and c == (0, 0) else 1
        d = C - 2 * i                  # 1/rho = (2 + (2i+2)u) / (3 + d u),  u = 1/k
        X = lin((1, f), (1, A), (D, lp.eps))
        P = [lin((3, X), (-2, M)), lin((d, X), (3, B), (-(2 * i + 2), M)), lin((d, B))]
        cc = (3 * cst, d * cst)
        full = lin((1, P[0]), (u0, P[1]), (u0 * u0, P[2]), (-slack, lp.eps))
        lp.ge(full, -(cc[0] + cc[1] * u0))
        if uniform:
            lp.ge(lin((1, P[0]), (-slack, lp.eps)), -cc[0])
            lp.ge(lin((1, P[0]), (u0 / 2, P[1]), (-slack, lp.eps)), -(cc[0] + cc[1] * u0 / 2))
        for (r1, e1) in reals(c):
            for x in (-1, 0, 1):
                p = (r1 + x, e1 - 1) if kind == 'U' else (r1 - 1, e1 + x)
                if min(p) >= 0 and clip(p) in S and (kind == 'L' or p[0] >= 1):
                    lp.ge(lin((1, M), (-1, v('f', clip(p)))), 0)
            for dt in (-1, 0, 1):
                for ds in (-1, 0, 1):
                    q = (r1 - dt, e1 + ds) if kind == 'U' else (r1 + dt, e1 - ds)
                    if kind == 'U' and rmax is not None and q[0] > rmax: continue   # t = 0
                    if kind == 'L' and q[1] > k - 2: continue                       # s = 0
                    ex = lin((1, l), (dt, a), (ds, b))
                    if min(q) >= 0 and clip(q) in S:
                        q = clip(q)
                        ex = lin((1, ex), (1, v('l', q)), (-dt, v('a', q)), (-ds, v('b', q)))
                    lp.ge(lin((-1, ex)), 0)
    return lp, cl, R, E


def make(kind, k, sizes, uniform=False):
    for R, E in sizes:
        lp, cl, R1, E1 = build(kind, k, R, E, uniform)
        res = lp.solve()
        if res is None: continue
        eps = res.x[0]
        Q = 10 ** max(2, math.ceil(math.log10(60 / eps)))
        val = lambda nm, c: res.x[lp.names[(nm,) + c]]
        data = {}
        for c in cl:
            a, b = round(val('a', c) * Q), round(val('b', c) * Q)
            if is_edge(kind, c, R1): l = -a - b
            else: l = math.floor(val('l', c) * Q) - 3 if (a or b or val('l', c) < -1e-9) else 0
            f = math.ceil(val('f', c) * Q - 1e-9)
            data['%d,%d' % c] = [l, a, b, f]
        out = dict(kind=kind, k=k, uniform=uniform, C=C, R=R1, E=E1, Q=Q,
                   D=[Q + math.floor(eps * Q / 2), Q], classes=data)
        name = '%s_%s%02d.json' % (kind, 'ab' if uniform else 'k', k)
        with open(os.path.join(HERE, 'zertifikate', name), 'w') as h:
            h.write(json.dumps(out).replace('"classes": {', '"classes": {\n').replace('], "', '],\n"') + '\n')
        print(name, 'R', R1, 'E', E1, 'classes', len(cl), 'eps %.2g' % eps, 'Q', Q, flush=True)
        return True
    print(kind, k, 'NOT FOUND', flush=True)
    return False


if __name__ == '__main__':
    os.makedirs(os.path.join(HERE, 'zertifikate'), exist_ok=True)
    for k in range(2, 7):
        make('U', k, [(k, 3), (k, 5), (k, 8)])
    make('U', 7, [(6, 5), (8, 6), (10, 8), (12, 10)], uniform=True)
    for k in [6, *range(8, 23), 25, 26]:       # for all other k the sum condition (L*) suffices
        make('L', k, [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (8, 0)])
