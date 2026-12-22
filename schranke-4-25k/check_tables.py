"""Exact check of the tables in tabellen/ (integers and fractions, standard library only).

Written from the balance lemma in BEWEIS.md, section 4; shares no code with make_tables.py.
usage: python3 -I check_tables.py
"""
import glob, json, os
from fractions import Fraction as Fr
from math import ceil

HERE = os.path.dirname(os.path.abspath(__file__))
D3 = (-1, 0, 1)
ZERO = (0, 0, 0, 0, 0)


class Table:
    """lam, al, be, f, h as functions of the real pair (i, j) = (t - k, s - k); lam, al, be are stored times k; all times Q"""
    def __init__(self, path):
        d = json.load(open(path))
        self.name = os.path.basename(path)
        self.k0, self.k1, self.L, self.R, self.Q, self.eps = d['k0'], d['k1'], d['L'], d['R'], d['Q'], d['eps']
        self.slope, self.const, self.n = Fr(*d['slope']), Fr(*d['const']), d.get('n')
        self.g_ = d['g']
        self.c = {tuple(map(int, q.split(','))): w for q, w in d['classes'].items()}
        assert self.eps > 0 and len(self.g_) == self.L + self.R + 1
        for (i, j), w in self.c.items():
            assert -self.L <= i <= self.R and -self.L <= j <= self.R and len(w) in (5, 10)
            assert len(w) == 5 or j == -self.L
            for q in range(0, len(w), 5):
                assert w[q] <= 0 and min(w[q + 1:q + 5]) >= 0 and sum(w[q:q + 3]) >= 0            # signs and (M)
            if i == self.R: assert w[1] == w[3] == 0 and (len(w) == 5 or w[6] == w[8] == 0)      # t may be arbitrarily large
            if j == self.R: assert w[2] == w[4] == 0                                             # s may be arbitrarily large

    def clip(self, i): return min(max(i, -self.L), self.R)

    def g(self, i): return self.g_[self.clip(i) + self.L]

    def at(self, i, j):
        w = self.c.get((self.clip(i), self.clip(j)))
        if w is None: return ZERO
        if j < -self.L and len(w) == 10:
            m = -self.L - j
            return tuple(w[q] + m * w[q + 5] for q in range(5))
        return tuple(w[:5])


def pair_ok(z, i, j, d, e):
    """(P) for the flip (i, j) -> (i + d, j + e); returns the sum of the two charges"""
    l, a, b, _, _ = z.at(i, j)
    l2, a2, b2, _, _ = z.at(i + d, j + e)
    return l + a * d + b * e + l2 - a2 * d - b2 * e


def check_direct(z, k, n):
    """every condition for one pair (k, n), all real scores t, s >= 1.  Scores above k + R + 1 repeat k + R + 1."""
    Q = z.Q
    top = z.R + 2
    exists = lambda i: i >= 1 - k
    worst = None
    for i in range(1 - k, top + 1):
        for j in range(1 - k, top + 1):
            t, s = k + i, k + j
            l, a, b, f, h = z.at(i, j)
            assert l <= 0 and min(a, b, f, h) >= 0 and l + a + b >= 0
            for d in D3:
                for e in D3:
                    if exists(i + d) and exists(j + e): assert pair_ok(z, i, j, d, e) <= 0, (z.name, k, i, j, d, e)
            if f: assert n >= 4 * t + 2                                                          # (F)
            if h: assert n >= 4 * s + 2
            fin = max((z.at(i - 1, j + d)[3] for d in D3 if exists(j + d)), default=0) if exists(i - 1) else 0
            hin = max((z.at(i + d, j - 1)[4] for d in D3 if exists(i + d)), default=0) if exists(j - 1) else 0
            x = Q * (j if i == 0 else 0) + z.g(i) - z.g(j) - (z.eps if i < 0 <= j else 0) + f + h
            x += Fr(n * l + a * (n - 4 * t + (n > 4 * t)) + b * (n - 4 * s + (n > 4 * s)), k)
            if fin: x -= fin * Fr(2 * t, n - 2 * t + 2)                                          # 1/rho_{t-1}
            if hin: x -= hin * Fr(2 * s, n - 2 * s + 2)
            assert x >= 0, (z.name, k, n, i, j, float(x))
            if (z.clip(i), z.clip(j)) in z.c: worst = x if worst is None else min(worst, x)
    return float(worst / Q)


# ---- one table for all k >= k0: u = 1/k in (0, 1/k0], polynomials in u as coefficient lists ----

def add(p, q): return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]


def mul(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r


def scale(p, c): return [c * x for x in p]


def nonneg(p, U, depth=0):
    """p >= 0 on [0, U]: Bernstein coefficients, with bisection"""
    from math import comb
    n = len(p) - 1
    q = [c * U ** i for i, c in enumerate(p)]
    bern = [sum(Fr(comb(j, i), comb(n, i)) * q[i] for i in range(j + 1)) for j in range(n + 1)]
    if min(bern) >= 0: return True
    if depth > 12 or bern[0] < 0 or bern[-1] < 0: return False
    h = U / 2                                                  # right half: p(h + v)
    right = [sum(comb(i, r) * p[i] * h ** (i - r) for i in range(r, n + 1)) for r in range(n + 1)]
    return nonneg(p, h, depth + 1) and nonneg(right, h, depth + 1)


def check_all_large(z):
    """all k >= z.k0, n >= slope k + const.  Real i, j run over all integers >= 1 - k."""
    assert z.k1 == 0
    s0, C, k0, L, R, Q = z.slope, z.const, z.k0, z.L, z.R, z.Q
    assert k0 >= L + 2
    U = Fr(1, k0)
    n4 = lambda i: (s0 - 4) * k0 + C - 4 * i                   # smallest value of n - 4(k + i), grows with k
    assert s0 >= 4
    # (P): outside [-L-1, R+1] nothing new happens in i or upwards in j; downwards in j everything is affine from -L on
    for i in range(-L - 1, R + 2):
        for j in range(-L - 3, R + 2):
            for d in D3:
                for e in D3:
                    v = pair_ok(z, i, j, d, e)
                    assert v <= 0, (z.name, i, j, d, e)
                    if j == -L - 1: assert pair_ok(z, i, j - 1, d, e) - v <= 0
    for i in range(-L, R + 1):
        for j in range(-L, R + 1):
            w = z.at(i, j)
            deep = j == -L
            w1 = tuple(x - y for x, y in zip(z.at(i, j - 1), w)) if deep else ZERO              # slopes in m = -L - j
            if w[3] or w1[3]: assert n4(i) >= 2
            if w[4] or w1[4]: assert n4(j) >= 2
            assert w1[0] <= 0 and min(w1[1:]) >= 0 and w1[0] + w1[1] + w1[2] >= 0
            src_f = lambda m: [z.at(i - 1, j - m + d)[3] for d in D3]
            src_h = lambda m: [z.at(i + d, j - m - 1)[4] for d in D3]

            def affine(src):                                   # affine upper bound for the maximum over the three sources
                b0 = max(src(0))
                b1 = max([0] + [x - b0 for x in src(1)] + [y - x for x, y in zip(src(1), src(2))]) if deep else 0
                return b0, b1
            F0, F1 = affine(src_f)
            H0, H1 = affine(src_h)

            def inv(x):                                        # 1/rho_v, v = k + x - 1: (2 + 2 x u) / (s0 - 2 + (C - 2x + 2) u)
                return [Fr(2), Fr(2 * x)], [s0 - 2, C - 2 * x + 2]
            NF, DF = inv(i) if F0 or F1 else ([Fr(0)], [Fr(1)])
            NH, DH = inv(j) if H0 or H1 else ([Fr(0)], [Fr(1)])
            for dd in (DF, DH): assert dd[0] > 0 and dd[0] + (dd[1] if len(dd) > 1 else 0) * U > 0
            drift = lambda x: [s0 - 4, C - 4 * x + (1 if n4(x) > 0 else 0)]
            N = [s0, C]
            den = mul(DF, DH)

            def total(l, a, b, f, h, const, Fi, Hi, extra):
                p = add([Fr(const + f + h)], add(scale(N, l), add(scale(drift(i), a), add(scale(drift(j), b), extra))))
                p = mul(p, den)
                p = add(p, scale(mul(NF, DH), -Fi))
                return add(p, scale(mul(NH, DF), -Hi))
            cap = Q * (j if i == 0 else 0) + z.g(i) - z.g(j) - (z.eps if i < 0 <= j else 0)
            assert nonneg(total(*w, cap, F0, H0, [Fr(0)]), U), (z.name, i, j)
            if deep:                                           # coefficient of m; the coefficient of m^2 is 4 u w1[2] >= 0
                assert nonneg(total(*w1, -Q if i == 0 else 0, F1, H1, [Fr(0), Fr(4 * w[2])]), U), (z.name, i, j, 'slope')


if __name__ == '__main__':
    done = {}
    for path in sorted(glob.glob(os.path.join(HERE, 'tabellen', '*.json'))):
        z = Table(path)
        if z.k0 == z.k1:
            slack = min(check_direct(z, z.k0, n) for n in (z.n, z.n + 1, z.n + 7, 9 * z.k0))    # the first is what counts, see (M)
            done[z.k0] = z.n
            print(z.name, 'k =', z.k0, 'n >=', z.n)
        elif z.k1:
            for k in range(z.k0, z.k1 + 1):
                n = ceil(z.slope * k + z.const)
                check_direct(z, k, n)
                done[k] = n
            print(z.name, 'k =', z.k0, 'to', z.k1, 'n >=', z.slope, 'k +', z.const)
        else:
            check_all_large(z)
            for k in (z.k0, z.k0 + 1, z.k0 + 37):              # redundant
                check_direct(z, k, ceil(z.slope * k + z.const))
            first_all = z.k0
            print(z.name, 'all k >=', z.k0, 'n >=', z.slope, 'k +', z.const)
    assert sorted(done) == list(range(2, first_all))
    for k, n in done.items():
        assert n <= ceil(Fr(17 * k + 48, 4)) and n <= ceil(Fr(9 * k + 10, 2)) or k >= 28 and n <= ceil(Fr(17 * k + 48, 4)), k
    ks = sorted(done)
    assert all(done[a] <= done[a + 1] for a in ks[:-1])         # the induction over k needs tables for smaller k at the same n
    print('k >= 2 covered: n >= 17k/4 + 12 for every k')
