"""Exact check of all certificates used in BEWEIS.md (rational arithmetic, standard library only).

Written from the statement of the balance lemma (Bilanzlemma), independent of make_certificates.py.
Usage: python3 check_certificates.py
"""
import glob, json, os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
MOVES = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]


class Cert:
    """values (lam, al, be, f) as functions of the class; charges are stored times k"""
    def __init__(self, path):
        d = json.load(open(path))
        self.kind, self.k, self.uniform, self.C = d['kind'], d['k'], d['uniform'], d['C']
        self.R, self.E, self.D = d['R'], d['E'], F(*d['D'])
        self.v = {tuple(map(int, c.split(','))): [F(x, d['Q']) for x in w] for c, w in d['classes'].items()}
        for l, a, b, f in self.v.values():
            assert a >= 0 and b >= 0 and f >= 0 and l <= 0

    def inside(self, k, t, s):
        return (t <= k <= s and (t, s) != (k, k)) if self.kind == 'U' else (t >= k > s)

    def at(self, k, t, s):
        assert self.inside(k, t, s) and t >= 1 and s >= 1
        r, e = (k - t, s - k) if self.kind == 'U' else (t - k, k - 1 - s)
        if self.kind == 'U': e = min(e, self.E)
        return self.v[min(r, self.R), e]

    def cap(self, k, t, s):
        if self.kind == 'U': return F(s - k) if t == k else -self.D
        return F(-(k - 1 - s)) if t == k else F(1)

    def source(self, t, s, d):         # classes that send flow into (t, s), and the level v they start from
        return ((t + d, s - 1), s - 1) if self.kind == 'U' else ((t - 1, s + d), t - 1)

    def window(self, k):
        if self.kind == 'U':
            return [(t, s) for t in range(1, k + 1) for s in range(k, k + self.E + 3) if (t, s) != (k, k)]
        return [(t, s) for t in range(k, k + self.R + 3) for s in range(1, k)]


def pair_sums(z, k):
    """(P): opposite charges on one flip never sum to more than 0; charges out of the region are <= 0"""
    for t, s in z.window(k):
        l, a, b, f = z.at(k, t, s)
        assert l + a + b >= 0                                     # (M) monotone in n
        for dt, ds in MOVES:
            t2, s2 = t + dt, s + ds
            if t2 < 1 or s2 < 1: continue                         # only constant characters have score 0
            q = l + a * dt + b * ds
            if z.inside(k, t2, s2):
                l2, a2, b2, _ = z.at(k, t2, s2)
                q += l2 - a2 * dt - b2 * ds
            assert q <= 0, (z.kind, k, t, s, dt, ds, q)


def flows(z, k, n):
    for t, s in z.window(k):
        if z.at(k, t, s)[3] > 0:
            v = s if z.kind == 'U' else t
            assert n >= 4 * v + 2                                 # flow lemma applies
            for d in (-1, 0, 1):                                  # all targets stay in the region
                t2, s2 = (t + d, s + 1) if z.kind == 'U' else (t + 1, s + d)
                assert s2 < 1 or t2 < 1 or z.inside(k, t2, s2)


def inflow_max(z, k, t, s):
    out = F(0)
    for d in (-1, 0, 1):
        (t1, s1), _ = z.source(t, s, d)
        if t1 >= 1 and s1 >= 1 and z.inside(k, t1, s1): out = max(out, z.at(k, t1, s1)[3])
    return out


def check_tail(z):
    """(T): the last index stands for all larger values, so nothing there may depend on t or s"""
    if z.kind == 'U': assert all(v[2] == 0 == v[3] for (r, e), v in z.v.items() if e == z.E), 'tail in e'
    else: assert z.R >= 1 and all(not any(v) for (r, e), v in z.v.items() if r == z.R), 'tail in r'


def check_fixed(z, k, n):
    pair_sums(z, k); flows(z, k, n)
    slack = None
    for t, s in z.window(k):
        l, a, b, f = z.at(k, t, s)
        _, v = z.source(t, s, 0)
        m = inflow_max(z, k, t, s)
        inflow = m * F(2 * v + 2, n - 2 * v) if m else F(0)
        supply = (n * l + a * (n - 4 * t) + b * (n - 4 * s)) / k
        x = z.cap(k, t, s) + f + supply - inflow                  # (B)
        assert x >= 0, (z.kind, k, n, t, s, x)
        slack = x if slack is None else min(slack, x)
    return slack


def check_uniform(z):
    """kind U, all k >= K = z.k at n = 5k + C, with u = 1/k in (0, 1/K].  Times 3 + (C-2i)u > 0, (B) is
    a polynomial p0 + p1 u + p2 u^2; it is >= 0 on [0, U] if its three Bernstein coefficients are."""
    K, C = z.k, z.C
    U = F(1, K)
    k = max(K, z.R + 3)                                           # a k that shows every pattern of classes
    pair_sums(z, k)
    for t, s in z.window(k):
        l, a, b, f = z.at(k, t, s)
        r, e = k - t, s - k
        if f > 0: assert r >= 1 and e < z.E and K + C - 2 >= 4 * e
        A = 5 * l + a + b                                         # supply = A + B u
        B = C * l + a * (C + 4 * r) + b * (C - 4 * e)
        i = e - 1                                                 # 1/rho = (2 + (2i+2)u) / (3 + (C-2i)u)
        m, c = inflow_max(z, k, t, s), C - 2 * i
        if m: assert 3 + c * U > 0
        else: c = 0
        X = z.cap(k, t, s) + f + A
        p0, p1, p2 = 3 * X - 2 * m, c * X + 3 * B - (2 * i + 2) * m, c * B
        assert min(p0, p0 + p1 * U / 2, p0 + p1 * U + p2 * U * U) >= 0, (r, e)
    # r >= R: only a*(n - 4t) changes with r, and it grows.  e >= E: see check_tail, capacity does not shrink.


def sum_condition(n, k):
    """(L*): sum over j <= J of rho_k ... rho_{k+j-1} >= k - 2, all levels with n >= 4v + 2"""
    total, prod, v = F(0), F(1), k
    while total < k - 2:
        if n < 4 * v + 2: return False
        prod *= F(n - 2 * v, 2 * v + 2); total += prod; v += 1
    return True


if __name__ == '__main__':
    done = {'U': set(), 'L': set()}
    for path in sorted(glob.glob(os.path.join(HERE, 'zertifikate', '*.json'))):
        z = Cert(path)
        assert z.C == 3 and (z.kind == 'L' or z.D > 1)
        check_tail(z)
        if z.uniform:
            assert z.kind == 'U'
            check_uniform(z)
            for k in range(z.k, 80):                              # redundant direct check
                check_fixed(z, k, 5 * k + 3); check_fixed(z, k, 5 * k + 10)
            done['U'] |= set(range(z.k, 10 ** 6))
            print(os.path.basename(path), 'valid for all k >=', z.k)
        else:
            sl = check_fixed(z, z.k, 5 * z.k + 3)
            for n in (5 * z.k + 4, 5 * z.k + 11, 9 * z.k): check_fixed(z, z.k, max(n, 5 * z.k + 3))
            done[z.kind].add(z.k)
            print(os.path.basename(path), 'valid for k =', z.k, 'n >=', 5 * z.k + 3, 'smallest slack', float(sl))
    by_sum = {k for k in range(2, 150) if sum_condition(5 * k + 3, k)}
    print('sum condition (L*) fails only for k =', sorted(set(range(2, 150)) - by_sum), '-> certificates')
    done['L'] |= by_sum | set(range(150, 10 ** 6))                # k >= 150: estimate in BEWEIS.md
    assert all(k in done['U'] and k in done['L'] for k in range(2, 1000))
    m = 15                                                        # start of the induction for k >= 150
    assert 5 * (F(5, 4) ** (m + 1) - 1) >= 10 * m + 7
    print('all k >= 2 covered')
