"""Independent exact check for pull request 43 (reviewer's program, standard library only).

Derived from the text of schranke-4-25k/BEWEIS.md (conditions P, F, B, M of section 4, layout of section 5) and
schranke-5k/BEWEIS.md (flip lemma table).  It does not import or copy check_tables.py / check_drift.py.
Method differs on purpose: k <= 121 is done with plain integers on every class; k >= 122 is done by substituting
k = 122 + x (and s = k - L - m) and requiring nonnegative coefficients in x and m, not by Bernstein forms in 1/k.

usage: python3 -I tables.py <folder schranke-4-25k>              all checks, about 35 s
       python3 -I tables.py <folder schranke-4-25k> export K     table K = 2..27 as plain text for trees.cpp (mode bal)
"""
import glob, itertools, json, os, sys
from fractions import Fraction as F

STEP = (-1, 0, 1)


# ---------------------------------------------------------------- finite case tables of the two lemmas
def join(p, q):
    if p == '*': return q
    if q == '*' or p == q: return p
    return '*'


def opposite(p, q): return {p, q} == {'a', 'b'}


def lemma1_table():
    def K(costly, m, r):
        if not costly:
            if r == '*': return None
            return 1 if m == '*' else (0 if m == r else 2)
        if m == '*': return 0
        return -1 if r in (m, '*') else 2
    for m in 'ab*':
        for r in 'ab':
            leaf = 1 if m == '*' else 2 if m != r else 0
            assert leaf <= K(False, m, r)
    cases = tight = 0
    for m, r1, r2 in itertools.product('ab*', repeat=3):
        for c1, c2 in itertools.product((False, True), repeat=2):
            k1, k2 = K(c1, join(m, r2), r1), K(c2, join(m, r1), r2)
            if k1 is None or k2 is None: continue
            c = opposite(r1, r2)
            rhs = K(c1 or c2 or c, m, join(r1, r2))
            assert rhs is not None and k1 + k2 <= 4 * c + rhs, (m, r1, r2, c1, c2)
            cases += 1; tight += k1 + k2 == 4 * c + rhs
    assert K(True, 'a', 'a') == -1
    print('Lemma 1 table:', cases, 'cases hold,', tight, 'with equality')


def flip_table():
    rows = {('a', 'b'): (1, 2, 0), ('a', '*'): (0, 2, 0), ('*', 'b'): (2, 1, 0),
            ('a', 'a'): (0, 2, -1), ('b', 'b'): (2, 0, -1), ('*', '*'): (1, 1, 0)}
    K = lambda p, r: rows[p]['ab*'.index(r)]
    for (m, mm) in rows:
        for r in 'ab': assert (m != r) + opposite(mm, r) <= K((m, mm), r)
    n = 0
    for (m, mm) in rows:
        for r1, r2 in itertools.product('ab*', repeat=2):
            p1, p2 = (join(m, r2), join(mm, r2)), (join(m, r1), join(mm, r1))
            assert p1 in rows and p2 in rows
            assert K(p1, r1) + K(p2, r2) <= 4 * opposite(r1, r2) + K((m, mm), join(r1, r2)); n += 1
    for c, tab in ((2, {'a': (0, 1, -1), 'b': (1, 0, -1), '*': (0, 0, 0)}),):          # d <= 2v
        T = lambda m, r: tab[m]['ab*'.index(r)]
        for m in 'ab*':
            for r in 'ab': assert opposite(m, r) <= T(m, r)
            for r1, r2 in itertools.product('ab*', repeat=2):
                assert T(join(m, r2), r1) + T(join(m, r1), r2) <= c * opposite(r1, r2) + T(m, join(r1, r2))
        # root leaf i of colour a adds (r = b) to d and to v
        for r in 'ab*': assert T('a', r) + (r == 'b') <= 2 * (r == 'b')
    for r, own in (('a', 0), ('b', 2), ('*', 1)):                                         # z + 2d <= 4v
        assert K(('a', 'a'), r) + own <= 4 * (r == 'b')
    print('flip lemma table:', n, 'cases hold; (D) follows')


# ---------------------------------------------------------------- tables
class Tab:
    def __init__(self, path, data=None):
        d = data or json.load(open(path))
        self.d, self.name = d, os.path.basename(path)
        self.L, self.R, self.Q, self.eps = d['L'], d['R'], d['Q'], d['eps']
        self.w = {tuple(int(x) for x in key.split(',')): v for key, v in d['classes'].items()}

    def structure(self):
        """layout promised in section 5"""
        L, R = self.L, self.R
        want = {(i, j) for i in range(-L, R + 1) for j in range(-L, R + 1) if i != j and i * j <= 0}
        assert set(self.w) == want, self.name
        assert self.eps > 0 and len(self.d['g']) == L + R + 1
        assert all(isinstance(x, int) for v in self.w.values() for x in v + self.d['g'] + [self.eps, self.Q])
        for (i, j), v in self.w.items():
            assert len(v) == 5 or (len(v) == 10 and j == -L and i >= 0)
            parts = [v[:5]] + ([v[5:]] if len(v) == 10 else [])
            for p in parts:
                assert p[0] <= 0 and all(x >= 0 for x in p[1:]) and p[0] + p[1] + p[2] >= 0      # signs, (M)
                if i == R: assert p[1] == 0 and p[3] == 0
                if j == R: assert p[2] == 0 and p[4] == 0

    def g(self, i): return self.d['g'][max(-self.L, min(self.R, i)) + self.L]

    def val(self, i, j):
        v = self.w.get((max(-self.L, min(self.R, i)), max(-self.L, min(self.R, j))))
        if v is None: return (0, 0, 0, 0, 0)
        if len(v) == 10 and j < -self.L: return tuple(v[q] + (-self.L - j) * v[q + 5] for q in range(5))
        return tuple(v[:5])


def explicit(tab, k, n, full=True):
    """All conditions for one (k, n) and every class (t, s), 1 <= t, s <= k + R + 3, in integers.
    Larger t or s: alpha = f = 0 (beta = h = 0) there, so every term equals the one at k + R + 3, only s - k grows for t = k.
    Returns the smallest value of (B) times k * (n - 2t + 2) * (n - 2s + 2) as a float quotient."""
    lo, hi = 1 - k, tab.R + 3
    V = {(i, j): tab.val(i, j) for i in range(lo, hi + 2) for j in range(lo, hi + 2)}
    worst = None
    for i in range(lo, hi + 1):
        for j in range(lo, hi + 1):
            l, a, b, f, h = V[i, j]
            t, s = k + i, k + j
            if full:
                if l > 0 or min(a, b, f, h) < 0 or l + a + b < 0: return 'sign/M', i, j
                for di in STEP:
                    for dj in STEP:
                        o = V.get((i + di, j + dj))
                        if o and l + a * di + b * dj + o[0] - o[1] * di - o[2] * dj > 0: return 'P', i, j
            if (f and n < 4 * t + 2) or (h and n < 4 * s + 2): return 'F', i, j
            fin = max([V[i - 1, j + e][3] for e in STEP if (i - 1, j + e) in V] or [0])
            hin = max([V[i + e, j - 1][4] for e in STEP if (i + e, j - 1) in V] or [0])
            dt, ds = (n - 2 * t + 2) if fin else 1, (n - 2 * s + 2) if hin else 1
            if dt <= 0 or ds <= 0: return 'rho', i, j
            plain = tab.g(i) - tab.g(j) + f + h
            if t == k: plain += tab.Q * (s - k)
            if t < k <= s: plain -= tab.eps
            charge = n * l + a * (n - 4 * t + int(n > 4 * t)) + b * (n - 4 * s + int(n > 4 * s))
            total = (k * plain + charge) * dt * ds - k * fin * 2 * t * ds - k * hin * 2 * s * dt
            if total < 0: return 'B', i, j, total / (k * dt * ds * tab.Q)
            if i != j and i * j <= 0:
                q = total / (k * dt * ds * tab.Q)
                worst = q if worst is None else min(worst, q)
    return ('ok', worst)


# polynomials in (x, m): dict (power of x, power of m) -> Fraction
def P(c=0, x=0, m=0): return {q: F(v) for q, v in (((0, 0), c), ((1, 0), x), ((0, 1), m)) if v}
def add(*ps):
    r = {}
    for p in ps:
        for q, v in p.items(): r[q] = r.get(q, 0) + v
    return r
def mul(p, q):
    r = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items(): r[a + c, b + d] = r.get((a + c, b + d), 0) + v * w
    return r
def neg(p): return {q: -v for q, v in p.items()}


def nonneg_x(co):
    """polynomial in x (list) >= 0 for all x >= 0, exactly; subdivides [0, oo) by shifts when a coefficient is negative"""
    def shift(c, a):
        c = list(c)
        for i in range(len(c)):
            for j in range(len(c) - 2, i - 1, -1): c[j] += a * c[j + 1]
        return c
    def on_unit(c, w, depth=0):                              # [0, w] mapped to [0, oo): numerator of c(w y / (1 + y)) (1+y)^deg
        n = len(c) - 1
        out = [F(0)] * (n + 1)
        from math import comb
        for i, v in enumerate(c):
            for r in range(n - i + 1): out[i + r] += v * w ** i * comb(n - i, r)
        if min(out) >= 0: return True
        if depth > 30 or c[0] < 0: return False
        return on_unit(c, w / 2, depth + 1) and on_unit(shift(c, w / 2), w / 2, depth + 1)
    if min(co) >= 0: return True
    a = F(1)
    for _ in range(60):
        if min(shift(co, a)) >= 0: return on_unit(co, a)
        a *= 2
    return False


def all_large(tab, k0=122):
    """every k >= k0, n >= 17k/4 + 12"""
    L, R, Q = tab.L, tab.R, tab.Q
    stat = {'coeff': 0, 'subdiv': 0}
    # (P) does not involve k.  Classes with i <= -L-1 repeat, j <= -L-1 is affine in j
    for i in range(-L - 3, R + 4):
        for j in range(-L - 4, R + 4):
            for di in STEP:
                for dj in STEP:
                    def pv(jj):
                        l, a, b, _, _ = tab.val(i, jj); o = tab.val(i + di, jj + dj)
                        return l + a * di + b * dj + o[0] - o[1] * di - o[2] * dj
                    assert pv(j) <= 0, ('P', i, j, di, dj)
                    if j == -L - 1: assert pv(j - 1) - pv(j) <= 0 and pv(j - 2) - pv(j - 1) == pv(j - 1) - pv(j)
    kk = P(k0, 1)
    n = add(P(12), {q: v * F(17, 4) for q, v in kk.items()})
    delta = lambda i: 1 if F(k0, 4) + 12 - 4 * i > 0 else 0   # n - 4(k+i) = k/4 + 12 - 4i grows with k
    for i in range(-L - 2, R + 3):                              # i < -L-2: only alpha*(n-4t) and rho change, both favourably
        for j in range(-L - 2, R + 3):
            tail = j == -L - 2                                  # stands for j = -L-2-m, m >= 0
            if tail:
                v0, v1 = tab.val(i, j), tab.val(i, j - 1)
                l, a, b, f, h = [P(p, 0, q - p) for p, q in zip(v0, v1)]
                J = P(j, 0, -1)
            else:
                l, a, b, f, h = [P(p) for p in tab.val(i, j)]; J = P(j)
            t, s = add(kk, P(i)), add(kk, J)
            if f: assert F(k0, 4) + 12 - 4 * i >= 2, ('F', i, j)
            if h: assert F(k0, 4) + 12 - 4 * j >= 2, ('F', i, j)
            four = lambda p: {q: -4 * v for q, v in p.items()}
            charge = add(mul(n, l), mul(a, add(n, four(t), P(delta(i)))), mul(b, add(n, four(s), P(delta(j)))))
            plain = add(P(tab.g(i) - tab.g(j)), f, h)
            if i == 0: plain = add(plain, mul(P(Q), J))
            if i < 0 <= j: plain = add(plain, P(-tab.eps))
            def src(idx, di, dj):
                if tail:
                    p, q = tab.val(i + di, j + dj)[idx], tab.val(i + di, j + dj - 1)[idx]
                    q2 = tab.val(i + di, j + dj - 2)[idx]; assert q2 - q == q - p
                    return P(p, 0, q - p)
                return P(tab.val(i + di, j + dj)[idx])
            fs = {tuple(sorted(src(3, -1, e).items())) for e in STEP}
            hs = {tuple(sorted(src(4, e, -1).items())) for e in STEP}
            for fi in fs:
                for hi in hs:
                    fi_, hi_ = dict(fi), dict(hi)
                    two = lambda p: {q: 2 * v for q, v in p.items()}
                    dt = add(n, neg(two(t)), P(2)) if fi_ else P(1)
                    ds = add(n, neg(two(s)), P(2)) if hi_ else P(1)
                    for d in (dt, ds): assert d.get((0, 0), 0) > 0 and min(d.values()) >= 0
                    tot = add(mul(mul(add(mul(kk, plain), charge), dt), ds),
                              neg(mul(mul(mul(kk, fi_), two(t)), ds)), neg(mul(mul(mul(kk, hi_), two(s)), dt)))
                    if all(v >= 0 for v in tot.values()): stat['coeff'] += 1; continue
                    # sufficient: for each power of m the polynomial in x is >= 0
                    top = max(q[1] for q in tot)
                    for pm in range(top + 1):
                        dx = max([q[0] for q in tot if q[1] == pm] or [0])
                        assert nonneg_x([tot.get((e, pm), F(0)) for e in range(dx + 1)]), ('B', i, j, pm)
                    stat['subdiv'] += 1
    return stat


def ceil_frac(a, b): return -(-a // b)


if __name__ == '__main__':
    if sys.argv[2:3] == ['export']:
        z = json.load(open(os.path.join(sys.argv[1], 'tabellen', 'k%02d.json' % int(sys.argv[3]))))
        print(z['k0'], z['L'], z['R'], z['Q'], z['eps']); print(*z['g'])
        for key, v in z['classes'].items(): print(*key.split(','), *v[:5])
        sys.exit()
    lemma1_table(); flip_table()
    folder = os.path.join(sys.argv[1], 'tabellen')
    files = sorted(glob.glob(os.path.join(folder, '*.json')))
    print(len(files), 'tables')
    text = dict(zip(range(2, 28), (11, 16, 21, 26, 31, 35, 40, 45, 50, 54, 58, 63, 68,
                                   73, 77, 82, 86, 90, 94, 99, 103, 107, 112, 116, 121, 125)))   # table in section 1
    bound, cover = {}, {}
    for path in files:
        z = Tab(path); z.structure()
        k0, k1 = z.d['k0'], z.d['k1']
        if k1 == 0:
            print(z.name, 'all k >=', k0, all_large(z, k0)); first = k0
            for k in list(range(k0, k0 + 60)) + [250, 333, 500]:                                  # redundant cross-check
                r = explicit(z, k, ceil_frac(17 * k + 48, 4), full=k < k0 + 3); assert r[0] == 'ok', (k, r)
            continue
        low = []
        for k in range(k0, k1 + 1):
            nk = text[k] if k in text else ceil_frac(17 * k + 48, 4)
            r = explicit(z, k, nk); assert r[0] == 'ok', (z.name, k, r)
            low.append(r[1])
            for n in (nk + 1, nk + 2, nk + 3, nk + 4, nk + 5, nk + 9, nk + 40, 7 * k + 50, 50 * k):   # redundant given (M)
                q = explicit(z, k, n, full=False); assert q[0] == 'ok', (z.name, k, n, q)
            below = explicit(z, k, nk - 1, full=False)[0]
            bound[k] = nk; cover[k] = below
        print(z.name, 'k', k0, '-', k1, 'ok, smallest (B) margin %.2e' % min(low), '| at n-1:', sorted({cover[k] for k in range(k0, k1 + 1)}))
    assert sorted(bound) == list(range(2, first)) and first == 122
    assert all(bound[k] <= bound[k + 1] for k in range(2, 121)) and bound[121] <= ceil_frac(17 * 122 + 48, 4)
    for k in range(2, 28): assert bound[k] <= ceil_frac(17 * k + 48, 4)
    for k in range(2, 122): assert bound[k] <= ceil_frac(9 * k + 10, 2), k
    assert all(9 * k + 10 >= 2 * F(17 * k + 48, 4) for k in range(28, 5000))                       # difference (k - 28)/4 >= 0
    print('monotone in k; 4.5k + 5 suffices for k >= 2')
    # negative control: damaged tables must be rejected
    import copy, random
    rnd = random.Random(43); caught = tried = 0
    for path in files:
        if 'ab' in os.path.basename(path): continue
        base = json.load(open(path)); k = base['k0']
        for _ in range(12):
            d = copy.deepcopy(base); key = rnd.choice(list(d['classes'])); q = rnd.randrange(5)
            d['classes'][key][q] += rnd.choice((-1, 1)) * 300000
            tried += 1; caught += explicit(Tab(path, d), k, text[k])[0] != 'ok'
    print('negative control: %d of %d damaged tables rejected' % (caught, tried))
