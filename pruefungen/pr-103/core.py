"""Own model for ohne-abstand/ (PR 103).  Nothing is imported from the folders under review or from earlier reviews.

Rooted pair (T', S'): table {(T-message, S-message): polynomial in z}, messages are Fitch sets 1, 2, 3 (3 = both states).
Coordinates of a table: x = #(T=1), y = #(T=3), q = #(1,2), a = #(1,3), b = #(3,1).
Laurent polynomials in u: (p, lo, s) = p(u) u^lo / 2^s with p an fmpz_poly.   z = (u^2-1)/2, u^2 = 1 + 2 w u^3.

Test "all coefficients in w are >= 0": with v = 2w every Laurent polynomial in u is A(v) + B(v) u + C(v) u^2
(u^3 = (u^2-1)/v, 1/u = u - v u^2).  With b_k = [w^k]u, c_k = [w^k]u^2 one has b_(k-1) = c_k (k+2)/(6(3k-2)),
c_(k-1) = b_k 2k/(3k-1), and c_k/b_k = 2 h((3k+1)/2)/h((k+3)/2), h(s) = Gamma(s+1/2)/Gamma(s),
s - 1/4 < h(s)^2 < s^2/(s+1/4).  So the k-th coefficient is E(k) b_k + O(k) c_k with rational E, O."""
import itertools
from functools import lru_cache
from math import factorial
from flint import fmpq, fmpq_poly, fmpz_poly

Z0, Z1, Zz = fmpz_poly([]), fmpz_poly([1]), fmpz_poly([0, 1])


# ---------------------------------------------------------------- polynomials in u
def mono(n):
    return fmpz_poly([0] * n + [1])


def mk(d, s=0):
    """from {exponent: integer} / 2^s"""
    d = {e: c for e, c in d.items() if c}
    if not d:
        return Z0, 0, 0
    lo = min(d); p = [0] * (max(d) - lo + 1)
    for e, c in d.items():
        p[e - lo] = c
    return fmpz_poly(p), lo, s


def ad(F, G, c=1):
    if not G[0] or not c:
        return F
    if not F[0]:
        return G[0] * c, G[1], G[2]
    lo, s = min(F[1], G[1]), max(F[2], G[2])
    return F[0] * mono(F[1] - lo) * 2 ** (s - F[2]) + G[0] * mono(G[1] - lo) * (c * 2 ** (s - G[2])), lo, s


def mu(F, G):
    return F[0] * G[0], F[1] + G[1], F[2] + G[2]


def up(e, c=1, s=0):
    return fmpz_poly([c]), e, s


@lru_cache(None)
def _z(j):
    return fmpz_poly([-1, 0, 1]) ** j


def inz(p, e=0):
    """p(z) u^e"""
    c = p.coeffs(); k = max(len(c) - 1, 0); r = Z0
    for j, x in enumerate(c):
        r += _z(j) * (x * 2 ** (k - j))
    return r, e, k


NIL = (Z0, 0, 0)


# ---------------------------------------------------------------- non-negativity
@lru_cache(None)
def base(e):
    """u^e = (A, B, C, l): (A + B u + C u^2) v^-l"""
    if 0 <= e <= 2:
        return tuple(Z1 if i == e else Z0 for i in range(3)) + (0,)
    v = fmpz_poly([0, 1])
    if e > 2:
        A, B, C, l = base(e - 1)
        return -C, A * v, B * v + C, l + 1
    A, B, C, l = base(e + 1)
    return B, C + A, -v * A, l


N_ = 1700
_b = [fmpq(1)]; _c = [fmpq(1)]
for _k in range(1, 40):
    x = y = 1
    for i in range(1, _k):
        x *= 3 * _k + 1 - 2 * i; y *= 3 * _k + 2 - 2 * i
    _b.append(fmpq(x, factorial(_k))); _c.append(fmpq(2 * y, factorial(_k)))
for _k in range(2, 40):                                  # the two recursions against the product formula
    assert _b[_k - 1] == _c[_k] * fmpq(_k + 2, 6 * (3 * _k - 2)) and _c[_k - 1] == _b[_k] * fmpq(2 * _k, 3 * _k - 1)
for _k in range(40, N_):
    _b.append(_c[_k - 1] * fmpq(3 * _k - 1, 2 * _k)); _c.append(_b[_k - 1] * fmpq(6 * (3 * _k - 2), _k + 2))
_t = fmpq_poly(_b[:60]); _t2 = fmpq_poly(_c[:60])        # u*u = u^2 and u^2 = 1 + 2w u^3 to order 60
assert (_t * _t).coeffs()[:60] == _t2.coeffs() and [fmpq(1)] + [2 * c for c in (_t * _t2).coeffs()[:59]] == _t2.coeffs()
# in v = 2w: divide by 2^k
_bs = [c / 2 ** k for k, c in enumerate(_b)]; _cs = [c / 2 ** k for k, c in enumerate(_c)]


@lru_cache(None)
def ser(n):
    return fmpq_poly(_bs[:n]), fmpq_poly(_cs[:n])


def series(F, n):
    """first n coefficients in v = 2w (same signs as in w), after division by the lowest power of v; and the parts"""
    p, lo, s = F
    ps = [(base(lo + i), c) for i, c in enumerate(p.coeffs()) if c]
    L = max(b[3] for b, _ in ps)
    A = B = C = Z0
    for (a, b, c, l), x in ps:
        m = mono(L - l) * x
        A += a * m; B += b * m; C += c * m
    j = min(next((i for i, x in enumerate(P.coeffs()) if x), 10 ** 9) for P in (A, B, C))
    A, B, C = (fmpz_poly(P.coeffs()[j:]) for P in (A, B, C))
    U, V = ser(n)
    r = (fmpq_poly(A.coeffs()) + fmpq_poly(B.coeffs()) * U + fmpq_poly(C.coeffs()) * V).coeffs()[:n]
    series.shift = L - j                                 # r[i] belongs to v^(i-shift)
    return r + [fmpq(0)] * (n - len(r)), A, B, C


def wcoef(F, n):
    """coefficients of w^0 .. w^(n-1), each divided by 2^k"""
    if not F[0]:
        return [fmpq(0)] * n
    r = series(F, n)[0]; s = series.shift
    if s > 0:
        r = series(F, n + s)[0]
        assert not any(r[:s])
        return r[s:s + n]
    return ([fmpq(0)] * -s + r)[:n]


def sgn(P):
    c = P.coeffs()
    return 0 if not c else 1 if all(x >= 0 for x in c) else -1 if all(x <= 0 for x in c) else None


def nonneg(F, kmax=1600):
    """True (proved), False (a negative coefficient found), None (undecided)"""
    if not F[0]:
        return True
    n = 32
    r, A, B, C = series(F, n)
    J = max(len(B), len(C)); n = max(32, J + 3, len(A) + 1)
    if n > 32:
        r = series(F, n)[0]
    while True:
        if any(x < 0 for x in r):
            return False
        # tail k = n + t, t >= 0;  coefficient (in w) = sum_j 2^j (B_j b_(k-j) + C_j c_(k-j))
        lin = lambda a, b: fmpz_poly([a * n + b, a])
        parts = []
        for first, second in ((B, C), (C, B)):           # reference b_k, then reference c_k
            isb = first is B
            num = Z0; R = Z1; D = Z1
            for j in range(J):
                P = (first if j % 2 == 0 else second)
                x = int(P[j]) * 2 ** j if j < len(P) else 0
                if j:                                    # step from index k-j+1 to k-j
                    if (j % 2 == 1) == isb:              # b_m -> c_(m-1), m = k-j+1: 2m/(3m-1)
                        f, g = lin(2, 2 - 2 * j), lin(3, 2 - 3 * j)
                    else:                                # c_m -> b_(m-1): (m+2)/(6(3m-2))
                        f, g = lin(1, 3 - j), lin(18, 6 - 18 * j)
                    R = R * f; D = D * g; num = num * g
                num += R * x
            parts.append((num, D))
        (E, DE), (O, DO) = parts
        X, Y = E * DO, O * DE                            # sign of X + rho Y, rho = c_k/b_k = 2h(s)/h(t)
        sx, sy = sgn(X), sgn(Y)
        s4, t4 = lin(6, 2), lin(2, 6)
        ok = False
        if sx is not None and sy is not None:
            if sx >= 0 and sy >= 0:
                ok = True
            elif sy >= 0:                                # rho^2 > 4 (s-1/4)(t+1/4)/t^2 = 4 (s4-1)(t4+1)/t4^2
                ok = (sgn(Y * Y * 4 * (s4 - 1) * (t4 + 1) - X * X * t4 * t4) or 0) >= 0 and sgn(Y * Y * 4 * (s4 - 1) * (t4 + 1) - X * X * t4 * t4) is not None
            elif sx >= 0:                                # rho^2 < 4 s4^2/((s4+1)(t4-1))
                ok = (sgn(X * X * (s4 + 1) * (t4 - 1) - Y * Y * 4 * s4 * s4) or 0) >= 0 and sgn(X * X * (s4 + 1) * (t4 - 1) - Y * Y * 4 * s4 * s4) is not None
        if ok:
            return True
        if n >= kmax:
            return None
        n = min(kmax, 2 * n)
        r = series(F, n)[0]


# ---------------------------------------------------------------- trees and tables
def meet(a, b):
    return (a & b, 0) if a & b else (a | b, 1)


def run(t, f):
    if isinstance(t, int):
        return f[t], 0
    (a, c), (b, d) = run(t[0], f), run(t[1], f)
    m, e = meet(a, b)
    return m, c + d + e


@lru_cache(None)
def XY(d):
    """message counts of a block with d >= 1 leaves, from a caterpillar; d = 0: missing (message 3, weight 1)"""
    if d == 0:
        return Z0, Z1
    x, y = Z1, Z0
    for _ in range(d - 1):
        x, y = x + y, x * Zz * 2
    return x, y


def blk(d):
    x, y = XY(d)
    return {(1, 1): x, (2, 2): x, (3, 3): y}


UNIT = [{(1, 1): Z1, (2, 2): Z1}, {(3, 3): Z1},                                        # x, y
        {(1, 2): Z1, (2, 1): Z1, (1, 1): -Z1, (2, 2): -Z1},                             # q
        {(1, 3): Z1, (2, 3): Z1, (1, 1): -Z1, (2, 2): -Z1},                             # a
        {(3, 1): Z1, (3, 2): Z1, (3, 3): Z1 * -2}]                                      # b


def glue(T, S, arms):
    out = {}
    for cs in itertools.product(*[[(k, v) for k, v in a.items() if v] for a in arms]):
        (r, c), (s, _) = run(T, [k[0] for k, _ in cs]), run(S, [k[1] for k, _ in cs])
        w = Zz ** c
        for _, v in cs:
            w = w * v
        out[r, s] = out.get((r, s), Z0) + w
    return out


def coords(t):
    g = lambda *k: t.get(k, Z0)
    assert g(1, 2) == g(2, 1) and g(1, 3) == g(2, 3) and g(3, 1) == g(3, 2) and g(1, 1) == g(2, 2)
    return [g(1, 1) + g(1, 2) + g(1, 3), g(3, 3) + g(3, 1) * 2, g(1, 2), g(1, 3), g(3, 1)]


def gain(T, T1, S, arms):
    """(Delta(T,S) - Delta(T,T1)) / (2z(1-z)): sum z^cost(T) (cost(S) - cost(T1)); T uses T-messages, T1 and S the S-messages"""
    H = Z0
    for cs in itertools.product(*[[(k, v) for k, v in a.items() if v] for a in arms]):
        g, h = [k[0] for k, _ in cs], [k[1] for k, _ in cs]
        d = run(S, h)[1] - run(T1, h)[1]
        if d:
            w = Zz ** run(T, g)[1] * d
            for _, v in cs:
                w = w * v
            H += w
    q, r = divmod(H, fmpz_poly([0, 2, -2]))
    assert not r
    return q


# letters: U is arm 0, blocks 1.., the rest of the path is E.  (tree T', tree S')
KIND = {'A': (((0, 1), 2), ((0, 2), 1)), 'B': (((1, 0), 2), ((1, 2), 0)), 'C': (((1, 2), 0), ((1, 0), 2)),
        'N': ((0, ((1, 2), 3)), (0, ((1, 3), 2)))}
RB = [{(1, 1): Z1, (2, 2): Z1}, {(3, 3): Z1}]            # rest of the path sends 1 or 2 / sends 3


class Letter:
    def __init__(self, name):
        self.name = name
        self.sizes = [int(c) for c in name if c.isdigit()]
        self.d = sum(self.sizes)
        self.ex = name[0] in KIND
        T, S = KIND[name[0]] if self.ex else ((0, 1), (0, 1))
        self.T, self.S = T, S
        bl = [blk(s) for s in self.sizes]
        cols = [coords(glue(T, S, [v] + bl)) for v in UNIT]
        self.M = [[cols[j][i] for j in range(5)] for i in range(5)]
        self.Mu = [[inz(p, -self.d) for p in r] for r in self.M]
        n = len(bl) + 1
        # contribution = X_E * C[0][j] + Y_E * C[1][j] on the coordinate j of the state before
        self.C = [[gain((T, n), (T, n), (S, n), [v] + bl + [r]) for v in UNIT] for r in RB] if self.ex else None
        self._c = {}

    def contr(self, D):
        if D not in self._c:
            x, y = XY(D)
            self._c[D] = [inz(self.C[0][j] * x + self.C[1][j] * y, 8 - D - self.d) for j in range(5)]
        return self._c[D]

    def act(self, v):
        return [sum((self.M[i][j] * v[j] for j in range(5)), Z0) for i in range(5)]


BLOCKS = ['1', '2', '3']
EXCH = [k + ''.join(map(str, s)) for k in 'ABC' for s in itertools.product((1, 2), repeat=2)] + ['N%d%d%d' % s for s in itertools.product((1, 2), repeat=3)]
L = {n: Letter(n) for n in BLOCKS + EXCH}


# functional V = (D, [five Laurent polynomials]) :  F(D) + (sum L_i state_i) u^-n      (D None: no F)
def after(V, l):
    """V after the letter, on the state before it"""
    D, K = V; l = L[l]; out = []
    for j in range(5):
        r = NIL
        for i in range(5):
            if K[i][0] and l.Mu[i][j][0]:
                r = ad(r, mu(K[i], l.Mu[i][j]))
        if D is not None and l.ex:
            r = ad(r, l.contr(D)[j])
        out.append(r)
    return (None if D is None else D + l.d), out


def same(V, W):
    return V[0] == W[0] and all(not ad(p, q, -1)[0] for p, q in zip(V[1], W[1]))


@lru_cache(None)
def split(D):
    """F(D) = sum c_e(w) F(e), e = 0, 1, 2"""
    if D < 3:
        return [fmpz_poly([1] if e == D else []) for e in range(3)]
    return [p + fmpz_poly([0, 2]) * q for p, q in zip(split(D - 2), split(D - 3))]


def main_part(V, n):
    x, y = XY(n)
    return ad(mu(V[1][0], inz(x, -n)), mu(V[1][1], inz(y, -n)))


STARTS = []
for _s in itertools.product((1, 2), repeat=3):
    _t = (((0, 1), 2), ((0, 2), 1))
    _bl = [blk(x) for x in _s]
    _c = [gain((_t[0], 3), (_t[0], 3), (_t[1], 3), _bl + [r]) for r in RB]
    STARTS.append((sum(_s), coords(glue(_t[0], _t[1], _bl)), _c, _s))


def on_start(V, st):
    n, v, c, _ = st
    r = NIL
    if V[0] is not None:
        x, y = XY(V[0]); r = inz(c[0] * x + c[1] * y, 8 - n - V[0])
    for i in range(5):
        if V[1][i][0]:
            r = ad(r, mu(V[1][i], inz(v[i], -n)))
    return nonneg(r)
