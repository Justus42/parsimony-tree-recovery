"""Independent re-check of viele-tausche/BEWEIS.md (PR 88): own state model, own test for "non-negative in w", own
check of the certificates.  Nothing is imported from viele-tausche/.  Needs python-flint."""
import itertools, math, os, tempfile
from fractions import Fraction
from flint import fmpz_poly, fmpq_poly, fmpq

VT = os.environ.get('VT', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'viele-tausche'))   # folder under review
CERTS = os.path.join(tempfile.gettempdir(), 'pr088-certs.jsonl')

Z = fmpz_poly([0, 1]); ONE = fmpz_poly([1]); NIL = fmpz_poly([])
MSG = (1, -1, 0)


# ---------------------------------------------------------------- blocks and pairs of messages
def XY(n):
    """X_n, Y_n from the caterpillar: message counts of a block, by adding leaves one at a time."""
    c = {1: ONE, -1: ONE, 0: NIL}
    for _ in range(n - 1):
        c = {1: c[1] + c[0], -1: c[-1] + c[0], 0: (c[1] + c[-1]) * Z}
    return c[1], c[0]


def fitch(a, b):
    s = {1: 1, -1: 2, 0: 3}
    i = s[a] & s[b]
    return ({1: 1, 2: -1, 3: 0}[i], 0) if i else (0, 1)


def ev(tree, f):
    if isinstance(tree, int):
        return f[tree], 0
    (a, c), (b, d) = ev(tree[0], f), ev(tree[1], f)
    r, e = fitch(a, b)
    return r, c + d + e


CELLS = [(g, h) for g in MSG for h in MSG]


def blk(n):
    x, y = XY(n)
    return {(1, 1): x, (-1, -1): x, (0, 0): y}


# coordinates of an arm: X, Y, q, a, b
BASIS = [{(1, 1): ONE, (-1, -1): ONE}, {(0, 0): ONE},
         {(1, -1): ONE, (-1, 1): ONE, (1, 1): -ONE, (-1, -1): -ONE},
         {(1, 0): ONE, (-1, 0): ONE, (1, 1): -ONE, (-1, -1): -ONE},
         {(0, 1): ONE, (0, -1): ONE, (0, 0): fmpz_poly([-2])}]


def compose(T, S, arms):
    out = {}
    for cs in itertools.product(*[list(a.items()) for a in arms]):
        (r, c), (s, _) = ev(T, [x[0][0] for x in cs]), ev(S, [x[0][1] for x in cs])
        w = Z ** c
        for x in cs:
            w = w * x[1]
        if w:
            out[r, s] = out.get((r, s), NIL) + w
    return out


J = (0, 1)
KINDS = {'A': (((0, 1), 2), ((0, 2), 1)),       # arm on the lower end, it stays at the lower end together with c
         'B': (((1, 0), 2), ((1, 2), 0)),       # arm on the lower end, moves to the upper end
         'C': (((1, 2), 0), ((1, 0), 2))}       # arm on the upper end


def act(kind, sizes, arm):
    if kind == 'gap':
        for d in sizes:
            arm = compose(J, J, [arm, blk(d)])
        return arm
    if kind == 'N':
        a, b, c = map(blk, sizes)
        return compose(J, J, [arm, compose(((0, 1), 2), ((0, 2), 1), [a, b, c])])
    return compose(*KINDS[kind], [arm] + [blk(d) for d in sizes])


def coords(t):
    """back to coordinates; also checks the symmetry and the redundancy"""
    g = lambda *c: t.get(c, NIL)
    q, a, b = g(1, -1), g(1, 0), g(0, 1)
    assert q == g(-1, 1) and a == g(-1, 0) and b == g(0, -1) and g(1, 1) == g(-1, -1)
    return [g(1, 1) + q + a, g(0, 0) + b + b, q, a, b]


def matrix(ops):
    """columns = images of the five basis vectors under the maps in `ops`, applied from left to right"""
    cols = []
    for v in BASIS:
        for k, s in ops:
            v = act(k, s, v)
        cols.append(coords(v))
    return tuple(tuple(tuple(int(x) for x in cols[j][i].coeffs()) for j in range(5)) for i in range(5))


# ---------------------------------------------------------------- Laurent polynomials in u: (fmpq_poly, shift)
Zu = fmpq_poly([fmpq(-1, 2), 0, fmpq(1, 2)])


def lau(p, e):
    p = p if isinstance(p, fmpq_poly) else fmpq_poly(list(p.coeffs()) if isinstance(p, fmpz_poly) else list(p))
    return p(Zu), e


def ladd(F, G, c=1):
    v = min(F[1], G[1])
    x = lambda n: fmpq_poly([0] * n + [1])
    return F[0] * x(F[1] - v) + G[0] * x(G[1] - v) * c, v


def lmul(F, G):
    return F[0] * G[0], F[1] + G[1]


def frac(x):
    x = Fraction(x)
    return fmpq(x.numerator, x.denominator)


# ---------------------------------------------------------------- non-negative as a series in w
_B = {}


def coef(e, k):
    """k! [w^k] u^e = e (3k+e-2)(3k+e-4)...(k+e+2)"""
    key = e, k
    if key not in _B:
        r = 1
        if k:
            r = e
            for m in range(k + e + 2, 3 * k + e, 2):
                r *= m
        _B[key] = r
    return _B[key]


def pos_poly(p, strict=False):
    c = [x for x in p.coeffs()]
    return all(x >= 0 for x in c) and (not strict or (len(c) > 0 and c[0] > 0))


def nonneg(F, strict=False, kmax=3000):
    """(True, k0) proved; (False, k) coefficient k is negative (or zero if strict); (None, k0) undecided.

    Reference is the HIGHEST exponent e1:  g(e) = (3k+e-2)...(k+e+2), g(e-2)/g(e) = (k+e)/(3k+e-2).
    With s = (3k+e1-1)/2, t = (k+e1-1)/2+1:  g(e1)/g(e1-1) = h(s)/h(t), h(s) = Gamma(s+1/2)/Gamma(s), and
    s - 1/4 < h(s)^2 < s^2/(s+1/4)."""
    P, v = F
    if not P:
        return (False, 0) if strict else (True, 0)
    num = [int(c) for c in P.numer().coeffs()]
    ex = [(v + i, c) for i, c in enumerate(num) if c]
    lo, e1 = ex[0][0], ex[-1][0]
    cd = dict(ex)
    k0, done = max(12, 4 - lo), 0
    while True:
        for k in range(done, k0):
            x = sum(c * coef(e, k) for e, c in ex)
            if x < 0 or (strict and x == 0):
                return False, k
        done = k0
        # k = k0 + t
        lin = lambda a, b: fmpz_poly([a * k0 + b, a])
        part = []
        for top in (e1, e1 - 1):
            es = list(range(top, lo - 1, -2))
            N, R = NIL, ONE           # sum c_e e g(e)/g(top) = N / D
            D = ONE
            for i, e in enumerate(es):
                if i:
                    f = lin(3, e + 2 - 2)                      # g(e)/g(e+2) = (k+e+2)/(3k+e)
                    R = R * lin(1, e + 2)
                    D = D * f
                    N = N * f
                N = N + R * (cd.get(e, 0) * e)
            part.append((N, D))
        (N1, D1), (N2, D2) = part
        A, B = N1 * D2, N2 * D1                                 # sign of rho*A + B, rho = g(e1)/g(e1-1)
        s4, t4 = lin(6, 2 * (e1 - 1)), lin(2, 2 * (e1 - 1) + 4)
        ok = False
        if pos_poly(A) and pos_poly(B):
            ok = not strict or pos_poly(A + B, True)
        elif pos_poly(A) and pos_poly(-B):                      # rho^2 > (4s-1)(4t+1)/(4t)^2
            ok = pos_poly(A * A * (s4 - 1) * (t4 + 1) - B * B * t4 * t4, strict)
        elif pos_poly(-A) and pos_poly(B):                      # rho^2 < (4s)^2/((4s+1)(4t-1))
            ok = pos_poly(B * B * (s4 + 1) * (t4 - 1) - A * A * s4 * s4, strict)
        if ok:
            return True, k0
        if k0 >= kmax:
            return None, k0
        k0 = k0 * 2


def nn(F, strict=False):
    return nonneg(F, strict)[0] is True
