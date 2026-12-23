"""States, functionals and exact certificates for exchanges without any distance (BEWEIS.md, sections 2 to 4).

State of a rooted pair on n leaves: (x, y, q, a, b), see viele-tausche/model.py.  In addition the pair carries what
the exchanges made so far contribute to R: if it is closed with a common block of e leaves, then
    R = Phi(e),   F(e) = Phi(e) u^(8-n-e).
Phi(e) is linear in the block, so F(d) = F(d-2) + 2w F(d-3) for d >= 3 (F(0): the block is missing).

A *functional* V = (name, D, L) stands for
    F(D) + (L_x x + L_y y + L_q q + L_a a + L_b b) u^(-n)        (without F(D) if D is None),
L = five Laurent polynomials in u, each a pair (dict exponent -> integer, k) meaning dict / 2^k.
"V >= 0" means: only non-negative coefficients as a power series in w.
F(e) after a word of letters with d leaves has D = d + e, and L collects the contributions of the word.
A *letter* is a common block of size 1, 2 or an exchange (kinds A, B, C, N of viele-tausche/tasks.py).
"""
import math
import os
import sys
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'viele-tausche'))
from certify import _late, ladd, laurent, lmul                                               # noqa: E402
from model import X, Y, add, apply, join_block, mul, triple                                  # noqa: E402
from nonneg import prove                                                                     # noqa: E402
from tasks import exchanges                                                                  # noqa: E402

N0 = 3                                  # smallest number of leaves of a pair with an exchange
SQ3 = 3 ** .5
ZERO = ({}, 0)
INFLATION = 80                          # units of 1/64


def product(sizes):
    r = [1]
    for d in sizes:
        r = mul(r, X(d))
    return r


# ---------- letters and functionals ----------
def letters():
    """(name, 5x5 matrix of Laurent polynomials including u^-d, leaves d, kind or None)"""
    out, seen = [], set()
    for name, M, d in [('%d' % g, join_block(g), g) for g in (1, 2)] + exchanges():
        kind = (name[0], sorted(int(c) for c in name[1:])) if len(name) > 1 else None
        key = str((M, kind and (product(kind[1]), name[0] == 'N')))
        if key not in seen:             # exchanges with the same effect only once
            seen.add(key)
            out.append((name, [[laurent(p, -d) for p in row] for row in M], d, kind))
    return out


LETTERS = letters()


def contribution(kind, e):
    """X_a X_b X_c P(U) u^(8-e) of an exchange, on (x, y, q, a, b); e = leaves of the onward arm"""
    name, sizes = kind
    A, B = (laurent(mul(product(sizes), p), 8 - e) for p in (X(e), Y(e)))
    m = lambda p: ({i: -v for i, v in p[0].items()}, p[1])
    if name != 'N':
        return [A, ZERO, m(A), m(A), ZERO]                           # onward arm is one of the three common arms
    S = ladd(A, B)                                                   # onward arm belongs to U
    return [S, A, m(S), m(B), m(A)]


def pull(V, letter):
    """V after the letter, as a functional of the state before it"""
    (vname, D, L), (name, M, d, kind) = V, letter
    new = [ZERO] * 5
    for i in range(5):
        for j in range(5):
            if L[i][0] and M[i][j][0]:
                new[j] = ladd(new[j], lmul(L[i], M[i][j]))
    if D is None:
        return (name + ' ' + vname, None, new)
    if kind:                                                         # contribution() refers to n + d leaves: u^-d
        new = [ladd(p, ({e - d: v for e, v in q[0].items()}, q[1])) for p, q in zip(new, contribution(kind, D))]
    return (name + ' ' + vname, D + d, new)


F = [('F%d' % e, e, [ZERO] * 5) for e in (0, 1, 2)]


def inflate(V, num, bits=6):
    """the disturbance q, a, b enters num/2^bits times as strongly (a new, stronger condition; never used unproved)"""
    return ('[%s]' % V[0], V[1], V[2][:2] + [({e: v * num for e, v in p.items()}, k + bits) for p, k in V[2][2:]])


def key(V):
    """equal keys = equal functionals"""
    out = [V[1]]
    for p, k in V[2]:
        p = {e: v for e, v in p.items() if v}
        s = min([k] + [(v & -v).bit_length() - 1 for v in p.values()]) if p else k
        out.append((k - s, tuple(sorted((e, v >> s) for e, v in p.items()))))
    return tuple(out)


def trivial(V):
    """no exchange involved: V = F(D), a non-negative combination of F(0), F(1), F(2)"""
    return not any(p for p, _ in V[2])


@lru_cache(None)
def reduce_block(D):
    """F(D) = sum_e c_e(w) F(e), e = 0, 1, 2; returns the three polynomials c_e in w"""
    if D < 3:
        return tuple((1,) if e == D else () for e in range(3))
    return tuple(tuple(add(list(p), [0] + [2 * c for c in q])) for p, q in zip(reduce_block(D - 2), reduce_block(D - 3)))


def bound(letter, sign, W, C, bits=10):
    """( C(u) Y_n - sign * letter ) u^(W-n) >= 0,  C = {exponent: integer} in units of 2^-bits"""
    L = [ZERO] * 5
    L[1] = ({e + W: c for e, c in C.items() if c}, bits)
    L['xyqab'.index(letter)] = ({W: -sign}, 0)
    return ('%s%s@%d' % (letter, '+-'[sign < 0], W), None, L)


STARTS = [(triple(a, b, c), (a, b, c), a + b + c) for a in (1, 2) for b in (1, 2) for c in (1, 2)]


def main_part(V, n):
    """(L_x X_n + L_y Y_n) u^-n"""
    r = ZERO
    for L, p in zip(V[2], (X(n), Y(n))):
        if L[0]:
            r = ladd(r, lmul(L, laurent(p, -n)))
    return r


def holds_on_start(V, start):
    """exact; the first exchange contributes X_a X_b X_c X_e"""
    v, sizes, n = start
    r = laurent(mul(product(sizes), X(V[1])), 8 - V[1] - n) if V[1] is not None else ZERO
    for L, p in zip(V[2], v):
        if L[0] and p:
            r = ladd(r, lmul(L, laurent(p, -n)))
    return prove(r[0]) is not None


# ---------- floating point: proposals for certificates ----------
ROWS = list(range(33)) + [35, 38, 42, 47, 53, 60, 70, 82, 97, 120, 150, 200, 300]
NR = len(ROWS) + 1
COARSE = [i for i, k in enumerate(ROWS) if k < 14 or k in (16, 19, 23, 28, 35, 47, 60, 97)] + [NR - 1]
FINE = list(range(NR))
LOW, HIGH = -160, 80
FU = np.array([[_late(k, e) for k in ROWS] + [e * SQ3 ** (e - 1)] for e in range(LOW, HIGH)]).T   # u^e: damped
# coefficients, then the slope at u = sqrt(3) (sign of the late coefficients)


def _coef(L, shift=0):
    if not L[0]:
        return np.zeros(NR)
    e = np.fromiter(L[0], dtype=int, count=len(L[0]))
    return FU[:, e + shift - LOW] @ np.array([math.ldexp(v, -L[1]) for v in L[0].values()])


@lru_cache(None)
def _wpow(s):
    return laurent([0] * s + [1], -3 * s)


@lru_cache(100000)
def _cached(key):
    V, n = _cached.table[key[0]], key[1]
    return main_part(V, n)


_cached.table = {}


def _main(V, n):
    if V[0] not in _cached.table:
        _cached.table[V[0]] = V
    return _cached((V[0], n)) if _cached.table[V[0]] == V else main_part(V, n)


def _program(t, H, B, ext, delta, rows, n0):
    """t = sum_h c_h(w) h + sum_e c_e(w) F(e) + sum_b m_b(u) b + residual(X_n, Y_n)"""
    D, var = t[1], []
    if D is not None:
        var = [(i, s) for i, h in enumerate(H) for s in range(D // 2 + 1)
               if all(len(p) + s <= len(q) for p, q in zip(reduce_block(h[1]), reduce_block(D)) if p)]
    hl = [[lmul(p, _wpow(s)) if p[0] and s else p for p in H[i][2]] for i, s in var]
    every = [e for L in [t[2]] + hl for p in L[2:] for e in p[0]]
    lo, hi = (min(every), max(every)) if every else (0, 0)
    bl = [[(j, e, math.ldexp(v, -b[2][j][1])) for j in (2, 3, 4) for e, v in b[2][j][0].items()] for b in B]
    bvar = []
    for i, terms in enumerate(bl):
        low, high = min(e for _, e, _ in terms), max(e for _, e, _ in terms)
        bvar += [(i, e) for e in range(lo - ext - low, max(hi + 1 - high, lo - low + 3))]
    nv, nb = len(var), len(bvar)
    N, index, eq = nv + 2 * nb, {}, []
    for c, L in enumerate(hl):
        for j in (2, 3, 4):
            for g, v in L[j][0].items():
                eq.append((index.setdefault((j, g), len(index)), c, math.ldexp(v, -L[j][1])))
    for c, (i, e) in enumerate(bvar):
        for j, g, v in bl[i]:
            k = index.setdefault((j, e + g), len(index))
            eq += [(k, nv + c, v), (k, nv + nb + c, -v)]
    rhs = [(index.setdefault((j, g), len(index)), math.ldexp(v, -t[2][j][1])) for j in (2, 3, 4) for g, v in t[2][j][0].items()]
    Aeq, be = np.zeros((len(index), N)), np.zeros(len(index))
    for r, c, v in eq:
        Aeq[r, c] += v
    for r, v in rhs:
        be[r] = v
    A, b = [], []
    if D is not None:                                                # coefficients of the multipliers of F(e)
        for e in range(3):
            q = reduce_block(D)[e]
            M = np.zeros((len(q), N))
            for c, (i, s) in enumerate(var):
                for k, v in enumerate(reduce_block(H[i][1])[e]):
                    M[k + s, c] += v
            A.append(M)
            b.append(np.array(q, dtype=float))
    be_ = np.array([e for _, e in bvar], dtype=int)
    bi = np.array([i for i, _ in bvar], dtype=int)
    for i in range(len(B)):                                          # multipliers of the bounds
        M, c = np.zeros((NR, N)), np.flatnonzero(bi == i)
        M[:, nv + c], M[:, nv + nb + c] = -FU[:, be_[c] - LOW], FU[:, be_[c] - LOW]
        A.append(M[rows])
        b.append(np.full(len(rows), -delta))
    for n in (n0, n0 + 1, n0 + 2):                                   # residual
        M = np.zeros((NR, N))
        for c, (i, s) in enumerate(var):
            p = _main(H[i], n)
            M[:, c] = _coef(lmul(p, _wpow(s)) if s and p[0] else p)
        mains = [_main(x, n) for x in B]
        for c, (i, e) in enumerate(bvar):
            v = _coef(mains[i], e)
            M[:, nv + c], M[:, nv + nb + c] = v, -v
        use = rows if D is not None else rows[1:]                    # Y_n has no constant term
        A.append(M[use])
        b.append(_coef(main_part(t, n))[use] - delta)
    r = linprog(np.r_[np.full(nv, 1e-3), np.ones(2 * nb)], A_ub=np.vstack(A), b_ub=np.concatenate(b), A_eq=Aeq, b_eq=be,
                bounds=(0, None), method='highs', options={'time_limit': 20.})
    if r.status:
        return None
    m = [{} for _ in B]
    for c, (i, e) in enumerate(bvar):
        v = r.x[nv + c] - r.x[nv + nb + c]
        if v:
            m[i][e] = v
    return [(H[i], s, r.x[c]) for c, (i, s) in enumerate(var) if r.x[c] > 1e-9], m


# ---------- exact ----------
BITS = 40


def verify(t, B, hyps, m, n0=N0):
    """Exact.  hyps = [(h, s, c)]: c / 2^BITS * w^s times h, c >= 0; m = multipliers of the bounds, {exponent: integer}
    / 2^BITS; B may contain any functionals without F, but for each of q, a, b also a bound on this letter
    alone; the multiplier of the first such bound is recomputed from the identity."""
    D = t[1]
    if any(c < 0 for _, _, c in hyps) or (D is None and hyps):
        return False
    for e in range(3 if D is not None else 0):                       # multipliers of F(e), polynomials in w
        rest = [c << BITS for c in reduce_block(D)[e]]
        for h, s, c in hyps:
            rest = add(rest, [0] * s + [c * v for v in reduce_block(h[1])[e]], -1)
        if any(c < 0 for c in rest):
            return False
    factor = [({e: v * c for e, v in _wpow(s)[0].items()}, _wpow(s)[1] + BITS) for _, s, c in hyps]
    m = [(dict(x), BITS) for x in m]
    for j in (2, 3, 4):
        first = next(i for i, b in enumerate(B) if [k for k in (2, 3, 4) if b[2][k][0]] == [j] and len(b[2][j][0]) == 1)
        rest = t[2][j]
        for (h, _, _), f in zip(hyps, factor):
            if h[2][j][0]:
                rest = ladd(rest, lmul(f, h[2][j]), -1)
        for i, b in enumerate(B):
            if i != first and m[i][0] and b[2][j][0]:
                rest = ladd(rest, lmul(m[i], b[2][j]), -1)
        (W, c), = B[first][2][j][0].items()                          # this bound contains c * letter * u^W, c = +-1
        assert c in (1, -1) and B[first][2][j][1] == 0
        m[first] = ({e - W: c * v for e, v in rest[0].items()}, rest[1])
    if any(prove(x[0]) is None for x in m):
        return False
    for n in (n0, n0 + 1, n0 + 2):
        res = main_part(t, n)
        for (h, _, _), f in zip(hyps, factor):
            p = main_part(h, n)
            if p[0]:
                res = ladd(res, lmul(f, p), -1)
        for b, x in zip(B, m):
            if x[0]:
                res = ladd(res, lmul(x, main_part(b, n)), -1)
        if prove(res[0]) is None:
            return False
    return True


def certify(t, H, B, deltas=(1e-4, 1e-6), exts=(3, 5), n0=N0):
    """(True, names of the functionals used) if 'bounds B, F(e) >= 0 and all h >= 0 imply t >= 0'
    has been proved exactly for all states with at least n0 leaves"""
    for delta in deltas:
        for ext in exts:
            for rows in (COARSE, FINE):
                r = _program(t, H, B, ext, delta, rows, n0)
                if r is None:
                    break
                hyps = [(h, s, math.floor(c * 2 ** BITS)) for h, s, c in r[0]]
                if verify(t, B, hyps, [{e: round(v * 2 ** BITS) for e, v in x.items()} for x in r[1]], n0):
                    return True, [h[0] for h, _, _ in hyps]
    return False, []
