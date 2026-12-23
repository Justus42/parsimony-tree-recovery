"""Extended states and exact certificates for exchanges without any distance (BEWEIS.md, sections 2 to 4).

State of a rooted pair on n leaves: (x, y, q, a, b), see viele-tausche/model.py.  In addition the pair carries what
the exchanges made so far contribute to R: if it is closed with a common block of e leaves, then
    R = Phi(e),   F = R u^(8-n-e).
Phi(e) is linear in the block, so F(d) = F(d-2) + 2w F(d-3) for d >= 3 (F(0): the block is missing).

A *functional* V = (name, L, D) stands for   ( Phi(D) + L_x x + L_y y + L_q q + L_a a + L_b b ) u^(8-D-n) ,
L = 5 polynomials in z, stored as integers in units of 1/DEN.  "V >= 0" means: only non-negative coefficients as a power series in w.
If V is F(e) after a word of letters with d leaves in total, then D = d + e and L collects the contributions of the word.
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
DEN = 64


def neg(p):
    return [-c for c in p]


def product(sizes):
    r = [1]
    for d in sizes:
        r = mul(r, X(d))
    return r


# ---------- letters and functionals ----------
def letters():
    """(name, 5x5 matrix, leaves, kind or None)"""
    out, seen = [('%d' % g, join_block(g), g, None) for g in (1, 2)], set()
    for name, M, d in exchanges():
        s = sorted(int(c) for c in name[1:])
        key = str((M, product(s), name[0] == 'N'))
        if key not in seen:             # exchanges with the same effect only once
            seen.add(key)
            out.append((name, M, d, (name[0], s)))
    return out


LETTERS = letters()


def contribution(kind, e):
    """DEN * X_a X_b X_c P(U) of an exchange as 5 polynomials on (x, y, q, a, b); e = leaves of the onward arm"""
    name, sizes = kind
    A, B = ([DEN * c for c in mul(product(sizes), p)] for p in (X(e), Y(e)))
    if name != 'N':
        return [A, [], neg(A), neg(A), []]                           # onward arm is one of the three common arms
    S = add(A, B)                                                    # onward arm belongs to U
    return [S, A, neg(S), neg(B), neg(A)]


def pull(V, letter):
    """V after the letter, as a functional of the state before it"""
    (vname, L, D), (name, M, d, kind) = V, letter
    new = [[] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            new[j] = add(new[j], mul(L[i], M[i][j]))
    if kind:
        new = [add(p, q) for p, q in zip(new, contribution(kind, D))]
    return (name + ' ' + vname, new, D + d)


F = [('F%d' % e, [[] for _ in range(5)], e) for e in (0, 1, 2)]


def inflate(V, theta):
    """the disturbance q, a, b enters theta times as strongly; a stronger condition than V >= 0 (never used unproved)"""
    return ('[%s]' % V[0], V[1][:2] + [[round(theta * c) for c in p] for p in V[1][2:]], V[2])


def from_word(word):
    """'A11 2 F1' = F(1) after the exchange A11 and then the block 2"""
    *names, last = word.split()
    V = next(f for f in F if f[0] == last)
    for name in reversed(names):
        V = pull(V, next(x for x in LETTERS if x[0] == name))
    return V


def trivial(V):
    """no exchange involved: V = F(D), a non-negative combination of F(0), F(1), F(2)"""
    return not any(any(p) for p in V[1])


@lru_cache(None)
def reduce_block(D):
    """F(D) = sum_e c_e(w) F(e), e = 0, 1, 2; returns the three polynomials c_e in w"""
    if D < 3:
        return tuple((1,) if e == D else () for e in range(3))
    return tuple(tuple(add(list(p), [0] + [2 * c for c in q])) for p, q in zip(reduce_block(D - 2), reduce_block(D - 3)))


def ball(constants):
    """bounds (C/1024 Y_n -+ s) u^(W-n) >= 0 as (letter index, sign, W, C); order: W = 1, 2; q, a, b; +, -"""
    it = iter(constants)
    return [(j, g, W, next(it)) for W in (1, 2) for j in (2, 3, 4) for g in (1, -1)]


STARTS = []                                                          # (state, Phi as function of e, n)
for _a in (1, 2):
    for _b in (1, 2):
        for _c in (1, 2):
            STARTS.append((triple(_a, _b, _c), (_a, _b, _c), _a + _b + _c))


def holds_on_start(V, start):
    """exact; the first exchange contributes X_a X_b X_c X_e"""
    v, sizes, n = start
    p = [DEN * c for c in mul(product(sizes), X(V[2]))]
    for r, s in zip(V[1], v):
        p = add(p, mul(r, s))
    return prove(laurent(p, 8 - V[2] - n)[0]) is not None


# ---------- floating point: proposals for certificates ----------
ROWS = list(range(14)) + [16, 19, 23, 28, 35, 45, 60, 90]
NR = len(ROWS) + 1


@lru_cache(None)
def _fu(e):
    """damped coefficients of u^e, then the slope at u = sqrt(3) (sign of the late coefficients)"""
    return np.array([_late(k, e) for k in ROWS] + [e * SQ3 ** (e - 1)])


@lru_cache(None)
def _binom(j):
    return [math.comb(j, i) * (-1.) ** (j - i) / 2. ** j for i in range(j + 1)]


def _laur(p, e):
    r = {}
    for j, c in enumerate(p):
        if c:
            for i, b in enumerate(_binom(j)):
                r[2 * i + e] = r.get(2 * i + e, 0) + c * b
    return r


def _coef(p, e):
    return sum((v * _fu(g) for g, v in _laur(p, e).items()), np.zeros(NR))


def _main(V, n):
    return add(mul(V[1][0], X(n)), mul(V[1][1], Y(n)))


def _program(t, H, B, ext, delta):
    """t = sum_h c_h(w) h + sum_e c_e(w) F(e) + sum_b m_b(u) b + residual(X_n, Y_n)"""
    W, D = 8 - t[2], t[2]
    var = [(i, s) for i, h in enumerate(H) for s in range(D // 2 + 1)
           if all(len(p) + s <= len(q) for p, q in zip(reduce_block(h[2]), reduce_block(D)) if p)]
    # w^s = z^s u^(-3s)
    tl = [_laur([c / DEN for c in p], W) for p in t[1][2:]]
    hl = [[_laur([0] * s + [c / DEN for c in p], 8 - H[i][2] - 3 * s) for p in H[i][1][2:]] for i, s in var]
    every = [e for q in tl for e in q] + [e for h in hl for q in h for e in q]
    lo, hi = (min(every), max(every)) if every else (0, 0)
    bvar = [(i, e) for i, b in enumerate(B) for e in range(lo - ext - b[2], hi + 1 - b[2])]
    nv, nb = len(var), len(bvar)
    N = nv + 2 * nb
    index = {}
    eq = [[], [], []]
    for c, h in enumerate(hl):
        for j in range(3):
            for g, v in h[j].items():
                eq[0].append(index.setdefault((j, g), len(index)))
                eq[1].append(c)
                eq[2].append(v)
    for c, (i, e) in enumerate(bvar):
        j, g, w, C = B[i]
        for k, sg in ((0, 1), (nb, -1)):
            eq[0].append(index.setdefault((j - 2, e + w), len(index)))
            eq[1].append(nv + c + k)
            eq[2].append(-g * sg)
    beq = {}
    for j in range(3):
        for g, v in tl[j].items():
            beq[index.setdefault((j, g), len(index))] = v
    Aeq, be = np.zeros((len(index), N)), np.zeros(len(index))
    np.add.at(Aeq, (eq[0], eq[1]), eq[2])
    for k, v in beq.items():
        be[k] = v
    A, b = [], []
    for e in range(3):                                               # coefficients of the multipliers of F(e)
        q = reduce_block(D)[e]
        M = np.zeros((len(q), N))
        for c, (i, s) in enumerate(var):
            for k, v in enumerate(reduce_block(H[i][2])[e]):
                M[k + s, c] += v
        A.append(M)
        b.append(np.array(q, dtype=float))
    for i in range(len(B)):                                          # multipliers of the ball
        M = np.zeros((NR, N))
        for c, (k, e) in enumerate(bvar):
            if k == i:
                M[:, nv + c], M[:, nv + nb + c] = -_fu(e), _fu(e)
        A.append(M)
        b.append(np.full(NR, -delta))
    for n in (N0, N0 + 1, N0 + 2):                                   # residual
        M = np.zeros((NR, N))
        for c, (i, s) in enumerate(var):
            M[:, c] = _coef([0] * s + [v / DEN for v in _main(H[i], n)], 8 - H[i][2] - n - 3 * s)
        yl = _laur(Y(n), -n)
        for c, (i, e) in enumerate(bvar):
            v = sum(x * _fu(g + e + B[i][2]) for g, x in yl.items()) * B[i][3] / 1024
            M[:, nv + c], M[:, nv + nb + c] = v, -v
        A.append(M)
        b.append(_coef([v / DEN for v in _main(t, n)], W - n) - delta)
    cost = np.r_[np.full(nv, 1e-3), np.ones(2 * nb)]
    r = linprog(cost, A_ub=np.vstack(A), b_ub=np.concatenate(b), A_eq=Aeq, b_eq=be, bounds=(0, None), method='highs',
                options={'time_limit': 20.})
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


def verify(t, B, hyps, m):
    """Exact.  hyps = [(h, s, c)]: c / 2^BITS * w^s times h with c >= 0; m = ball multipliers {exponent: integer} / 2^BITS (everything but the Phi part in units of 1/DEN);
    for each letter q, a, b the multiplier of the first bound is recomputed from the identity."""
    D, W = t[2], 8 - t[2]
    if any(c < 0 for _, _, c in hyps):
        return False
    for e in range(3):                                               # Phi part: multipliers of F(e), polynomials in w
        rest = [c << BITS for c in reduce_block(D)[e]]
        for h, s, c in hyps:
            rest = add(rest, [0] * s + [c * v for v in reduce_block(h[2])[e]], -1)
        if any(c < 0 for c in rest):
            return False

    def part(p, h, s, c, n=0):
        """c w^s p(z) u^(8-D_h-n)"""
        q, k = laurent([0] * s + [c * v for v in p], 8 - h[2] - n - 3 * s)
        return q, k + BITS
    m = [(dict(x), BITS) for x in m]
    for j in (2, 3, 4):
        rest = laurent(t[1][j], W)
        for h, s, c in hyps:
            if h[1][j]:
                rest = ladd(rest, part(h[1][j], h, s, c), -1)
        idx = [i for i, b in enumerate(B) if b[0] == j]
        for i in idx[1:]:                                            # the bound contains -g * letter * u^W_b
            rest = ladd(rest, ({e + B[i][2]: v for e, v in m[i][0].items()}, m[i][1]), B[i][1])
        i = idx[0]
        m[i] = ({e - B[i][2]: -B[i][1] * v for e, v in rest[0].items()}, rest[1])
    if any(prove(x[0]) is None for x in m):
        return False
    for n in (N0, N0 + 1, N0 + 2):
        res = laurent(_main(t, n), W - n)
        for h, s, c in hyps:
            res = ladd(res, part(_main(h, n), h, s, c, n), -1)
        for b, x in zip(B, m):
            y = laurent([b[3] * c for c in Y(n)], b[2] - n)
            res = ladd(res, lmul(x, (y[0], y[1] + 10)), -1)
        if prove(res[0]) is None:
            return False
    return True


def certify(t, H, B, deltas=(1e-4, 1e-6)):
    """(True, names of the functionals used) if 'ball, F(e) >= 0 and all h >= 0 imply t >= 0' has been proved exactly"""
    for delta in deltas:
        for ext in (3, 5):
            r = _program(t, H, B, ext, delta)
            if r is None:
                continue
            hyps = [(h, s, math.floor(c * 2 ** BITS)) for h, s, c in r[0]]
            if verify(t, B, hyps, [{e: round(v * DEN * 2 ** BITS) for e, v in x.items()} for x in r[1]]):
                return True, [h[0] for h, _, _ in hyps]
    return False, []
