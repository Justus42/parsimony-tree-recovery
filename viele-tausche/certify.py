"""Exact certificates for the bounds in BEWEIS.md.

Notation: u, w as in nonneg.py, z = (u^2-1)/2 = w u^3.  "F >= 0" means: F, written as a power series in w, has
only non-negative coefficients.  A *bound* (f, sign, maj, W, C) for a state on n leaves is the statement
        (C * maj_n - sign * f) * u^(W-n) >= 0,      f in {q, a, b},  maj in {X, Y}.

A task says: if the arm (n >= n0 leaves) satisfies the hypotheses, the image under a linear map M that adds d
leaves satisfies the target.  Certificate: Laurent polynomials m_h(u) >= 0, one per hypothesis h, with
    target expression  =  Res_n + sum_h m_h * (expression of hypothesis h),
where the coefficients of q, a, b agree identically and Res_n >= 0.  Res_n is a combination of X_n and Y_n and obeys
Res_n = Res_(n-2) + 2 w Res_(n-3), so n = n0, n0+1, n0+2 suffice.

The m_h come from a floating point linear program and are rounded to dyadic rationals; one m_h per letter q, a, b is
then *defined* by the identity.  Everything that counts (m_h >= 0, Res_n >= 0) is proved with integers by nonneg.prove.
"""
import math
from functools import lru_cache

import numpy as np
from scipy.optimize import linprog

from model import X, Y, add, mul
from nonneg import U, prove

UNIT = 1024            # all constants C are multiples of 1/1024
BITS = 34              # rounding of the multipliers
WC = 3 ** -1.5         # radius of convergence in w; there u = sqrt(3)
LETTER = {'q': 2, 'a': 3, 'b': 4}


def maj(name, n):
    return X(n) if name == 'X' else Y(n)


# ---------- exact Laurent polynomials in u: (dict exponent -> int, k) stands for dict / 2^k ----------
@lru_cache(None)
def _zpow(j):
    return {2 * i: math.comb(j, i) * (-1) ** (j - i) for i in range(j + 1)}


def laurent(p, e):
    """p(z) * u^e"""
    k = max(len(p) - 1, 0)
    r = {}
    for j, c in enumerate(p):
        if c:
            for i, b in _zpow(j).items():
                r[i + e] = r.get(i + e, 0) + c * b * 2 ** (k - j)
    return r, k


def ladd(F, G, c=1):
    (f, k), (g, l) = F, G
    m = max(k, l)
    r = {e: v << (m - k) for e, v in f.items()}
    for e, v in g.items():
        r[e] = r.get(e, 0) + c * (v << (m - l))
    return {e: v for e, v in r.items() if v}, m


def lmul(F, G):
    r = {}
    for e, v in F[0].items():
        for g, x in G[0].items():
            r[e + g] = r.get(e + g, 0) + v * x
    return r, F[1] + G[1]


def shift(F, e):
    return {i + e: v for i, v in F[0].items()}, F[1]


def scale(F, c):
    return {i: v * c for i, v in F[0].items()}, F[1]


# ---------- floating point side ----------
# coefficients that the linear program sees, plus the slope at u = sqrt(3)
ROWS = np.array(list(range(16)) + [18, 21, 25, 30, 37, 46, 60, 80, 120])
K = len(ROWS)


def _late(k, e):
    """[w^k] u^e * WC^k * max(k,1)^1.5 without overflow"""
    if k == 0:
        return 1.
    r = e * 1.
    for i in range(1, k):
        r *= (3 * k + e - 2 * i) * WC / (i + 1)
    return r * WC * k ** 1.5


@lru_cache(None)
def _fu(e):
    """column j: [w^(k-j)] u^e, damped as a coefficient of w^k"""
    return np.array([[_late(k - j, e) * (max(k, 1) / max(k - j, 1)) ** 1.5 if k >= j else 0. for k in ROWS]
                     for j in range(40)])


def fcoef(p, e, s0=0):
    """damped coefficients of p(z) u^e, then its derivative in u at sqrt(3) (sign of the late
    coefficients); with s0 the same for p(z) u^e w^s0 * WC^-s0"""
    r, s = np.zeros(K + 1), 3 ** .5
    for j, c in enumerate(p):
        if c:
            r[:K] += float(c) * WC ** j * _fu(3 * j + e)[j + s0]
            r[K] += float(c) * (j * s ** (e + 1) + e * s ** (e - 1))
    return r


@lru_cache(None)
def _mon(j, e):
    """w^j u^e in the basis w^s u^i, i = 0, 1, 2"""
    if 0 <= e <= 2:
        return {(j, e): 1.}
    r = {}
    terms = ((1, j, e + 2), (-2, j + 1, e + 3)) if e < 0 else ((.5, j - 1, e - 1), (-.5, j - 1, e - 3))
    for c, jj, ee in terms:
        for k, v in _mon(jj, ee).items():
            r[k] = r.get(k, 0) + c * v
    return r


@lru_cache(None)
def _umat(e, S, R):
    M = np.zeros((3 * (R + 1), 3 * (S + 1)))
    for i in range(3):
        for s in range(S + 1):
            for (t, j), c in _mon(s, i + e).items():
                M[j * (R + 1) + t, i * (S + 1) + s] = c * WC ** (t - s)
    return M


@lru_cache(None)
def _cols(S, name, n, W):
    """columns: coefficients of w^s u^i * maj_n u^(W-n), scaled by WC^-s"""
    p, e = (maj(name, n), W - n) if name else ([1], 0)
    C = [fcoef(p, e + i, s) for i in range(3) for s in range(S + 1)]
    return np.array(C).T


def _program(row, d, hyps, target, n0, extra):
    f, g, tm, Wt, C = target
    top = max(h[3] for h in hyps)
    tg = []
    for p in row[2:]:
        t = {}
        for j, c in enumerate(p):
            if c:
                for k, v in _mon(j, 3 * j - d + Wt - top).items():
                    t[k] = t.get(k, 0) + c * v
        tg.append(t)
    R0 = max([s for t in tg for s, _ in t], default=0)
    S = max(R0 - 1 + extra, 0)
    R = max(R0, S + top - min(h[3] for h in hyps) + 2)
    nb, ne, nh = 3 * (S + 1), 3 * (R + 1), len(hyps)
    Aeq = np.vstack([np.hstack([(h[1] if h[0] == x else 0) * _umat(h[3] - top, S, R) for h in hyps]) for x in 'qab'])
    beq = np.zeros(3 * ne)
    for i, t in enumerate(tg):
        for (s, j), c in t.items():
            beq[i * ne + j * (R + 1) + s] = c * WC ** s
    keep = np.abs(Aeq).max(1) > 0
    assert np.abs(beq[~keep]).max(initial=0) < 1e-12
    P, A, b, margin = _cols(S, None, 0, 0), [], [], []
    for i in range(nh):
        Z = np.zeros((K + 1, nb * nh))
        Z[:, i * nb:(i + 1) * nb] = -P
        A.append(Z)
        b.append(np.zeros(K + 1))
        margin.append(np.ones(K + 1))
        if tm == 'Y' and hyps[i][2] == 'X':      # Y_n has no constant term, X_n has one: m_h must start with w^1
            margin[-1][0] = 0
    for n in (n0, n0 + 1, n0 + 2):
        big = fcoef(maj(tm, n + d), Wt - n - d)
        h = fcoef(add(mul(row[0], X(n)), mul(row[1], Y(n))), Wt - n - d)
        r = 1 / np.maximum(np.abs(big), 1e-3)
        A.append(np.hstack([x[4] / UNIT * _cols(S, x[2], n, x[3]) for x in hyps]) * r[:, None])
        b.append((C / UNIT * big - h) * r)
        margin.append((np.abs(big) > 1e-9) * 1.)
    return S, nb, np.vstack(A), np.concatenate(b), np.concatenate(margin), Aeq[keep], beq[keep]


def best_constant(row, d, hyps, target, n0, extra=1):
    """floating point: smallest C for the target (used only to find good constants)"""
    S, nb, A, b0, _, Aeq, beq = _program(row, d, hyps, target[:4] + (0,), n0, extra)
    _, _, _, b1, _, _, _ = _program(row, d, hyps, target[:4] + (UNIT,), n0, extra)
    N = A.shape[1]
    r = linprog(np.r_[np.zeros(N), 1.], A_ub=np.hstack([A, -(b1 - b0)[:, None]]), b_ub=b0,
                A_eq=np.hstack([Aeq, np.zeros((len(beq), 1))]), b_eq=beq, bounds=[(-100, 100)] * N + [(None, None)], method='highs', options={'time_limit': 5.})
    return r.x[-1] if r.status == 0 else float('nan')


def certify(row, d, hyps, target, n0):
    """row = target letter's row of the matrix (5 polynomials).  Returns (ok, largest k0 used or reason, margin)."""
    f, g, tm, Wt, C = target
    row = [[g * c for c in p] for p in row]
    why = 'no solution of the linear program'
    for extra in (1, 2):
        S, nb, A, b, margin, Aeq, beq = _program(row, d, hyps, target, n0, extra)
        N = A.shape[1]
        upper = np.full(N, np.inf)
        for i, h in enumerate(hyps):
            if tm == 'Y' and h[2] == 'X':
                upper[i * nb:(i + 1) * nb:S + 1] = 0
        for delta in (1e-3, 1e-4, 1e-5, 1e-6):         # smallest multipliers that leave the margin delta
            r = linprog(np.ones(2 * N), A_ub=np.hstack([A, -A]), b_ub=b - delta * margin,
                        A_eq=np.hstack([Aeq, -Aeq]), b_eq=beq, bounds=np.array([[0.] * 2 * N, list(upper) * 2]).T,
                        method='highs', options={'time_limit': 5.})
            if r.status == 0:
                ok, info = verify(row, d, hyps, target, n0, _round(r.x[:N] - r.x[N:], S, nb, len(hyps)))
                if ok:
                    return True, info, delta
                why = info
    return False, why, 0


def _round(x, S, nb, nh):
    out = []
    for h in range(nh):
        F = ({}, 0)
        for i in range(3):
            for s in range(S + 1):
                c = round(x[h * nb + i * (S + 1) + s] * WC ** -s * 2 ** BITS)
                if c:
                    F = ladd(F, ({e + i - 3 * s: c * v for e, v in _zpow(s).items()}, BITS + s))
        out.append(F)
    return out


def verify(row, d, hyps, target, n0, m):
    """Exact.  m[h] is a proposal; for each letter the first '+' multiplier is recomputed from the identity."""
    f, g, tm, Wt, C = target
    m = list(m)
    for letter in 'qab':
        idx = [i for i, h in enumerate(hyps) if h[0] == letter]
        first = next(i for i in idx if hyps[i][1] == 1)
        rest = laurent(row[LETTER[letter]], Wt - d)
        for i in idx:
            if i != first:
                rest = ladd(rest, shift(m[i], hyps[i][3]), -hyps[i][1])
        m[first] = shift(rest, -hyps[first][3])
    worst = 0
    for i, F in enumerate(m):
        k0 = prove(F[0])
        if k0 is None:
            return False, 'multiplier %s' % (hyps[i][:4],)
        worst = max(worst, k0)
    for n in (n0, n0 + 1, n0 + 2):
        res = scale(laurent(maj(tm, n + d), Wt - n - d), C)
        res = ladd(res, laurent(add(mul(row[0], X(n)), mul(row[1], Y(n))), Wt - n - d), -UNIT)
        for h, F in zip(hyps, m):
            if F[0]:
                res = ladd(res, lmul(F, scale(laurent(maj(h[2], n), h[3] - n), h[4])), -1)
        k0 = prove(res[0])
        if k0 is None:
            return False, 'residual n=%d' % n
        worst = max(worst, k0)
    return True, worst
