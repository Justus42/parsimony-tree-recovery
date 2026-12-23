"""Directed search for words of adjacent exchanges with F(e) as small as possible (e = 1, 2; coefficients w^0..w^39, compared
with those of X_n u^(2-n)).  Floating point; the smallest cases are recomputed exactly.  usage: beam.py LENGTH WIDTH"""
import sys
import numpy as np
from core import *

LET15 = ['1', '2', 'A11', 'A12', 'A22', 'B11', 'B12', 'B22', 'C11', 'C12', 'C22', 'N111', 'N112', 'N122', 'N222']
Kc = 40; WC = 3 ** -1.5


def fl(F):
    """scaled coefficients of a Laurent polynomial in u that is a power series in w"""
    return np.array([float(c) * (2 * WC) ** k for k, c in enumerate(wcoef(F, Kc))])


def toep(c):
    return np.array([[c[i - j] if i >= j else 0. for j in range(Kc)] for i in range(Kc)])


def exact(start, w, e, n=120):
    V = (e, [NIL] * 5)
    for l in reversed(w): V = after(V, l)
    m, v, c, _ = start; x, y = XY(V[0]); r = inz(c[0] * x + c[1] * y, 8 - m - V[0])
    for i in range(5): r = ad(r, mu(V[1][i], inz(v[i], -m)))
    return wcoef(r, n)


STEP = []
for nm in LET15:
    l = L[nm]
    A = np.block([[toep(fl(l.Mu[i][j])) for j in range(5)] for i in range(5)])
    Cn = np.block([[toep(fl(l.contr(e)[j])) if l.ex else np.zeros((Kc, Kc)) for j in range(5)] for e in range(3)])
    Q = np.block([[toep(np.array([float(int(split(e + l.d)[f][k])) * WC ** k if k < len(split(e + l.d)[f]) else 0. for k in range(Kc)])) for f in range(3)] for e in range(3)])
    STEP.append((A, Cn, Q, l.d))
S, P, N, H = [], [], [], []
for i, (m, v, c, _) in enumerate(STARTS):
    S.append(np.concatenate([fl(inz(p, -m)) for p in v]))
    P.append(np.concatenate([fl(inz(c[0] * XY(e)[0] + c[1] * XY(e)[1], 8 - m - e)) for e in range(3)])); N.append(m); H.append((i,))
S, P, N = np.array(S), np.array(P), np.array(N)
U2 = toep(fl(up(2)))
for m in range(1, int(sys.argv[1]) + 1):
    S2 = np.concatenate([S @ A.T for A, _, _, _ in STEP]); P2 = np.concatenate([P @ Q.T + S @ C.T for _, C, Q, _ in STEP])
    N2 = np.concatenate([N + d for *_, d in STEP]); H2 = [h + (j,) for j in range(15) for h in H]
    ref = S2[:, :Kc] @ U2.T
    r = np.minimum((P2[:, Kc:2 * Kc] / ref).min(1), (P2[:, 2 * Kc:] / ref).min(1)); r0 = P2[:, :Kc].min(1)
    ex = np.array([h[-1] > 1 for h in H2])
    o = np.argsort(r); b = o[ex[o]][0]
    name = lambda h: '%s %s' % (STARTS[h[0]][3], ' '.join(LET15[j] for j in h[1:]))
    x = [min(exact(STARTS[H2[b][0]], [LET15[j] for j in H2[b][1:]], e)) for e in (1, 2)]
    print('length %d: %d words, smallest quotient %.5f (last letter an exchange: %.5f, %s; exact: all 120 coefficients > 0: %s), smallest F(0) %.1e' % (
        m, len(o), r[o[0]], r[b], name(H2[b]), min(x) > 0, r0.min()), flush=True)
    w = int(sys.argv[2]); keep = np.unique(np.concatenate([o[:w], np.argsort(r0)[:w // 4], o[ex[o]][:w // 4]]))
    S, P, N, H = S2[keep], P2[keep], N2[keep], [H2[i] for i in keep]
