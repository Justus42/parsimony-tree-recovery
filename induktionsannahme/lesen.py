"""Read the state files written by zust.cpp.

Each record belongs to a pair (T,S) and a cherry {i,j} of T and holds exact integer polynomials in z (index = power):
  D  = Delta(T,S),  E0, E1 = Delta(T°,S°) split by dec,  Q = 2^(n-4) P_Q(T,S),  Qo = 2^(n-6) P_Q(T°,S°).
Derived (all in the frame of the big pair, i.e. evaluated with [z^k](1+2z)^a for n+2a >= 3k+3):
  PD = (1+2z) Delta(T°,S°)          lead of the small pair, shifted as in J*
  E  = E0 + z E1                    restricted lead  (lageanalyse/BERICHT.md, (A))
  L  = D - (2+2z) E0 - (1+3z) E1    coupling (B);  D - PD = E + L  (the J* step)
  DQ = 2z(1-z) Q / 2^(n-4)          Delta_Q of the big pair
  PQ = (1+2z) 2z(1-z) Qo / 2^(n-6)  Delta_Q of the small pair, shifted
"""
import struct
import numpy as np
from fractions import Fraction


def read(fn):
    with open(fn, 'rb') as f:
        n, ln = struct.unpack('ii', f.read(8))
        (cnt,) = struct.unpack('q', f.read(8))
        raw = np.frombuffer(f.read(), dtype=np.int64).reshape(cnt, ln + 2)
    ex = open(fn + '.ex').read().splitlines()
    mult, eid, v = raw[:, 0], raw[:, 1], raw[:, 2:]
    D = v[:, 0:n + 1]
    E0 = v[:, n + 1:2 * n]
    E1 = v[:, 2 * n:3 * n - 1]
    Q = v[:, 3 * n - 1:4 * n]
    Qo = v[:, 4 * n:5 * n + 1]
    Qn = v[:, 5 * n + 1:6 * n + 2]
    return dict(n=n, mult=mult, eid=eid, D=D, E0=E0, E1=E1, Q=Q, Qo=Qo, Qn=Qn, ex=ex)


def pad(a, m):
    r = np.zeros((a.shape[0], m), dtype=object)
    w = min(m, a.shape[1])
    if a.shape[1] > m:
        assert not np.any(a[:, m:] != 0), 'degree overflow'
    r[:, :w] = a[:, :w].astype(object)
    return r


def mulpoly(a, p):
    """rows of a (object ints) times polynomial p (list of ints)"""
    m = a.shape[1] + len(p) - 1
    r = np.zeros((a.shape[0], m), dtype=object)
    for i, c in enumerate(p):
        if c:
            r[:, i:i + a.shape[1]] += c * a
    return r


def features(d):
    """exact feature polynomials (object arrays, common length n+4); Q-type ones scaled by 2^(n-4)."""
    n = d['n']
    m = n + 4
    D = pad(d['D'], m)
    E0 = pad(d['E0'], m)
    E1 = pad(d['E1'], m)
    PD = pad(mulpoly(E0 + E1, [1, 2]), m)
    ZD = pad(mulpoly(E0 + E1, [0, 1]), m)
    E = pad(E0 + mulpoly(E1, [0, 1])[:, :m], m)
    L = D - pad(mulpoly(E0, [2, 2]), m) - pad(mulpoly(E1, [1, 3]), m)
    DQ = pad(mulpoly(pad(d['Q'], m), [0, 2, -2]), m)               # times 2^(n-4)
    PQ = pad(mulpoly(pad(d['Qo'], m), [0, 8, 8, -16]), m)          # 4*(1+2z)*2z(1-z) Qo, times 2^(n-4)
    ZQ = pad(mulpoly(pad(d['Qo'], m), [0, 0, 8, -8]), m)           # 4*z*2z(1-z) Qo
    QN = pad(mulpoly(pad(d['Qn'], m), [0, 2, -2]), m)              # new quartets (contain i or j)
    QA = DQ - QN - PQ                                               # change of the old quartets
    return dict(D=D, E=E, L=L, PD=PD, ZD=ZD, DQ=DQ, PQ=PQ, ZQ=ZQ, QN=QN, QA=QA, E0=E0, E1=E1)


def amin(n, k):
    return max(0, -((n - 3 * k - 3) // 2))


def range_matrix(n, deg, K, big=(40, 60, 100, 200)):
    """rows: functionals c(k) = [z^k](1+2z)^amin(k) R for k = 1..K and some large k, as exact ints;
    plus the two limits k -> infinity (n+2a = 3k+3 and 3k+4): sum r_i ((2n-7) i - 3 i^2), sum r_i ((2n-9) i - 3 i^2)."""
    from math import comb
    ks = list(range(1, K + 1)) + [k for k in big if k > K]
    rows, names = [], []
    for k in ks:
        a = amin(n, k)
        rows.append([comb(a, k - i) * 2 ** (k - i) if k - i >= 0 else 0 for i in range(deg)])
        names.append(('k', k, a))
    rows.append([(2 * n - 7) * i - 3 * i * i for i in range(deg)])
    names.append(('inf', 3))
    rows.append([(2 * n - 9) * i - 3 * i * i for i in range(deg)])
    names.append(('inf', 4))
    return rows, names


def range_values(R, n, K, big=(40, 60, 100, 200)):
    """R: object array rows of polynomials. returns float array of sign-faithful normalised values per functional."""
    rows, names = range_matrix(n, R.shape[1], K, big)
    out = np.zeros((R.shape[0], len(rows)))
    for c, row in enumerate(rows):
        sc = max(abs(x) for x in row) or 1
        col = sum((R[:, i] * row[i] for i in range(R.shape[1]) if row[i]), np.zeros(R.shape[0], dtype=object))
        out[:, c] = [float(Fraction(x, sc)) for x in col]
    return out, names
