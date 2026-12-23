"""Attack on section 6: search for words of letters whose state leaves BALL1 or violates P (floating point, a hint only;
every reported violation would be recomputed exactly).  State = power series in w up to order K, damped by 3^(-3k/2) k^1.5.
Exhaustive for one and two letters, then a beam.  usage: beam.py gap depth width   (gap = blocks after each exchange)"""
import math, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import *

K = 36
gap, depth, width = map(int, sys.argv[1:4])
WC = 3 ** -1.5
C1 = dict(zip([(W, s, g) for W in (1, 2) for s in 'qab' for g in (1, -1)], (135, 125, 830, 810, 730, 700, 100, 95, 650, 630, 580, 545)))


def ser(p, e):
    """[w^k] p(z) u^e * WC^k, k <= K"""
    v = np.zeros(K + 1)
    for j, c in enumerate(p.coeffs()):
        for k in range(j, K + 1):
            v[k] += float(Fraction(int(c) * coef(3 * j + e, k - j), math.factorial(k - j))) * WC ** k
    return v


def toep(v):
    return np.array([[v[k - j] if k >= j else 0. for j in range(K + 1)] for k in range(K + 1)])


def opmat(ops):
    M, d = matrix(ops), sum(sum(s) for _, s in ops)
    return np.block([[toep(ser(fmpz_poly(list(M[i][j])), -d)) for j in range(5)] for i in range(5)]), d


blocks = [(('gap', (g,)),) for g in (1, 2, 3)]
ex = [((k, s),) for k in 'ABC' for s in itertools.product((1, 2), repeat=2)] + [(('N', s),) for s in itertools.product((1, 2), repeat=3)]
if gap:
    LET = blocks + [e + b for e in ex for b in blocks]
else:
    LET = ex
OPS = [opmat(o) for o in LET]
st, names, size = [], [], []
for s in itertools.product((1, 2), repeat=3):
    v = compose(((0, 1), 2), ((0, 2), 1), [blk(x) for x in s])
    for g in ((1, 2, 3) if gap else (0,)):
        x = act('gap', (g,), v) if g else v
        n = sum(s) + g
        st.append(np.concatenate([ser(p, 2 - n) for p in coords(x)])); names.append(((s, g),)); size.append(n)
S, size = np.array(st), np.array(size)
um = toep(ser(ONE, -1))
worst = {t: (9., None) for t in ['P'] + list(C1)}


def scores(S):
    x, y, q, a, b = [S[:, i * (K + 1):(i + 1) * (K + 1)] for i in range(5)]
    eps = 1e-11
    out = {'P': ((x - q - a) / np.maximum(x, eps)).min(1)}                      # smallest relative coefficient of P
    for W in (1, 2):
        T = (lambda z: z @ um.T) if W == 1 else (lambda z: z)
        Y = T(y)
        for s, z in zip('qab', (q, a, b)):
            Z_ = T(z)
            for g in (1, -1):
                r = np.where(Y > 1e-9, g * Z_ / np.maximum(Y, 1e-9), 0).max(1)
                out[W, s, g] = 1 - r * 1024 / C1[W, s, g]                       # < 0: outside BALL1
    return out


for level in range(depth + 1):
    sc = scores(S); keep = set()
    for t, v in sc.items():
        i = int(v.argmin())
        if v[i] < worst[t][0]:
            worst[t] = (float(v[i]), names[i])
        keep |= set(np.argsort(v)[:len(v) if level < 1 else width])
    print('letters', level, 'states', len(S), ' smallest margins  P %.4f  BALL1 %.4f' % (worst['P'][0], min(v[0] for t, v in worst.items() if t != 'P')), flush=True)
    if level == depth:
        break
    keep = sorted(keep)
    B = S[keep]; nm = [names[i] for i in keep]
    S = np.concatenate([B @ M.T for M, _ in OPS]); names = [w + (l,) for l in LET for w in nm]
    S /= S[:, :1]                                                               # homogeneous: scale by [w^0] x = 1
for t, (v, w) in worst.items():
    print(t, '%.4f' % v, w)
