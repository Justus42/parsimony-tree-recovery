"""Find the certificate (needs numpy/scipy) and write certificate.json.  Nothing here has to be trusted:
linear programs in floating point propose which terms to use, the coefficients are then solved exactly,
and check_certificate.py verifies the result from scratch."""
import json, os, sys, time
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from check_certificate import *

F = Fr
# level p of each functional used in the decomposition of h (found numerically)
TARGETS = {'2d+zb': '3/2', '2g+k': '5/2', 'D': 0, 'D+2d': '1/2', 'D+2g': 1, 'D+b+zb': 2, 'D+d': '1/2', 'D+d+k': '3/2', 'D+d+zb': 0,
           'D+d+zd': 0, 'D+d+zk': 0, 'D+g+zg': 0, 'D+zb': 0, 'D+zb+zk': 0, 'D+zk': 0, 'd': 3, 'd+2k': 3, 'd+k': 3, 'd+k+zb': 1,
           'd+zb': 1, 'd+zb+zg': 0, 'd+zb+zk': 1, 'd+zg+zd': 1, 'g': 2, 'g+2b': '5/2', 'g+2d': 2, 'g+2k': 3, 'g+b+d': 2,
           'g+b+k': '5/2', 'g+b+zb': 2, 'g+b+zk': 2, 'g+d+k': 2, 'k+zb+zk': 1, 'zb': 1, 'zb+zg+zd': -1, 'zb+zk': 1,
           'zb+zk+zg': '-1/2', 'zd': 0, 'zg': -1, 'zk': 2, 'zk+zd': 0, 'zk+zg+zd': -1}
EPS = Fr(1, 4)
B0 = [16, 13, 11, 10, 9, 8, 7, 6, 5, 4]              # a = 0..9
ASTAR = 8

def Vseries(cs, mu=(0,), D=(0,), g=(0,), clear=False):
    """sum_s c_s(z) V_s + mu W + ...; V_1=V, V_0=e, V_2=V+2z e, 2z V_{-1}=V-e.  With clear=True everything but D,g is multiplied by 2z."""
    V = {1: one(V=[1]), 0: one(e=[1]), 2: one(V=[1], e=[0, 2]), 3: one(V=[1, 2], e=[0, 2])}
    m = [F(0), F(2)] if clear else ONE
    t = [((m, {'W': [F(x) for x in mu]})), (ONE, {'D': [F(x) for x in D]}), (ONE, {'g': [F(x) for x in g]})]
    for s, c in cs.items():
        c = [F(x) for x in c]
        t.append((c, one(V=[1], e=[-1])) if s == -1 else (pmul(m, c), V[s]))
    return lin(*t)

def triple(cs, mu, p):
    """members f1, f0, f_{-1} at levels p, p+1, p+2 of the chain that is closed under two blocks of size 1"""
    pos, neg = [max(F(x), 0) for x in mu], [max(-F(x), 0) for x in mu]
    sh = lambda i: {s - i: c for s, c in cs.items()}
    return [(Vseries(cs, mu, D=[-x / 2 for x in neg]), F(p)),
            (Vseries(sh(1), [-F(x) for x in mu]), F(p) + 1),
            (Vseries(sh(2), mu, D=padd(neg, pos, -1), g=[2 * x for x in neg], clear=True), F(p) + 2 - 3)]

def family():
    q, pg = F(7, 2), F(-4)
    Y = lambda cs, p: [(Vseries(cs), F(p)), (Vseries({s - 1: c for s, c in cs.items()}), F(p) + 1),
                       (Vseries({s - 2: c for s, c in cs.items()}, clear=True), F(p) - 1)]
    y1 = Y({1: [1], 2: [H]}, 2)
    y2 = Y({2: [1], 1: [0, 1]}, 1)
    minus = lambda f, g, D: lin((ONE, f), ([-F(g)], one(g=[1])), ([-F(D)], one(D=[1])))
    S = [('D', one(D=[1]), pg - 2), ('g', one(g=[1]), pg), ('D.2', A2['D'], pg - 4),
         ('V1', Vseries({1: [1]}), q - 1), ('V0', Vseries({0: [1]}), q), ('2zV-1', Vseries({-1: [1]}, clear=True), q - 2),
         ('2V1-g-2D', minus(Vseries({1: [2]}), 1, 2), q - 1), ('zV1-D', minus(Vseries({1: [0, 1]}), 0, 1), q - 4),
         ('2zV-1-2/5g-3/5D', minus(Vseries({-1: [1]}, clear=True), F(2, 5), F(3, 5)), q - 2)]
    S += [(f'Y{i}', f, p) for i, (f, p) in enumerate(y1)] + [(f'Z{i}', f, p) for i, (f, p) in enumerate(y2)]
    S += [('Y2-2/5g-3/5D', minus(y1[2][0], F(2, 5), F(3, 5)), y1[2][1]), ('Y0-1/2g-D', minus(y1[0][0], H, 1), y1[0][1]),
          ('zY0-D', minus(lin((Z, y1[0][0])), 0, 1), y1[0][1] - 3)]
    return S

def chains():
    T = [('V1+W', {1: [1]}, [1], F(5, 2)), ('V1-W', {1: [1]}, [-1], F(5, 2)),
         ('V1+V2/2-W/2', {1: [1], 2: [H]}, [-H], 2), ('V1+V2/2+W/2', {1: [1], 2: [H]}, [H], 2),
         ('(1/2+z)V1-W/2', {1: [H, 1]}, [-H], 1), ('(1+z)V1/2+(1-z)W/2', {1: [H, H]}, [H, -H], 2), ('(V2+zV1-(1-z)W)/2', {2: [H], 1: [0, H]}, [-H, H], 1)]
    out = [(f'{n}:{i}', f, p) for n, cs, mu, q in T for i, (f, p) in zip((1, 0, -1), triple(cs, mu, q))]
    return out + [('D', one(D=[1]), F(-4)), ('g', one(g=[1]), F(-2))]

# ---------------------------------------------------------------- linear programs with exact solution
def solve_exact(cols, y):
    """cols: list of dicts row->Fraction; returns exact coefficients (free ones 0) or None"""
    rows = sorted(set(y) | {r for c in cols for r in c}, key=repr)
    piv = []                                         # (row, column vector reduced, combination)
    red = lambda v, comb: _reduce(v, comb, piv)
    for i, c in enumerate(cols):
        v, comb = red(dict(c), {i: F(1)})
        if v:
            r = min(v, key=repr)
            s = v[r]
            piv.append((r, {k: x / s for k, x in v.items()}, {k: x / s for k, x in comb.items()}))
    v, comb = red(dict(y), {})
    return None if v else [-comb.get(i, F(0)) for i in range(len(cols))]

def _reduce(v, comb, piv):
    for r, pv, pc in piv:
        x = v.get(r)
        if x:
            for k, a in pv.items():
                n = v.get(k, 0) - x * a
                if n:
                    v[k] = n
                else:
                    v.pop(k, None)
            for k, a in pc.items():
                comb[k] = comb.get(k, F(0)) - x * a
    return v, comb

def lp(columns, target, rng_tries=6, tl=90):
    """columns: list of dict row->coef.  Nonnegative exact combination equal to target, as list of (coef, column index), or None"""
    idx = {}
    R, C, X = [], [], []
    for c, col in enumerate(columns):
        for r, x in col.items():
            R.append(idx.setdefault(r, len(idx))); C.append(c); X.append(float(x))
    if any(r not in idx for r in target):
        return None
    b = np.zeros(len(idx))
    for r, x in target.items():
        b[idx[r]] = float(x)
    A = csc_matrix((X, (R, C)), shape=(len(idx), len(columns)))
    rng = np.random.default_rng(1)
    cost = np.ones(len(columns))
    for _ in range(rng_tries):
        r = linprog(cost, A_eq=A, b_eq=b, bounds=(0, None), method='highs', options={'time_limit': tl})
        if r.status:
            return None
        for thr in (1e-9, 1e-7, 1e-11, 0.0):
            sup = sorted((i for i in range(len(columns)) if r.x[i] > thr), key=lambda i: -r.x[i])
            sol = solve_exact([columns[i] for i in sup], target)
            if sol is not None and min(sol, default=0) >= 0:
                return [(x, i) for x, i in zip(sol, sup) if x]
        cost = 1 + rng.random(len(columns))
    raise RuntimeError('no exact solution found')

def flat(f, s=0):
    return {(k, e + s): x for k, p in f.items() for e, x in enumerate(p) if x}

SPECIAL = ('1/2', '3/5', '7/10')

def cone(target, budget, gens, special=()):
    """gens: list of (functional, level); special: indices for which the multipliers 1-cz are offered as well"""
    cols, lab = [], []
    for i, (f, p) in enumerate(gens):
        for j in range(-3, 6):
            nd = p - budget - 3 * j
            if nd > 9:
                continue
            m = max(0, -(-nd.numerator // nd.denominator))
            cols.append(flat(lin((multiplier(m)[0], f)), j)); lab.append((j, m, i))
            if i in special:
                for c in SPECIAL:
                    nd2 = nd - multiplier(c)[1]
                    if nd2 <= 9:
                        m2 = [c, max(0, -(-nd2.numerator // nd2.denominator))]
                        cols.append(flat(lin((multiplier(m2)[0], f)), j)); lab.append((j, m2, i))
    sol = lp(cols, flat(target))
    return None if sol is None else [[str(x), *lab[i]] for x, i in sol]

js = lambda f: {k: [str(x) for x in p] for k, p in f.items()}

def certify_fixed(f, p, S):
    """for (ii): either f lies in the cone of S or its orbit under blocks of size 2 closes"""
    t = cone(f, p, S, (0, 1))
    if t:
        return {'direct': t}
    orb, cert = [(f, p)], []
    while len(cert) < len(orb):
        g, q = orb[len(cert)]
        img = compose(g, A2)
        t = cone(img, q - 2, S + orb, (0, 1))
        if t is None:
            assert len(cert) == len(orb) - 1 and len(orb) < 12, 'orbit does not close'
            orb.append((img, q - 2))
            t = [['1', 0, 0, len(S) + len(orb) - 1]]
        cert.append(t)
    return {'orbit': cert}

def main_lp():
    ops = five_ops(check_automaton())
    T = tensor()
    # merging: solve cop from the formulas for X, Y, D, g and U = b+g-k (see BERICHT.md)
    L = {n: {n: ONE} for n in FIVE}
    L['X'] = one(b=[1], d=[1], g=[1], k=[1]); L['Y'] = one(D=[1], d=[1], b=[0, 1], k=[0, 1])
    L['P'] = one(D=[1], g=[1], b=[1, -1], k=[-1, 1])
    t = lambda a, b: tens(L[a], L[b])
    def over_1mz(f):
        r = {}
        for k, p in f.items():
            q, c = [], F(0)
            for x in p:
                c += x; q.append(c)
            assert q[-1] == 0
            r[k] = q[:-1] or [F(0)]
        return clean(r)
    z2 = [F(0), F(2)]
    cP = t('P', 'P'); cD = lin((ONE, t('D', 'D')), (Z, t('g', 'g'))); cg = lin((ONE, t('D', 'g')), (ONE, t('g', 'D')))
    cX = lin((ONE, t('X', 'X')), (ONE, t('X', 'Y')), (ONE, t('Y', 'X'))); cY = lin((ONE, t('Y', 'Y')), (z2, t('X', 'X')))
    U = over_1mz(lin((ONE, cP), ([F(-1)], cD), ([F(0), F(-1)], cg)))
    bk = over_1mz(lin((ONE, cX), ([F(-1)], cY), (ONE, cD), ([F(-1)], cg)))      # b+k = (X-Y+D-g)/(1-z)
    k = lin(([H], bk), ([-H], U), ([H], cg)); b = lin((ONE, bk), ([F(-1)], k))
    cop = {'D': cD, 'g': cg, 'b': b, 'k': k, 'd': lin((ONE, cX), ([F(-1)], b), ([F(-1)], k), ([F(-1)], cg))}
    merging(cop)[1](ops)
    fun = {n: (parse(n), F(p)) for n, p in TARGETS.items()}
    un = {n: lin(*[(p, cop[x]) for x, p in f.items()]) for n, (f, _) in fun.items()}
    X, D = L['X'], L['D']
    eps = [F(0), -EPS]
    target = lin((ONE, T), *[(eps, tens(tens(a, b_), c)) for a, b_, c in ((X, X, X), (D, X, X), (X, D, X), (X, X, D))])
    cols, lab = [], []
    def push(f, sp, kind, names):
        f = lin((ONE, f), (ONE, perm(f, (1, 0, 2))))
        z0 = all(p[0] == 0 for p in f.values())
        for j in range(-1, 3):
            nd = sp - 6 - 3 * j
            m = max(0, -(-nd.numerator // nd.denominator))
            if m <= 4:
                cols.append(flat(lin((multiplier(m)[0], f)), j + 1)); lab.append((j, m, kind, names))
            if nd <= -3:
                break
    names = list(fun)
    for n in names:
        f3 = lin(*[(p, tens(cop[x], {y: ONE})) for (x, y), p in un[n].items()])
        push(f3, fun[n][1], '123', [n])
        for m in names:
            f = tens(un[n], fun[m][0]); sp = fun[n][1] + fun[m][1]
            push(f, sp, '12|3', [n, m]); push(perm(f, (0, 2, 1)), sp, '13|2', [n, m])
    for n, m in combinations_with_replacement(names, 2):
        f2 = tens(fun[n][0], fun[m][0])
        for l in names:
            sp = fun[n][1] + fun[m][1] + fun[l][1]
            if sp <= 10:
                push(tens(f2, fun[l][0]), sp, '1|2|3', [n, m, l])
    print('main program:', len(cols), 'columns', flush=True)
    sol = lp(cols, flat(target), rng_tries=2)
    return cop, [[str(x), *lab[i]] for x, i in sol]

if __name__ == '__main__':
    t0 = time.time()
    part = sys.argv[1] if len(sys.argv) > 1 else 'all'
    here = os.path.dirname(os.path.abspath(__file__))
    if part in ('all', 'levels'):
        S0 = family(); S = [(f, F(p)) for _, f, p in S0]
        C0 = chains(); C = [(f, F(p)) for _, f, p in C0]
        cert = {'closed': [], 'b0': B0, 'astar': ASTAR, 'chain': [], 'targets': []}
        i = 0                                        # add images until the family is closed under a block of size 2
        while i < len(S0):
            n, f, p = S0[i]
            if cone(compose(f, A2), F(p) - 2, S, (0, 1)) is None:
                S0.append((n + '.2', compose(f, A2), F(p) - 2)); S.append(S0[-1][1:])
                assert len(S) < 40
            i += 1
        for n, f, p in S0:
            t = cone(compose(f, A2), F(p) - 2, S, (0, 1)); assert t, n
            cert['closed'].append({'name': n, 'p': str(p), 'f': js(f), 'step2': t})
        print('family closed', len(S), round(time.time() - t0), flush=True)
        for n, f, p in C0:
            t = cone(compose(f, A11), p - 2, C); assert t, n
            cert['chain'].append({'name': n, 'p': str(p), 'f': js(f), 'step11': t, **certify_fixed(f, p, S)})
        print('chains closed', round(time.time() - t0), flush=True)
        for n, p in TARGETS.items():
            f, p = compose(parse(n), TOLEV), F(p)
            t = cone(f, p, C); assert t, n
            cert['targets'].append({'name': n, 'p': str(p), 'f': js(f), 'large_a': t, **certify_fixed(f, p, S)})
        print('targets', round(time.time() - t0), flush=True)
        json.dump(cert, open('/tmp/levels.json', 'w'))
    if part in ('all', 'main'):
        cop, main = main_lp()
        json.dump({'eps': str(EPS), 'merge': {n: {','.join(k): [str(x) for x in p] for k, p in f.items()} for n, f in cop.items()}, 'main': main},
                  open('/tmp/main.json', 'w'))
        print('decomposition with', len(main), 'terms', round(time.time() - t0), flush=True)
    if part in ('all', 'join'):
        cert = {**json.load(open('/tmp/levels.json')), **json.load(open('/tmp/main.json'))}
        json.dump(cert, open(os.path.join(here, 'certificate.json'), 'w'), separators=(',', ':'))
