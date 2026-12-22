"""Find the tables of BEWEIS.md with the linear program in lpcore.py and round them to integers over a common denominator Q.

Nothing here has to be trusted: check_tables.py verifies the written files exactly.   usage: python3 make_tables.py
"""
import json, math, os, sys
from fractions import Fraction
from multiprocessing import Pool
import numpy as np
import lpcore

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'tabellen')


def table(k0, k1, L, R, sigma, C, tl=60):
    """dict for the json file or None; valid for k0 <= k <= k1 (k1 = 0: all k >= k0) and n >= sigma k + C"""
    lp = lpcore.build(k0, k1, L, R, float(sigma), float(C))
    cost = np.zeros(len(lp.lo)); cost[lp.eps] = -1
    x = lp.solve(cost, tl)
    if x is None or x[lp.eps] < 1e-4: return None
    lp.lo[lp.eps] = x[lp.eps] / 2                              # second pass: keep half of eps, prefer small numbers
    cost[:] = 0
    for tab in (lp.v, lp.sl):
        for w in tab.values():
            cost[w[0]] = -1
            for q in w[1:]: cost[q] = 1
    x2 = lp.solve(cost, tl)
    if x2 is not None: x = x2
    Q = 10 ** 6
    ge = {i: round(x[q] * Q) for i, q in lp.g.items()}
    vals = lambda w, edge: rounded([x[q] for q in w], Q, edge)
    data = {}
    for (i, j), w in lp.v.items():
        if lp.hi[w[1]] == 0 == lp.hi[w[2]] and lp.lo[w[0]] == 0: continue          # zero class
        row = vals(w, max(i, j) > 0 == min(i, j))
        if (i, j) in lp.sl: row += vals(lp.sl[i, j], False)
        data['%d,%d' % (i, j)] = row
    s, c = Fraction(sigma), Fraction(C)
    return dict(k0=k0, k1=k1, slope=[s.numerator, s.denominator], const=[c.numerator, c.denominator], L=L, R=R, Q=Q, tail=lp.tail,
                eps=math.floor(x[lp.eps] * Q / 2), g=[ge[i] for i in range(-L, R + 1)], classes=data)


def rounded(w, Q, edge):
    a, b = round(w[1] * Q), round(w[2] * Q)
    l = -a - b if edge else math.floor(w[0] * Q) - 3 if a or b or w[0] < -1e-7 else 0
    return [l, a, b] + [math.ceil(y * Q) if y > 1e-9 else 0 for y in w[3:]]


def write(d, name):
    with open(os.path.join(OUT, name), 'w') as h:
        h.write(json.dumps(d).replace('"classes": {', '"classes": {\n').replace('], "', '],\n"') + '\n')


def fixed(k):
    """smallest n for one k"""
    L, R = (k - 1, 10) if k <= 12 else (8, 12)
    n = 5 * k + 3
    best = None
    while True:
        d = table(k, k, L, R, Fraction(n, k), 0)
        if d is None: break
        best, n = (d, n), n - 1
    d, n = best
    d['n'] = n
    write(d, 'k%02d.json' % k)
    return k, n, d['eps'] / d['Q']


SLOPE, CONST = Fraction(17, 4), 12

if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    with Pool() as p:
        for k, n, e in p.imap(fixed, range(2, 28)): print('k =', k, ' n >=', n, ' eps %.3g' % e, flush=True)
    k0 = 28
    while True:
        for k1, L, R in [(0, 8, 20)] + [(k0 + s, 8, r) for s in (40, 24, 16, 10, 6, 3, 1, 0) for r in (14, 20)]:
            d = table(k0, k1, L, R, SLOPE, CONST)
            if d: break
        else: sys.exit('no table from k = %d' % k0)
        write(d, 'ab%03d.json' % k0)
        print('k =', k0, 'to', k1 or 'infinity', 'L', L, 'R', R, 'classes', len(d['classes']), 'eps %.3g' % (d['eps'] / d['Q']), flush=True)
        if not k1: break
        k0 = k1 + 1
