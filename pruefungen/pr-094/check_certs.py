"""Own check of all certificates behind gruppen/BEWEIS.md, sections 4 and 6: own maps, own list of the cases that are
needed, own test for "non-negative in w" (../pr-088/own.py).  usage: check_certs.py FILE [control]   (FILE from dump_certs.py)"""
import json, os, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import *

BALL = [tuple(h) for h in json.load(open(os.path.join(VT, 'ergebnisse', 'constants.json')))]
IDX = {'q': 2, 'a': 3, 'b': 4}
T = Fraction(1, 22)
BALL1 = tuple((s, g, 'Y', W, c) for (W, s, g), c in zip([(W, s, g) for W in (1, 2) for s in 'qab' for g in (1, -1)],
              (135, 125, 830, 810, 730, 700, 100, 95, 650, 630, 580, 545)))          # copied from the table in section 6
SMALL = tuple(h[:4] + (math.ceil(h[4] * T),) for h in BALL)
P = ('q+a', 1, 'X', 2, 1024)
SHAPE = dict(q=104, a=1024, b=564)
ONE_ = dict(q=1024, a=1024, b=1024)


def key(row):
    return tuple(tuple(int(c) for c in fmpz_poly(list(p)).coeffs()) for p in row)


def check(line):
    c = json.loads(line)
    f, g, mj, Wt, C = c['target']
    row = [fmpz_poly(p) * g for p in c['row']]
    hyps, d, n0, m = [tuple(h) for h in c['hyps']], c['d'], c['n0'], []
    for items, sh in c['m']:
        lo = min([e for e, _ in items], default=0)
        p = [0] * (max([e for e, _ in items], default=0) - lo + 1)
        for e, x in items:
            p[e - lo] = fmpq(x, 2 ** sh)
        m.append((fmpq_poly(p), lo))
    for l in 'qab':                             # one multiplier per letter is computed from the identity
        ids = [i for i, h in enumerate(hyps) if h[0] == l]
        i0 = [i for i in ids if hyps[i][1] == 1][0]
        r = lau(row[IDX[l]], Wt - d)
        for i in ids:
            if i != i0:
                r = ladd(r, (m[i][0], m[i][1] + hyps[i][3]), -hyps[i][1])
        m[i0] = (r[0], r[1] - hyps[i0][3])
    if not all(nn(F) for F in m):
        return None
    for n in (n0, n0 + 1, n0 + 2):
        Xn, Yn = XY(n)
        R = lau(dict(zip('XY', XY(n + d)))[mj] * C, Wt - n - d)
        R = ladd(R, lau(row[0] * Xn + row[1] * Yn, Wt - n - d), -1024)
        for F, h in zip(m, hyps):
            R = ladd(R, lmul(F, lau((Xn if h[2] == 'X' else Yn) * h[4], h[3] - n)), -1)
        if not nn(R):
            return None
    return key(c['row']), d, tuple(hyps), (f, g, mj, Wt, C), n0


def bound(state, n, h):
    f, g, mj, W, C = h
    s = state[2] + state[3] if f == 'q+a' else state[IDX[f]]
    return nn(ladd(lau(dict(zip('XY', XY(n)))[mj] * C, W - n), lau(s * g, W - n), -1024))


def fm(M):
    return [[fmpz_poly(list(p)) for p in r] for r in M]


def rowmul(row, M):
    return [sum((row[i] * M[i][j] for i in range(5)), NIL) for j in range(5)]


def unit(f):
    r = [NIL] * 5
    for l in f.split('+'):
        r[IDX[l]] = ONE
    return r


LET = {}
for g in (1, 2, 3):
    for e in [()] + [((k, s),) for k in 'ABC' for s in itertools.product((1, 2), repeat=2)] + [(('N', s),) for s in itertools.product((1, 2), repeat=3)]:
        ops = e + (('gap', (g,)),)
        LET.setdefault((matrix(ops), sum(sum(s) for _, s in ops)), ops)
LETTERS = [(fm(M), d, ops) for (M, d), ops in LET.items()]
STARTS = []
for s in itertools.product((1, 2), repeat=3):
    for g in (1, 2, 3):
        STARTS.append((coords(act('gap', (g,), compose(((0, 1), 2), ((0, 2), 1), [blk(x) for x in s]))), sum(s) + g))


def on_starts(a):
    w, h = a
    for v, n in STARTS:
        for i in w:                             # first letter first
            M, d, _ = LETTERS[i]
            v, n = [sum((M[r][j] * v[j] for j in range(5)), NIL) for r in range(5)], n + d
        if not bound(v, n, h):
            return False
    return True


def section6(have, pool):
    print('letters', len(LETTERS), 'start states', len(STARTS), 'in BALL1 with P:', all(on_starts(((), h)) for h in BALL1 + (P,)))
    print('BALL/22 inside BALL1:', all(s[4] <= b[4] for s in SMALL for b in BALL1 if s[:4] == b[:4]), 'and P there:',
          all(nn(ladd(lau(XY(n)[0] * 1024, 2 - n), lau(XY(n)[1], 2 - n), -(63 + 430) * T.numerator * fmpq(1, T.denominator))) for n in (5, 6, 7)))
    print('BALL1 inside c BALL, c = %.3f' % max(b[4] / s[4] for s in BALL for b in BALL1 if s[:4] == b[:4]))
    good = True
    todo = [((i,), rowmul(unit(h[0]), M), d, h) for h in BALL1 + (P,) for i, (M, d, _) in enumerate(LETTERS)]
    while todo:
        k = lambda x, hy: (key(x[1]), x[2], hy, x[3], 4)
        opn = [x for x in todo if k(x, BALL1) not in have]
        a = all(k(x, SMALL) in have for x in opn)
        b = all(pool.map(on_starts, [(x[0], x[3]) for x in opn]))
        print('words of %d letters: needed %d, without certificate %d; those from BALL/22: %s, from the start states: %s' % (
            len(todo[0][0]), len(todo), len(opn), a, b), flush=True)
        good &= a and b
        if len(opn) > 1000:
            return False
        todo = [((i,) + x[0], rowmul(x[1], M), x[2] + d, x[3]) for x in opn for i, (M, d, _) in enumerate(LETTERS)]
    return good


def box(W, c, r=1):
    return tuple((s, g, {'q': 'X', 'a': 'X', 'b': 'Y'}[s], W, math.floor(c[s] * r)) for s in 'qab' for g in (1, -1))


def section4(have):
    words = lambda l: list(itertools.combinations_with_replacement((1, 2, 3), l))
    A, B = matrix((('gap', (1, 2)),)), matrix((('gap', (2, 1)),))
    mats = {d: fm(matrix((('gap', (d,)),))) for d in (1, 2, 3)}
    mm = lambda M, N: [rowmul(r, N) for r in M]
    print('joining blocks commutes:', all(mm(mats[i], mats[j]) == mm(mats[j], mats[i]) for i in mats for j in mats) and A == B)
    good = True
    rules = [(4, 5, Fraction(8, 5), ONE_, 3), (8, 4, Fraction(5, 4), ONE_, 3), (4, 4, Fraction(21, 25), SHAPE, 5), (8, 3, Fraction(19, 20), SHAPE, 5)]
    for W, L, r, src, n0 in rules:
        ok = all((key(rowmul(unit(t[0]), fm(matrix((('gap', w),))))), sum(w), box(W, src), t, n0) in have for w in words(L) for t in box(W - 1, SHAPE, r))
        print('  %d blocks, weight %d -> %d, factor %s: %s' % (L, W, W - 1, r, ok)); good &= ok
    tg = [h[:4] + (math.floor(h[4] * Fraction(3, 4)),) for h in BALL]
    ok = all((key(rowmul(unit(t[0]), fm(matrix((('gap', w),))))), sum(w), box(3, SHAPE), t, 5) in have for w in words(9) for t in tg)
    print('  9 blocks, weight 3 -> 3/4 BALL:', ok); good &= ok
    kap = Fraction(157, 128)
    ok = kap >= 1 + 4 * T * Fraction(472, 1024) and all(nn(ladd(lau(XY(n)[0], 2 - n), lau(XY(n)[1], 2 - n), -frac(2 * T * Fraction(63 + 430, 1024) / (kap - 1)))) for n in (5, 6, 7))
    print('kappa = 157/128 admissible:', ok); good &= ok
    G = {}
    for m in range(3, 9):
        W, c, n = 2 * (m - 1), kap ** (m - 1), 0
        r = Fraction(5, 4), 4
        if W < 8: r = Fraction(8, 5), 5
        W, c, n = W - 1, c * r[0], n + r[1]
        while W > 3:
            r = (Fraction(19, 20), 3) if W >= 8 else (Fraction(21, 25), 4)
            W, c, n = W - 1, c * r[0], n + r[1]
        c, n = c * Fraction(3, 4), n + 9
        while c > T:
            c, n = c * Fraction(9, 25), n + 8
        G[m] = n
    print('G(m):', G, 'as claimed:', G == {3: 46, 4: 54, 5: 61, 6: 67, 7: 73, 8: 79})
    c, n = max(Fraction(b[4], s[4]) for s in BALL for b in BALL1 if s[:4] == b[:4]), 2
    while c > T:
        c, n = c * Fraction(9, 25), n + 8
    print('after a simple group: %d <= 46: %s' % (n, n <= 46))
    return good and n <= 46


def control(line):
    """lower the target constant just below what a start state needs after this word: must be rejected"""
    c = json.loads(line); row = [fmpz_poly(p) for p in c['row']]; f, g, mj, W, C = c['target']
    cf = lambda p, e, k: sum(int(x) * coef(3 * j + e, k - j) * math.perm(k, j) for j, x in enumerate(p.coeffs()[:k + 1]))
    need = Fraction(0)
    for v, n in STARTS:
        s, n = sum((row[j] * v[j] for j in range(5)), NIL) * g * 1024, n + c['d']
        for k in range(1, 41):
            y = cf(dict(zip('XY', XY(n)))[mj], W - n, k)
            if y > 0:
                need = max(need, Fraction(cf(s, W - n, k), y))
    assert need <= C
    if need <= 0:
        return None
    lo = math.ceil(need) - 1
    c['target'][4] = lo
    return check(json.dumps(c)) is None, float(need / C)


if __name__ == '__main__':
    lines = open(sys.argv[1]).read().split('\n')[:-1]
    with Pool(4) as pool:
        if len(sys.argv) > 2:                   # check_certs.py FILE control
            import random
            L = [l for l in lines if json.loads(l)['hyps'] == [list(h) for h in BALL1]]
            r = [x for x in pool.map(control, random.Random(3).sample(L, 200)) if x]
            print('control: false statements %d, rejected %d; largest needed/claimed constant %.4f' % (len(r), sum(x[0] for x in r), max(x[1] for x in r)))
            sys.exit()
        res = pool.map(check, lines, chunksize=16)
        print('certificates', len(lines), 'rejected', sum(r is None for r in res), flush=True)
        have = {r for r in res if r}
        print('section 4:', section4(have))
        print('section 6:', section6(have, pool))
