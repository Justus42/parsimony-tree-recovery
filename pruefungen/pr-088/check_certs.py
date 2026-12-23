"""Checks the certificates (untrusted multipliers) for theorems A and B with own maps, own list of cases."""
import json, re
from multiprocessing import Pool
from own import *

BALL = [tuple(h) for h in json.load(open(os.path.join(VT, 'ergebnisse', 'constants.json')))]
IDX = {'q': 2, 'a': 3, 'b': 4}
GAPS = list(itertools.combinations_with_replacement((1, 2, 3), 2)) + list(itertools.combinations_with_replacement((1, 2), 3))
EXCH = [(k, s) for k in 'ABC' for s in itertools.product((1, 2), repeat=2)] + [('N', s) for s in itertools.product((1, 2), repeat=3)]
STEPS = [(('gap', g),) for g in GAPS] + [(e, ('gap', g)) for e in EXCH for g in GAPS]


def parse(name):
    m = re.fullmatch(r'(?:([ABCN])(\d+))?gap\((.*)\)', name)
    g = ('gap', tuple(int(x) for x in m[3].split(',')))
    return ((m[1], tuple(map(int, m[2]))), g) if m[1] else (g,)


def leaves(ops):
    return sum(sum(s) for _, s in ops)


def check(line):
    """verifies one certificate; returns the statement proved: (matrix, d, hyps, target, n0)"""
    c = json.loads(line)
    if c['m'] is None:
        return None
    t = c['tag']
    ops = sum([list(parse(x)) for x in t[1:]], []) if isinstance(t[1], str) else [('gap', tuple(t[1:]))]
    M, d = matrix(ops), leaves(ops)
    assert d == c['d']
    f, g, mj, Wt, C = c['target']
    sel = [2, 3] if f == 'q+a' else [IDX[f]]
    row = [sum((fmpz_poly(list(M[i][j])) for i in sel), NIL) * g for j in range(5)]
    hyps = [tuple(h) for h in c['hyps']]
    m = []
    for items, sh in c['m']:
        lo = min([e for e, _ in items], default=0)
        P = [0] * (max([e for e, _ in items], default=0) - lo + 1)
        for e, x in items:
            P[e - lo] = fmpq(x, 2 ** sh)
        m.append((fmpq_poly(P), lo))
    for l in 'qab':                                    # solve row_l u^(Wt-d) = sum_h g_h m_h u^(W_h) for one m_h
        ids = [i for i, h in enumerate(hyps) if h[0] == l]
        i0 = [i for i in ids if hyps[i][1] == 1][0]
        r = lau(row[IDX[l]], Wt - d)
        for i in ids:
            if i != i0:
                r = ladd(r, (m[i][0], m[i][1] + hyps[i][3]), -hyps[i][1])
        m[i0] = (r[0], r[1] - hyps[i0][3])
    for F in m:
        if not nn(F):
            return 'BAD multiplier', t
    n0 = c['n0']
    for n in (n0, n0 + 1, n0 + 2):
        Xn, Yn = XY(n)
        big = dict(zip('XY', XY(n + d)))[mj]
        R = lau(big * C, Wt - n - d)
        R = ladd(R, lau(row[0] * Xn + row[1] * Yn, Wt - n - d), -1024)
        for F, h in zip(m, hyps):
            R = ladd(R, lmul(F, lau((Xn if h[2] == 'X' else Yn) * h[4], h[3] - n)), -1)
        if not nn(R):
            return 'BAD residual', t, n
    return (M, d, tuple(hyps), (f, g, mj, Wt, C), n0)


def bound(state, n, h):
    f, g, mj, W, C = h
    return nn(ladd(lau(dict(zip('XY', XY(n)))[mj] * C, W - n), lau(state[IDX[f]] * g, W - n), -1024))


def P_ok(state, n):
    return nn(lau(XY(n)[0] - state[2] - state[3], 2 - n))


def main():
    lines = open(CERTS).read().split('\n')[:-1]
    with Pool(4) as pool:
        res = pool.map(check, lines, chunksize=16)
    print('certificates', len(lines), 'without proposal', sum(r is None for r in res),
          'rejected', sum(r is not None and isinstance(r[0], str) for r in res))
    for r in res:
        if r is not None and isinstance(r[0], str):
            print(r)
    have = {r for r in res if r is not None and not isinstance(r[0], str)}
    ball, P = tuple(BALL), ('q+a', 1, 'X', 2, 1024)
    # ----- theorem A
    st = []
    for s in itertools.product((1, 2), repeat=3):
        for g in GAPS:
            v = act('gap', g, compose(((0, 1), 2), ((0, 2), 1), [blk(x) for x in s]))
            v = coords(v); n = sum(s) + sum(g)
            assert (v[0], v[1]) == XY(n)
            st.append((v, n))
    print('1. start states', len(st), all(bound(v, n, h) for v, n in st for h in BALL), all(P_ok(v, n) for v, n in st))
    mats = {ops: matrix(ops) for ops in STEPS}
    print('2. steps', len(STEPS), 'distinct', len(set(mats.values())), 'ball into itself:',
          all((mats[o], leaves(o), ball, h, 5) in have for o in STEPS for h in BALL))
    bad = [o for o in STEPS if (mats[o], leaves(o), ball, P, 5) not in have]
    print('3. no direct certificate for P:', len(bad), bad)
    ok = all((matrix(o1 + o2), leaves(o1 + o2), ball, P, 5) in have for o2 in bad for o1 in STEPS)
    M3 = lambda o, v: [sum((fmpz_poly(list(mats[o][i][j])) * v[j] for j in range(5)), NIL) for i in range(5)]
    ok2 = all(P_ok(M3(o, v), n + leaves(o)) for o in bad for v, n in st)
    print('   with every step before:', ok, ' on the start states:', ok2)
    # ----- theorem B
    C = {h[:4]: h[4] for h in BALL}
    sc = lambda r: [h[:4] + (math.floor(h[4] * r),) for h in BALL]
    words = lambda l: list(itertools.combinations_with_replacement((1, 2, 3), l))
    hv = lambda w, hy, ts, n0: all((matrix((('gap', w),)), sum(w), tuple(hy), t, n0) in have for t in ts)
    r1, r2 = Fraction(11, 20), Fraction(9, 25)
    assert r1 * r2 < Fraction(1, 5)
    print('B. 7 blocks', all(hv(w, BALL, sc(r1), 5) for w in words(7)), ' 8,9 blocks', all(hv(w, BALL, sc(r2), 5) for l in (8, 9) for w in words(l)))
    small = tuple(h[:4] + (math.ceil(Fraction(h[4], 5)),) for h in BALL)
    print('   P after a step from BALL/5:', all((mats[o], leaves(o), small, P, 5) in have for o in STEPS))
    # majorants on cells, denominators cleared by fractions; arms: ball/5 with n = 5,6,7, or a block 1,2,3
    U = Fraction(1, 5 * 1024)
    def maj(n, ball):
        X_, Y_ = map(lambda p: fmpq_poly(list(p.coeffs())), XY(n))
        c = lambda f, g, W: frac(C[f, g, 'Y', W] * U) if ball else 0
        t = {}
        for (r, s) in CELLS:
            if r and r == s: t[r, s] = (X_ + Y_ * (c('q', -1, 2) + c('a', -1, 2)), 2)
            elif r == s: t[r, s] = (Y_ * (1 + 2 * c('b', -1, 1)), 1)
            else:
                l = 'q' if r and s else 'a' if r else 'b'
                t[r, s] = (Y_ * max(c(l, 1, 1), c(l, -1, 1)), 1)
        return t
    for n in (5, 6, 7):                 # lower side of p and o, and P in BALL/5
        X_, Y_ = XY(n)
        cc = lambda f, g, W: C[f, g, 'Y', W]
        lo = cc('q', 1, 2) + cc('a', 1, 2)
        up = cc('q', -1, 2) + cc('a', -1, 2)
        assert nn(lau(X_ * 2 * 5120 - Y_ * (lo - up), 2 - n)) and nn(lau(X_ * 5120 - Y_ * lo, 2 - n))
        assert nn(lau(Y_ * (2 * 5120 + 2 * cc('b', -1, 1) - 2 * cc('b', 1, 1)), 1 - n))
    def box(T, S, configs, W, consts):
        ok = True
        for arms in configs:
            mj = [maj(n, b) for n, b in arms]
            tot = {'q': fmpq_poly([0]), 'a': fmpq_poly([0]), 'b': fmpq_poly([0])}
            for cs in itertools.product(CELLS, repeat=len(arms)):
                (r, c), (s, _) = ev(T, [x[0] for x in cs]), ev(S, [x[1] for x in cs])
                l = {(1, -1): 'q', (1, 0): 'a', (0, 1): 'b'}.get((r, s))
                if l:
                    p, w = fmpq_poly([0] * c + [1]), -3 * c
                    for x, m_ in zip(cs, mj):
                        p, w = p * m_[x][0], w + m_[x][1]
                    if p:
                        assert w <= W
                        tot[l] += p
            N = sum(n for n, _ in arms)
            for l, k in zip('qab', consts):
                ok &= nn(lau(fmpq_poly(list(XY(N)[0].coeffs())) * fmpq(k, 1024) - tot[l], W - N))
        return ok
    A5, B3 = [(n, True) for n in (5, 6, 7)], [(d, False) for d in (1, 2, 3)]
    cj, cn = (78, 491, 666), (86, 639, 770)
    print('   branching box', box(J, J, list(itertools.product(A5, repeat=2)), 3, cj))
    print('   exchange box', box(((0, 1), 2), ((0, 2), 1), [c for c in itertools.product(A5 + B3, repeat=3) if sum(b for _, b in c) > 1], 5, cn))
    for nm, k, W in (('branching', cj, 3), ('exchange', cn, 5)):
        hy = [(x, g, 'X', W, c) for x, c in zip('qab', k) for g in (1, -1)]
        print('   9 blocks after', nm, all(hv(w, hy, sc(r1), 10) for w in words(9)))


if __name__ == '__main__':
    main()
