"""Direct test of theorems A and B on large trees, without theorem 3: tables N (number) and D (sum of s-t), both by
messages of T and S.  Also smaller gaps than the theorems allow."""
import random, sys
from multiprocessing import Pool
from own import *

def comp(T, S, arms):
    N, D = {}, {}
    for cs in itertools.product(*[list(a[0].keys()) for a in arms]):
        (r, c), (s, e) = ev(T, [x[0] for x in cs]), ev(S, [x[1] for x in cs])
        w, dw = ONE, NIL
        for x, a in zip(cs, arms):
            dw = dw * a[0][x] + w * a[1].get(x, NIL); w = w * a[0][x]
        z = Z ** c
        N[r, s] = N.get((r, s), NIL) + w * z
        D[r, s] = D.get((r, s), NIL) + (dw + w * (e - c)) * z
    return N, D


def B_(d): return blk(d), {}
def join(a, b): return comp(J, J, [a, b])
def exch(a, b, c, swap): return comp(((0, 1), 2), ((0, 2), 1) if swap else ((1, 2), 0), [a, b, c])


def finish(a):
    return sum(join(a, B_(1))[1].values(), NIL)


def gap(st, n, g, sz, rnd):
    for _ in range(g):
        d = sz(rnd); st = join(st, B_(d)); n += d
    return st, n


SZ = [lambda r: 1, lambda r: 2, lambda r: r.choice((1, 2)), lambda r: r.choice((1, 2, 3, 4, 5, 9)), lambda r: r.choice((1, 1, 1, 2, 7))]


def simple(st, n, sz, rnd):
    k = rnd.choice('ABCN'); w = rnd.random() < .5
    b, c = sz(rnd), sz(rnd)
    if k == 'A': return exch(st, B_(b), B_(c), True), n + b + c
    if k == 'B': return exch(st, B_(b), B_(c), False), n + b + c
    if k == 'C': return exch(B_(b), B_(c), st, w), n + b + c
    d = sz(rnd); return join(st, exch(B_(b), B_(c), B_(d), w)), n + b + c + d


def pathA(rnd, r, gaps, sz):
    a = sz(rnd); st, n = B_(a), a
    for i in range(r):
        st, n = simple(st, n, sz, rnd)
        if i < r - 1: st, n = gap(st, n, rnd.choice(gaps), sz, rnd)
    return st, n


def treeB(rnd, depth, g2, gb, sz):
    """state right after an event; all gaps next to branchings / big exchanges have g in gb"""
    if depth == 0 or rnd.random() < .15:
        return pathA(rnd, rnd.randint(1, 3), g2, sz)
    arms = []
    k = rnd.choice(('branch', 'big2', 'big3'))
    for _ in range(3 if k == 'big3' else 2):
        s, n = treeB(rnd, depth - 1, g2, gb, sz)
        arms.append(gap(s, n, rnd.choice(gb), sz, rnd))
    if k == 'branch': st, n = join(arms[0][0], arms[1][0]), arms[0][1] + arms[1][1]
    else:
        if k == 'big2':
            d = sz(rnd); arms.append((B_(d), d))
        rnd.shuffle(arms); st, n = exch(*[a[0] for a in arms], rnd.random() < .5), sum(a[1] for a in arms)
    if rnd.random() < .5:
        st, n = gap(st, n, rnd.choice(gb), sz, rnd); st, n = simple(st, n, sz, rnd)
    return st, n


def job(a):
    seed, mode = a; rnd = random.Random(repr(a)); sz = rnd.choice(SZ)
    if mode == 'A': st, n = pathA(rnd, rnd.randint(2, 9), (2, 2, 2, 3), sz)
    elif mode == 'A0': st, n = pathA(rnd, rnd.randint(2, 9), (0,), sz)
    elif mode == 'A1': st, n = pathA(rnd, rnd.randint(2, 9), (1,), sz)
    elif mode == 'B': st, n = treeB(rnd, rnd.choice((1, 1, 2)), (2, 3), (17, 18), sz)
    else: st, n = treeB(rnd, rnd.choice((1, 2, 3)), (0, 1, 2), (0, 1, 2), sz)
    H = finish(st); n += 1
    R, rem = divmod(H, fmpz_poly([0, 2]) * fmpz_poly([1, -1])); assert not rem
    fine = all(int(H[k]) > 0 for k in range(1, (n - 3) // 3 + 1))
    return mode, fine, nonneg(lau(R, 8 - n), True, 200)[0], n


if __name__ == '__main__':
    jobs = [(i, m) for m, c in zip(('A', 'A0', 'A1', 'B', 'B0'), map(int, sys.argv[1:])) for i in range(c)]
    random.Random(0).shuffle(jobs)
    with Pool(4) as p: r = p.map(job, jobs, chunksize=4)
    for m in ('A', 'A1', 'A0', 'B', 'B0'):
        q = [x for x in r if x[0] == m]
        if q: print(m, 'pairs', len(q), 'n', min(x[3] for x in q), '-', max(x[3] for x in q), '| conjecture violated', sum(not x[1] for x in q), '| P+ false', sum(x[2] is False for x in q), 'undecided', sum(x[2] is None for x in q))
