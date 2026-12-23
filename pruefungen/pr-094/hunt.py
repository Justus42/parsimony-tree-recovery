"""Search for violations of theorems C and D on large trees, without the sum formula: tables N (number of characters) and
D (sum of s-t) by messages of T and S.  Then [z^k]Delta > 0 is tested for every k with n >= 3k+3, and P+ for small n.
usage: hunt.py  D-pairs  C-pairs  C-pairs-with-simple-top  mixed-small-gap-pairs(outside the theorems)"""
import os, random, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import *

GM = {3: 46, 4: 54, 5: 61, 6: 67, 7: 73, 8: 79}


def comp(T, S, arms):
    """arms: (N, D, leaves); arms with D = {} are blocks and are summed first"""
    bl = [i for i, a in enumerate(arms) if not a[1]]; ch = [i for i, a in enumerate(arms) if a[1]]
    acc = {}
    for cs in itertools.product(*[list(arms[i][0].items()) for i in bl]):
        w = ONE
        for x in cs: w = w * x[1]
        for cc in itertools.product(*[list(arms[i][0]) for i in ch]):
            f, g = [0] * len(arms), [0] * len(arms)
            for i, x in list(zip(bl, [c[0] for c in cs])) + list(zip(ch, cc)): f[i], g[i] = x
            (r, c), (s, e) = ev(T, f), ev(S, g)
            A = acc.setdefault((cc, r, s), [NIL, NIL]); v = w * Z ** c
            A[0] += v; A[1] += v * (e - c)
    N, D = {}, {}
    for (cc, r, s), (A, B) in acc.items():
        p, dp = ONE, NIL
        for i, x in zip(ch, cc):
            dp = dp * arms[i][0][x] + p * arms[i][1].get(x, NIL); p = p * arms[i][0][x]
        N[r, s] = N.get((r, s), NIL) + A * p
        D[r, s] = D.get((r, s), NIL) + B * p + A * dp
    return N, D, sum(a[2] for a in arms)


def B(d): return blk(d), {}, d
def gap(st, g, sz, rnd):
    for _ in range(g): st = comp(J, J, [st, B(sz(rnd))])
    return st


def rt(m, rnd):
    x = list(range(m))
    while len(x) > 1:
        a = x.pop(rnd.randrange(len(x))); b = x.pop(rnd.randrange(len(x))); x.append((a, b))
    return x[0]


def clus(t):
    out = set()
    def go(t):
        s = frozenset([t]) if isinstance(t, int) else go(t[0]) | go(t[1]); out.add(s); return s
    go(t); return out


def group(m, arms, sz, rnd):
    """random group with m arms, one of them outward, `arms` = changed arms, the rest blocks; T_v != S_v"""
    while True:
        T, S = rt(m - 1, rnd), rt(m - 1, rnd)
        if clus(T) != clus(S): break
    a = list(arms) + [B(sz(rnd)) for _ in range(m - 1 - len(arms))]; rnd.shuffle(a)
    return comp(T, S, a)


SZ = [lambda r: 1, lambda r: 2, lambda r: r.choice((1, 2)), lambda r: r.choice((1, 1, 1, 2, 3)), lambda r: r.choice((1, 2, 3, 4, 7)), lambda r: r.choice((2, 2, 2, 1))]
simple = lambda arms, sz, rnd: group(4, arms, sz, rnd)


def pathD(rnd, sz, gaps):
    """theorem D: kinds A, B, C (group with 4 arms on the path) and N (exchange beside the path)"""
    r = rnd.randint(2, 14); st = None
    pN = rnd.choice((0, .3, 1))
    for i in range(r):
        if rnd.random() < pN:
            x = simple([], sz, rnd)
            st = comp(J, J, [st if st else B(sz(rnd)), x])
        else:
            st = simple([st] if st else [], sz, rnd)
        if i < r - 1: st = gap(st, rnd.choice(gaps), sz, rnd)
    return st


def tree(rnd, depth, sz, big):
    """(state right after an event, G of the event, is it simple)"""
    k = 'leaf' if depth == 0 else rnd.choice(('chain', 'group', 'group', 'branch', 'simple'))
    if k == 'leaf':
        m = rnd.randint(4, 8); return simple([], sz, rnd) if m == 4 else group(m, [], sz, rnd), (46 if m == 4 else GM[m]), m == 4
    n = 1 if k in ('chain', 'simple') else 2
    ch = [tree(rnd, depth - 1, sz, big) for _ in range(n)]
    if k in ('chain', 'simple'): m, G, si = 4, 46, True
    elif k == 'branch': m, G, si = 3, 46, False
    else: m = rnd.randint(4, 7); G, si = GM[m], False
    arms = []
    for st, g, s in ch:
        d = rnd.choice((1, 1, 2)) if s and si else max(g, G) + rnd.randint(0, 1)
        arms.append(gap(st, d if big else rnd.randint(0, 2), sz, rnd))
    if k == 'branch': return comp(J, J, arms), G, False
    st = simple(arms, sz, rnd) if si else group(m, arms, sz, rnd)
    if k == 'chain':                                  # several simple ones with one free vertex
        for _ in range(rnd.randint(1, 4)):
            st = simple([gap(st, 1 if big else rnd.randint(0, 1), sz, rnd)], sz, rnd)
    return st, G, si


def job(a):
    seed, mode = a; rnd = random.Random(repr(a)); sz = rnd.choice(SZ)
    if mode == 'D': st = pathD(rnd, sz, (1, 1, 1, 2))
    elif mode == 'T':                                 # both neighbours of a simple top group lie below it, gap 1
        arms = []
        for _ in range(2): arms.append(gap(pathD(rnd, sz, (1,)), 1, sz, rnd))
        st = simple(arms, sz, rnd)
    else: st = tree(rnd, rnd.choice((1, 1, 2)) if mode == 'C' else rnd.choice((1, 2, 3)), sz, mode == 'C')[0]
    N, D, n = comp(J, J, [st, B(1)])
    H = sum(D.values(), NIL); R, rem = divmod(H, fmpz_poly([0, 2]) * fmpz_poly([1, -1])); assert not rem and H
    q = [Fraction(int(H[k]), 2) for k in range(1, (n - 3) // 3 + 1)]
    outside = n % 3 == 2 and int(H[(n - 2) // 3]) <= 0          # control: k = (n-2)/3 is just outside the range
    x_, y_ = XY(n); assert sum((N[c] for c in N if c[0] == 1), NIL) == x_ and sum((N[c] for c in N if c[0] == 0), NIL) == y_
    return mode, all(x > 0 for x in q), nonneg(lau(R, 8 - n), True, 200)[0] if n <= 120 else 'skipped', n, n % 3 == 2, outside


if __name__ == '__main__':
    jobs = [(i, m) for m, c in zip('DCTX', map(int, sys.argv[1:])) for i in range(c)]
    random.Random(0).shuffle(jobs)
    with Pool(4) as p: r = p.map(job, jobs, chunksize=1)
    for m, nm in (('D', 'theorem D, gap 1-2'), ('T', 'simple top, gap 1'), ('C', 'theorem C, literal gaps'), ('X', 'OUTSIDE: groups with gaps 0-2')):
        q = [x for x in r if x[0] == m]
        if q: print(nm, '| pairs', len(q), 'leaves', min(x[3] for x in q), '-', max(x[3] for x in q), '| conjecture violated', sum(not x[1] for x in q),
                    '| P+ tested', sum(x[2] != 'skipped' for x in q), 'false', sum(x[2] is False for x in q), 'undecided', sum(x[2] is None for x in q),
                    '| control n = 3k+2: %d of %d not positive' % (sum(x[5] for x in q), sum(x[4] for x in q)), flush=True)
