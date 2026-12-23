"""Search for violations of theorems F and G on large trees, without the sum formula: for every rooted pair the tables
N = sum z^l(T) and D = sum z^l(T) (l(S)-l(T)) by messages.  Then [z^k]Delta > 0 for every k >= 1 with n >= 3k+3, and the
first coefficients of F.   usage: hunt.py F-pairs G-pairs pairs-outside-G(small gaps)"""
import random, sys
from multiprocessing import Pool
from core import *


def comp(T, S, arms):
    """arms: (N, D or None, leaves).  Blocks first, then the changed arms."""
    bl = [i for i, a in enumerate(arms) if a[1] is None]; ch = [i for i in range(len(arms)) if i not in bl]
    keys = [[k for k, v in a[0].items() if v] for a in arms]
    acc = {}
    for ks in itertools.product(*keys):
        (r, c), (s, e) = run(T, [k[0] for k in ks]), run(S, [k[1] for k in ks])
        w = Zz ** c
        for i in bl: w = w * arms[i][0][ks[i]]
        key = tuple(ks[i] for i in ch), r, s
        A = acc.setdefault(key, [Z0, Z0]); A[0] += w; A[1] += w * (e - c)
    N, D = {}, {}
    for (ks, r, s), (A, B) in acc.items():
        p, dp = Z1, Z0
        for i, k in zip(ch, ks):
            n, d = arms[i][0][k], arms[i][1].get(k, Z0)
            p, dp = p * n, dp * n + p * d
        N[r, s] = N.get((r, s), Z0) + A * p; D[r, s] = D.get((r, s), Z0) + B * p + A * dp
    return N, D, sum(a[2] for a in arms)


B = lambda d: (blk(d), None, d)
SZ = [lambda r: 1, lambda r: 2, lambda r: r.choice((1, 2)), lambda r: r.choice((2, 2, 2, 1)), lambda r: r.choice((1, 1, 1, 2, 3)),
      lambda r: r.choice((1, 2, 3, 4, 7)), lambda r: r.choice((1, 1, 1, 1, 12))]


def block(st, sz, r): return comp((0, 1), (0, 1), [st, B(sz(r))])


def gap(st, g, sz, r):
    for _ in range(g): st = block(st, sz, r)
    return st


def chain(st, m, sz, r, kinds, free):
    """m exchanges along a path, starting from the state st (None: from the free end)"""
    for i in range(m):
        k = r.choice(kinds)
        if st is None:
            st = comp(((0, 1), 2), ((0, 2), 1), [B(sz(r)) for _ in range(3)])
        else:
            T, S = KIND[k]; st = comp(T, S, [st] + [B(sz(r)) for _ in range(3 if k == 'N' else 2)])
        if i < m - 1:
            while r.random() < free: st = block(st, sz, r)
    return st


def rt(m, r):
    x = list(range(m))
    while len(x) > 1:
        a = x.pop(r.randrange(len(x))); b = x.pop(r.randrange(len(x))); x.append((a, b))
    return x[0]


def cl(t):
    out = set()
    def go(t):
        s = frozenset([t]) if isinstance(t, int) else go(t[0]) | go(t[1]); out.add(s); return s
    go(t); return out


def group(arms, m, sz, r):
    while True:
        T, S = rt(m - 1, r), rt(m - 1, r)
        if cl(T) != cl(S): break
    a = arms + [B(sz(r)) for _ in range(m - 1 - len(arms))]; r.shuffle(a)
    return comp(T, S, a)


def tree(r, depth, sz, G):
    """pair right behind an event; G() = number of free vertices between two events"""
    k = 'leaf' if depth == 0 else r.choice(('chain', 'chain', 'group', 'branch'))
    kinds = r.choice(('ABCN', 'A', 'B', 'C', 'N', 'AB', 'BN', 'CN'))
    if k == 'leaf':
        return chain(None, r.randint(1, 8), sz, r, kinds, r.choice((0, 0, .3))) if r.random() < .75 else group([], r.randint(5, 8), sz, r)
    arms = [gap(tree(r, depth - 1, sz, G), G(), sz, r) for _ in range(1 if k == 'chain' else 2)]
    if k == 'chain': return chain(arms[0], r.randint(1, 8), sz, r, kinds, r.choice((0, 0, .3)))
    if k == 'branch': return comp((0, 1), (0, 1), arms)
    return group(arms, r.randint(4, 6), sz, r)


def job(a):
    seed, mode = a; r = random.Random(repr(a)); sz = r.choice(SZ)
    if mode == 'F':
        st = chain(None, r.randint(2, r.choice((4, 10, 40))), sz, r, r.choice(('ABCN', 'A', 'B', 'C', 'N', 'AB', 'AC', 'BC', 'BN', 'CN', 'AN')), r.choice((0, 0, 0, .2)))
    else:
        st = tree(r, r.choice((1, 1, 2)), sz, (lambda: 95 + r.choice((0, 0, 1, 2, 3))) if mode == 'G' else (lambda: r.randint(0, 3)))
    N, D, n = comp((0, 1), (0, 1), [st, B(sz(r))])
    x, y = XY(n)
    assert sum((v for k, v in N.items() if k[0] == 1), Z0) == x and sum((v for k, v in N.items() if k[0] == 3), Z0) == y
    H = sum(D.values(), Z0); R, rem = divmod(H, fmpz_poly([0, 2, -2])); assert not rem and R
    viol = any(int(H[k]) <= 0 for k in range(1, (n - 3) // 3 + 1))
    out = n % 3 == 2 and int(H[(n - 2) // 3]) <= 0
    pp = None if n > 260 else min(wcoef(inz(R, 8 - n), 80)) <= 0
    return mode, n, viol, pp, n % 3 == 2, out


if __name__ == '__main__':
    jobs = [(i, m) for m, c in zip('FGX', map(int, sys.argv[1:])) for i in range(c)]
    random.Random(0).shuffle(jobs)
    with Pool(4) as p: R = p.map(job, jobs, chunksize=1)
    for m, nm in (('F', 'theorem F'), ('G', 'theorem G, gaps 95 to 98'), ('X', 'OUTSIDE theorem G: gaps 0 to 3')):
        q = [x for x in R if x[0] == m]
        if q: print(nm, '| pairs', len(q), '| leaves', min(x[1] for x in q), '-', max(x[1] for x in q), '| conjecture violated', sum(x[2] for x in q),
                    '| P+ (80 coefficients): tested', sum(x[3] is not None for x in q), 'violated', sum(x[3] is True for x in q),
                    '| control n = 3k+2: not positive %d of %d' % (sum(x[5] for x in q), sum(x[4] for x in q)))
