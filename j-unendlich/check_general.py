"""Exact checks for BERICHT.md, sections 1, 4 and 5 (plain Fitch over all colourings, Python integers).
 formula   : split J = F1 + F2 for S° != T°, and the signs of F1, F2, on random pairs
 together  : 'put i and j together in S first' fails (n=11: next to i or j; n=15: at every place)
 best      : the tightest pairs found by search.cpp
 limit     : J-infinity as the limit of J*"""
import itertools, random, sys
from fractions import Fraction as Fr

def leaves(t): return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])
def fitch(t, x):
    if isinstance(t, int): return x[t], 0            # sets as bit masks 1, 2, 3
    a, c = fitch(t[0], x); b, d = fitch(t[1], x)
    return (a & b, c + d) if a & b else (a | b, c + d + 1)
def drop(t, R):
    if isinstance(t, int): return None if t in R else t
    a, b = drop(t[0], R), drop(t[1], R)
    return b if a is None else a if b is None else (a, b)
def places(t, new):
    """all trees with the subtree new attached to an edge of t (t rooted at leaf 0: only the part below)"""
    yield (t, new)
    if not isinstance(t, int):
        for a in places(t[0], new): yield (a, t[1])
        for b in places(t[1], new): yield (t[0], b)
def colourings(ls):
    for c in itertools.product((1, 2), repeat=len(ls)): yield dict(zip(ls, c))
def lam(T, Ss):
    ls = leaves(T); n = len(ls); out = [0] * len(Ss)
    for x in colourings(ls):
        if x[0] == 2: continue                       # colour symmetry
        t = fitch(T, x)[1]; w = -3 * t * t + (2 * n - 7) * t
        for q, S in enumerate(Ss): out[q] += 2 * w * (fitch(S, x)[1] - t)
    return out
def rnd(ls, rng):
    t = ls[1]
    for l in ls[2:]: t = rng.choice(list(places(t, l)))
    return (ls[0], t)
def is_cherry(t, i, j):
    return not isinstance(t, int) and (set(t) == {i, j} if all(isinstance(a, int) for a in t) else is_cherry(t[0], i, j) or is_cherry(t[1], i, j))
def spr(t, rng):
    l = rng.choice(leaves(t)[1:]); r = drop(t, {l}); return (0, rng.choice(list(places(r[1], l))))

def formula(n, cases, seed):
    rng = random.Random(seed); i, j = n - 2, n - 1; neg = [0, 0, 0]; m = 0
    while m < cases:
        T0 = rnd(list(range(n - 2)), rng); T = (0, rng.choice(list(places(T0[1], (i, j)))))
        S = rnd(list(range(n)), rng)
        if rng.random() < .7:
            S = T
            for _ in range(rng.randint(2, 4)): S = spr(S, rng)
        S0 = drop(S, {i, j}); 
        if is_cherry(S, i, j): continue
        F1 = F2 = 0
        for y in colourings(list(range(n - 2))):
            t0, s0 = fitch(T0, y)[1], fitch(S0, y)[1]; a = b = ab = 0; eq = []
            for ci, cj in itertools.product((1, 2), repeat=2):
                x = dict(y); x[i], x[j] = ci, cj
                al, be = fitch(T, x)[1] - t0, fitch(S, x)[1] - s0
                a += al; b += be; ab += al * (be - 1); eq += [al] if ci == cj else []
            dec = int(sum(eq) == 1)
            F1 += (-3 * t0 * t0 + (2 * n - 7) * t0) * (s0 - t0 + b - a)
            F2 += (2 * n - 10 - 6 * t0) * (dec * (s0 - t0) + ab)
        J = lam(T, [S])[0] - 3 * lam(T0, [S0])[0]
        assert J == F1 + F2
        for q, v in enumerate((J, F1, F2)): neg[q] += v < 0
        m += 1
    print(f'n={n}: J = F1 + F2 in {m} random cases; negative: J {neg[0]}, F1 {neg[1]}, F2 {neg[2]}')

BEST = [((0,(((6,7),1),((2,(5,3)),4))), (0,(4,((3,((6,(7,1)),5)),2)))),
        ((0,((4,(((2,1),3),6)),(5,(7,8)))), (0,((3,6),(((7,((2,1),8)),5),4)))),
        ((0,((6,(((2,((3,(8,9)),1)),7),5)),4)), (0,(((8,(3,9)),4),(6,((7,(2,1)),5))))),
        ((0,((((8,(6,(2,5))),7),1),(4,((9,10),3)))), (0,(4,(1,((7,((10,((2,5),9)),3)),(8,6)))))),
        ((0,((8,((9,((5,(2,7)),4)),6)),(((10,11),3),1))), (0,(1,(((((5,(2,(7,(11,(3,10))))),4),9),6),8)))),
        ((0,(((5,2),11),((8,(10,(7,(1,((6,((12,13),4)),3))))),9))), (0,((11,(((12,(4,13)),2),5)),((8,(10,(((6,3),1),7))),9))))]
def best():
    for T, S in BEST:
        n = len(leaves(T)); L = lam(T, [S])[0]; R = {n - 2, n - 1}; L0 = 3 * lam(drop(T, R), [drop(S, R)])[0]
        print(f'n={n}: Lambda={L}, 3*Lambda°={L0}, slack {float(1 - Fr(L0, L)):.5f}')

def together():
    T, S = (0,(2,(3,((8,1),(5,(6,(((10,9),7),4))))))), (0,(((2,(10,(9,(4,7)))),1),((3,(5,6)),8)))
    a = (0,(((2,((10,9),(4,7))),1),((3,(5,6)),8)))   # i next to j and j next to i coincide up to the place
    S9 = drop(S, {9}); S10 = drop(S, {10})
    A = next(q for q in places(S9[1], 9) if (is_cherry(q, 9, 10))); B = next(q for q in places(S10[1], 10) if is_cherry(q, 9, 10))
    print('n=11: Lambda(T,S), then with j moved to i, i moved to j:', lam(T, [S, (0, A), (0, B)]))
    T, S = (0,((7,(13,14)),((8,(12,(5,(1,(((2,4),3),((11,9),10)))))),6))), (0,((6,(8,(12,5))),((((((4,(9,(3,(1,10)))),11),2),14),13),7)))
    S0 = drop(S, {13, 14}); al = [(0, q) for q in places(S0[1], (13, 14))]
    v = lam(T, [S] + al)
    print(f'n=15: Lambda(T,S)={v[0]}, smallest value with the cherry at one of {len(al)} places: {min(v[1:])}')

def limit():
    """[z^k](1+2z)^a z^t / ([z^k](1+2z)^a) = 1 + w(t)/(2k) + O(1/k^2) on the edge n+2a=3k+3"""
    from math import comb
    n = 12
    for k in (101, 1001, 10001):
        a = (3 * k + 3 - n) // 2; assert n + 2 * a == 3 * k + 3
        r = [Fr(1)]
        for t in range(6): r.append(r[-1] * Fr(k - t, 2 * (a - k + t + 1)))
        print(k, [round(float((r[t] - 1) * 2 * k), 3) for t in range(1, 7)], 'limit', [-3 * t * t + (2 * n - 7) * t for t in range(1, 7)])

if __name__ == '__main__':
    what = sys.argv[1:] or ['limit', 'best', 'formula', 'together']
    for w in what:
        if w == 'formula':
            for n, c in ((7, 150), (8, 120), (9, 60)): formula(n, c, n)
        else: globals()[w]()
