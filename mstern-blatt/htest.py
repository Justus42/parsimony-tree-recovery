"""Test H(i,x) for every cherry {i,x} of T (both orders):
   [z^k](1+2z)^a ( Delta(T,S) - Delta(T-i,S-i) - 2z Delta(T-ix,S-ix) ) >= 0   for k >= 1, n + 2a >= 3k + c.
Pairs: S from T by m random subtree moves (close pairs), or S random.
usage: python3 htest.py n pairs seed c [mmax]      (also prints the smallest H / A(T,S) found)"""
import sys, random
from math import comb
from lib import delta_poly, random_tree, remove, compact, relabel, splits, cherries, leaves

def A(G, k, a):
    return sum(comb(a, j) * 2 ** j * G[k - j] for j in range(k + 1) if 0 <= k - j < len(G))

def sub(T, S, X):
    a, mp = compact(remove(T, X)); b = relabel(remove(S, X), mp); return a, b

def dpoly(T, S, m, L):
    p = [0] * L
    if splits(T, m) == splits(S, m): return p
    d = delta_poly(T, S, m)
    for k in range(len(d)): p[k] = int(d[k])
    return p

def nodes(t, path=()):
    yield path, t
    if not isinstance(t, int):
        yield from nodes(t[0], path + (0,)); yield from nodes(t[1], path + (1,))

def cut(t, path):
    if len(path) == 1: return t[1 - path[0]]
    c = cut(t[path[0]], path[1:])
    return (c, t[1]) if path[0] == 0 else (t[0], c)

def ins(t, path, s):
    if not path: return (t, s)
    return (ins(t[0], path[1:], s), t[1]) if path[0] == 0 else (t[0], ins(t[1], path[1:], s))

def spr(t, rng):
    ps = [p for p, _ in nodes(t) if p]
    p = rng.choice(ps); s = dict(nodes(t))[p]
    r = cut(t, p)
    q = rng.choice([q for q, _ in nodes(r)])
    return ins(r, q, s)

def main():
    n, N, seed, c = map(int, sys.argv[1:5]); mmax = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    rng = random.Random(seed); L = n + 2
    bad, tested, worst = 0, 0, (9.0, None)
    for _ in range(N):
        T = random_tree(n, rng)
        if mmax == 0: S = random_tree(n, rng)
        else:
            S = T
            for _ in range(rng.randint(1, mmax)): S = spr(S, rng)
        if splits(T, n) == splits(S, n): continue
        D = dpoly(T, S, n, L)
        for (p, q) in cherries(T, n):
            D2 = dpoly(*sub(T, S, {p, q}), n - 2, L)
            for i, x in ((p, q), (q, p)):
                D1 = dpoly(*sub(T, S, {i}), n - 1, L)
                H = [D[k] - D1[k] - 2 * (D2[k - 1] if k else 0) for k in range(L)]
                if not any(H): continue
                tested += 1
                for k in range(1, n + 1):
                    amin = max(0, -(-(3 * k + c - n) // 2))
                    for a in range(amin, amin + 3):
                        h = A(H, k, a)
                        if h < 0:
                            bad += 1
                            if bad <= 3: print('  violation', T, S, (i, x), 'k', k, 'a', a, 'H', h)
                        f = A(D, k, a)
                        if a == amin and f > 0 and h / f < worst[0]: worst = (h / f, (T, S, i, x, k, a, h, f))
    print(f'n={n} c={c} mmax={mmax}: tested (pair, cherry, order) = {tested}, violations = {bad}, smallest H/A = {worst[0]:.4f}')
    print('   at', worst[1])
if __name__ == "__main__": main()
