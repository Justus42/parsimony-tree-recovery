"""Literal check on real trees (adjacency lists), all 2^n characters: theorem 3, formula (1), theorem A with its
hypotheses read word for word (path W, kinds i-iii, free vertices)."""
import random, sys, time
import numpy as np
from multiprocessing import Pool
from own import *


def rtree(n, rnd, cat):
    adj = {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}
    for l in range(3, n):
        E = [(u, v) for u in adj for v in adj[u] if u < v]
        if rnd.random() < cat:                       # caterpillar-like growth gives long paths
            E = [e for e in E if l - 1 in e] or E
        u, v = rnd.choice(E); x = n + l - 2
        adj[u][adj[u].index(v)] = x; adj[v][adj[v].index(u)] = x
        adj[x] = [u, v, l]; adj[l] = [x]
    return adj


def swap(adj, p, q, c, a):
    adj[p][adj[p].index(c)] = a; adj[q][adj[q].index(a)] = c
    adj[c][adj[c].index(p)] = q; adj[a][adj[a].index(q)] = p


def msgs(adj, v, par, n, ch):
    """message bits and number of changes of the subtree at v seen from par, for all characters at once"""
    if v < n:
        return ch[v], np.zeros(ch.shape[1], np.int16)
    (a, c), (b, d) = [msgs(adj, x, v, n, ch) for x in adj[v] if x != par]
    i = a & b
    return np.where(i > 0, i, a | b), c + d + (i == 0)


def size(adj, v, par, n):
    return 1 if v < n else sum(size(adj, x, v, n) for x in adj[v] if x != par)


def length(adj, n, ch):
    m, c = msgs(adj, adj[0][0], 0, n, ch)
    return c + ((m & ch[0]) == 0)


def path(adj, s, t, par=None):
    if s == t: return [s]
    for x in adj[s]:
        if x != par:
            r = path(adj, x, t, s)
            if r: return [s] + r


def pickA(adj, n, rnd):
    W = path(adj, *rnd.sample(range(n), 2)); on = set(W); pos = {v: i for i, v in enumerate(W)}
    cand = []
    for u in adj:
        for v in adj[u]:
            if u < v and u >= n and v >= n:
                k = (u in on) + (v in on)
                if k == 2: cand.append(((u, v), sorted((pos[u], pos[v]))))
                elif k == 1: cand.append(((u, v), [pos[u if u in on else v]]))
                else:
                    nb = [x for y in (u, v) for x in adj[y] if x in on]
                    if nb: cand.append(((u, v), [pos[nb[0]]]))
    rnd.shuffle(cand); K = []; occ = []
    for e, o in cand:
        if all(o[0] - p[-1] > 2 or p[0] - o[-1] > 2 for p in occ):
            K.append(e); occ.append(o)
    return K


def job(a):
    seed, mode = a
    rnd = random.Random(seed); n = rnd.randint(8, 13)
    T = rtree(n, rnd, .85 if mode == 'A' else rnd.random())
    if mode == 'A': K = pickA(T, n, rnd)
    else:
        E = [(u, v) for u in T for v in T[u] if n <= u < v]; rnd.shuffle(E); K = []
        for e in E:
            if all(not set(e) & set(f) for f in K): K.append(e)
    if rnd.random() < .3: K = K[:rnd.randint(1, len(K))] if K else K
    if not K: return None
    ch = (((np.arange(2 ** n)[None, :] >> np.arange(n)[:, None]) & 1) + 1).astype(np.uint8)
    t = length(T, n, ch)
    # order: distance from leaf 0
    def depth(e): return min(len(path(T, 0, x)) for x in e)
    K.sort(key=depth)
    S = T; F = NIL; hat = True
    for (u, v) in K:
        p, q = (u, v) if len(path(T, 0, u)) < len(path(T, 0, v)) else (v, u)
        up = path(T, p, 0)[1]; upS = path(S, p, 0)[1]
        c = [x for x in T[p] if x not in (q, up)][0]; aa, b = [x for x in T[q] if x != p]
        assert sorted(x for x in S[p] if x not in (q, upS)) == [c] and sorted(x for x in S[q] if x != p) == sorted((aa, b))
        (g, ct), (h, _) = msgs(T, up, p, n, ch), msgs(S, upS, p, n, ch)
        nu = size(T, up, p, n); assert nu == size(S, upS, p, n)
        sel = (g == 1) & (h == 1)
        sub = 2 ** (n - nu)                 # each colouring of U counted once per colouring of the rest
        cnt = np.bincount(ct[sel], minlength=1) // sub
        P = fmpz_poly([int(x) for x in cnt]); hat &= nn(lau(P, 2 - nu))
        s = 1
        for x, y in ((c, p), (aa, q), (b, q)): s = s * XY(size(T, x, y, n))[0]
        F += s * P
        S = {k: list(w) for k, w in S.items()}
        swap(S, p, q, c, rnd.choice((aa, b)))
    s = length(S, n, ch)
    D = fmpz_poly([int(x) for x in np.bincount(t, weights=(s - t).astype(float), minlength=2)])
    assert D == F * fmpz_poly([0, 2]) * fmpz_poly([1, -1]), 'theorem 3'
    fine = all(int(D[k]) > 0 for k in range(1, (n - 3) // 3 + 1))
    pp = nonneg(lau(F, 8 - n), True)[0]
    # formula (1)
    for k in range(1, 7):
        G = lau(F, 5 - 3 * k); x = sum(fmpq(int(G[0].numer()[i]), int(G[0].denom())) * coef(i + G[1], k - 1) for i in range(G[0].degree() + 1)) / math.factorial(k - 1) * 2
        assert x == int(D[k]), 'formula 1'
    return mode, len(K), fine, pp, hat, n


if __name__ == '__main__':
    N = int(sys.argv[1])
    with Pool(4) as p: r = [x for x in p.imap_unordered(job, [(i, m) for i in range(N) for m in 'AX'], chunksize=8) if x]
    for m, nm in (('A', 'hypotheses of theorem A'), ('X', 'any vertex-disjoint edges')):
        q = [x for x in r if x[0] == m]
        print(nm, 'pairs', len(q), 'by number of exchanges', {k: sum(x[1] == k for x in q) for k in range(1, 6)}, '| conjecture violated', sum(not x[2] for x in q),
              '| P+ fails', sum(x[3] is not True for x in q), '| some P^(U_j) negative', sum(not x[4] for x in q))
