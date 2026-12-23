"""Theorem 4 of gruppen/BEWEIS.md on explicit trees: every single step R(T,S_j) - R(T,S_(j-1)) = L_j(U_j), with L_j a
linear form in (x, y, q, a, b) whose five coefficients are computed separately and divided by 2z(1-z) one by one.
Trees are cluster systems seen from leaf 0; the edges at which we cut are a random subset of the common ones (so groups
may have common inner edges).  Lengths by Sankoff, messages of U_j from two lengths.  usage: theorem4.py pairs"""
import itertools, os, random, sys
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pr-088'))
from own import XY, Z, ONE, NIL, fmpz_poly

DD = fmpz_poly([0, 2]) * fmpz_poly([1, -1])


def rtree(items, rnd):
    """clusters (size >= 2) of a random rooted binary tree on `items` (frozensets)"""
    nodes, out = list(items), set()
    while len(nodes) > 1:
        a = nodes.pop(rnd.randrange(len(nodes))); b = nodes.pop(rnd.randrange(len(nodes)))
        nodes.append(a | b); out.add(a | b)
    return out


def nest(clusters, top, atoms):
    """nested tuples; atoms are the leaves (frozensets)"""
    if top in atoms:
        return top
    sub = [c for c in list(clusters) + list(atoms) if c < top]
    mx = [c for c in sub if not any(c < e for e in sub)]
    assert len(mx) == 2, (top, mx)
    return tuple(nest(clusters, c, atoms) for c in mx)


def sank(t, cost):
    """cost[leaf] = (c0, c1) arrays; returns the pair at the root of t"""
    if not isinstance(t, tuple):
        return cost[t]
    a, b = sank(t[0], cost), sank(t[1], cost)
    return tuple(np.minimum(a[i], a[1 - i] + 1) + np.minimum(b[i], b[1 - i] + 1) for i in (0, 1))


def total(t, cost, root):
    a, r = sank(t, cost), cost[root]
    e = [np.minimum(a[i], a[1 - i] + 1) + r[i] for i in (0, 1)]
    return np.minimum(e[0], e[1])


def states(k):
    c = np.indices((3,) * k).reshape(k, -1)                # 0, 1 fixed, 2 free
    return c, [(np.where(x == 1, 99, 0), np.where(x == 0, 99, 0)) for x in c]


def pair_R(t, s):
    D = np.bincount(t, weights=(s - t).astype(float), minlength=2)
    q, r = divmod(fmpz_poly([int(x) for x in D]), DD)
    assert not r
    return q


def job(seed):
    rnd = random.Random(seed); n = rnd.randint(6, 11)
    lv = [frozenset([i]) for i in range(1, n)]
    # T random; S from T by re-building random parts, so that many clusters stay common
    T = rtree(lv, rnd); S = set(T)
    for _ in range(rnd.randint(1, 3)):
        A = rnd.choice(sorted(S, key=sorted)); inner = [c for c in S if c < A]
        keep = [c for c in inner if rnd.random() < .5]
        atoms = [c for c in keep + [x for x in lv if x < A] if not any(c < e for e in keep)]
        S = {c for c in S if not c < A} | {c for c in S if any(c <= e for e in atoms)} | rtree(atoms, rnd)
    S = {c for c in S if len(c) > 1}
    top = frozenset(range(1, n)); assert len(S) == n - 2
    if S == T:
        return None
    cut = {c for c in T & S if c != top and rnd.random() < .8} | {top}
    ch = ((np.arange(2 ** n)[None, :] >> np.arange(n)[:, None]) & 1)
    lc = {frozenset([i]): (np.where(ch[i] == 1, 99, 0), np.where(ch[i] == 0, 99, 0)) for i in range(n)}
    root = frozenset([0]); length = lambda C: total(nest(C, top, lv), lc, root)
    tT = length(T)
    piece = {}
    for A in cut:
        below = [c for c in cut if c < A]; arms = [c for c in below + lv if c < A and not any(c < e for e in below)] if len(A) > 1 else []
        ins = lambda C: {c for c in C if c <= A and not any(c <= e for e in arms)}
        piece[A] = (arms, ins(T), ins(S))
    order = sorted([A for A in cut if piece[A][1] != piece[A][2]], key=lambda A: (-len(A), rnd.random()))
    cur, R, done = set(T), NIL, []
    for A in order:
        arms, a, b = piece[A]
        new = (cur - a) | b
        # state of U: everything outside A, A replaced by the marked leaf A
        out = [i for i in range(n) if i not in A]; m = len(arms) + 1
        if out == [0]:
            st = [ONE, NIL, NIL, NIL, NIL]; nu = 1
        else:
            nu = len(out); c2 = ((np.arange(2 ** nu)[None, :] >> np.arange(nu)[:, None]) & 1)
            cost = {frozenset([i]): (np.where(x == 1, 99, 0), np.where(x == 0, 99, 0)) for i, x in zip(out, c2)}
            at = [x for x in lv if not x <= A] + [A]
            def msg(C):
                t = nest({c for c in C if not c <= A}, top, at); z = np.zeros(2 ** nu, int)
                l0 = total(t, {**cost, A: (z, z + 99)}, root); l1 = total(t, {**cost, A: (z + 99, z)}, root)
                return np.where(l0 < l1, 0, np.where(l1 < l0, 1, 2)), np.minimum(l0, l1)
            (g, c), (h, _) = msg(T), msg(cur)
            cnt = lambda s: fmpz_poly([int(x) for x in np.bincount(c[s], minlength=1)])
            st = [cnt(g == 0), cnt(g == 2), cnt((g == 0) & (h == 1)), cnt((g == 0) & (h == 2)), cnt((g == 2) & (h == 0))]
            assert (st[0], st[1]) == XY(nu)
        # five coefficients of the linear form
        f, cs = states(m); ids = arms + [root]; cd = dict(zip(ids, cs))
        lT, lS = total(nest(a, A, arms), cd, root), total(nest(b, A, arms), cd, root)
        k = 3 ** (m - 1); lT, lS = lT.reshape(k, 3), lS.reshape(k, 3); f = f[:-1, ::3]
        sizes = [len(x) for x in arms]; w = {}
        L = [NIL] * 5
        for r in range(k):
            for h in range(3):
                d = int(lS[r, h] - lT[r, h])
                if d:
                    s = tuple(f[:, r] == 2)
                    if s not in w:
                        p = ONE
                        for star, z in zip(s, sizes): p = p * XY(z)[1 if star else 0]
                        w[s] = p
                    for g in range(3):
                        x = w[s] * Z ** int(lT[r, g]) * d
                        if g < 2 and g == h: L[0] += x; L[2] -= x; L[3] -= x
                        elif g < 2 and h < 2: L[2] += x
                        elif g < 2: L[3] += x
                        elif h < 2: L[4] += x
                        else: L[1] += x; L[4] -= x * 2
        F = NIL
        for l, s in zip(L, st):
            q, rem = divmod(l, DD); assert not rem, 'divisibility'
            F += q * s
        R2 = pair_R(tT, length(new)); assert R2 - R == F, (seed, 'theorem 4')
        R, cur = R2, new; done.append(m)
    assert cur == S
    return tuple(sorted(done))


if __name__ == '__main__':
    with Pool(4) as p:
        r = [x for x in p.imap_unordered(job, range(int(sys.argv[1])), chunksize=16) if x]
    print('pairs', len(r), 'by number of groups', {k: sum(len(x) == k for x in r) for k in range(1, 6)}, 'by arms', {m: sum(x.count(m) for x in r) for m in range(4, 12)}, 'theorem 4 and divisibility: all ok')
