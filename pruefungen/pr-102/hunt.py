"""Search for pairs with small excess e: exhaustive for one branching with short arms, hill climbing for long arms and for
many branchings, and the terms of BEWEIS.md, section 5. Floating point, a hint and not a proof."""
import random, sys, time
from functools import lru_cache
from itertools import product
from multiprocessing import Pool
import numpy as np
from own import *

KEYS = [(u, v) for u in range(3) for v in range(3)]
E = [(k, i, j) for k in KEYS for i in range(3) for j in range(2)]
POS = {e: a for a, e in enumerate(E)}


def basis(a):
    k, i, j = E[a]
    P = [[0, 0], [0, 0], [0, 0]]
    P[i][j] = 1
    return {k: P}


def dense(Z, n):
    v = np.zeros(54)
    for k, P in Z.items():
        for i in range(3):
            for j in range(2):
                v[POS[k, i, j]] = P[i][j] / 2.0**n
    return v


BL = {d: dense(block(d), d) for d in (1, 2, 3)}
BL.update({0: None})
LINK = []                                     # (matrix, leaves, rebuilt)
for d in (1, 2, 3):
    LINK.append((np.array([dense(piece((0, 1), (0, 1), [basis(a), block(d)]), d) for a in range(54)]).T, d, 0))
for a, b in ((0, 1), (0, 2), (2, 0), (2, 1)):   # T-tree 1 is T-tree 0 with the blocks renamed
    for s in product((1, 2, 3), repeat=2):
        LINK.append((np.array([dense(piece(SWAPS[a], SWAPS[b], [basis(q), block(s[0]), block(s[1])]), sum(s)) for q in range(54)]).T, sum(s), 1))


def junctions():
    out = [(np.array([[dense(piece((0, 1), (0, 1), [basis(a), basis(b)]), 0) for b in range(54)] for a in range(54)]), 0, 0)]
    # legs: 0, 1 arms, 2 block, root = third arm
    for d in (1, 2, 3):
        for a in range(3):
            for b in range(3):
                if a != b:
                    out.append((np.array([[dense(piece(SW3[a], SW3[b], [basis(p), basis(q), block(d)]), d) for q in range(54)] for p in range(54)]), d, 1))
    return out


SW3 = [((0, 1), 2), ((0, 2), 1), (0, (1, 2))]
JOIN = junctions()
LSPEC = [(0, 0, (d,)) for d in (1, 2, 3)] + [(a, b, z) for a, b in ((0, 1), (0, 2), (2, 0), (2, 1)) for z in product((1, 2, 3), repeat=2)]
JSPEC = [None] + [(a, b, d) for d in (1, 2, 3) for a in range(3) for b in range(3) if a != b]
C1, C2 = np.zeros((54, 54)), np.zeros((54, 54))
for a in range(54):
    for b in range(54):
        M = close(basis(a), basis(b))
        C1[a, b], C2[a, b] = M[1][1], M[2][1]


def e_of(x, y):
    """excess of the pair x - y"""
    w1, w2 = x @ C1 @ y, x @ C2 @ y
    h = -w1 / 3
    return (-(w2 / 18 + 7 / 18 * w1)) / h


@lru_cache(300000)
def ev(t):
    """state, leaves, branchings-with-arms information"""
    if t[0] == "b":
        return BL[t[1]], t[1]
    if t[0] == "l":
        z, n = ev(t[2])
        M, d, _ = LINK[t[1]]
        return M @ z, n + d
    (x, n), (y, m) = ev(t[2]), ev(t[3])
    J, d, _ = JOIN[t[1]]
    return np.einsum("abc,a,b->c", J, x, y, optimize=True), n + m + d


def written(t, nxt):
    """(T, S, next free leaf) as nested pairs of leaf numbers"""
    def cat(d):
        nonlocal nxt
        r = nxt
        nxt += 1
        for _ in range(d - 1):
            r, nxt = (r, nxt), nxt + 1
        return r

    def put(tree, legs):
        return legs[tree] if isinstance(tree, int) else (put(tree[0], legs), put(tree[1], legs))
    if t[0] == "b":
        r = cat(t[1])
        return r, r, nxt
    if t[0] == "l":
        x, y, nxt = written(t[2], nxt)
        a, b, z = LSPEC[t[1]]
        bl = [cat(d) for d in z]
        if len(bl) == 1:
            return (x, bl[0]), (y, bl[0]), nxt
        return put(SWAPS[a], [x] + bl), put(SWAPS[b], [y] + bl), nxt
    x, y, nxt = written(t[2], nxt)
    p, q, nxt = written(t[3], nxt)
    if t[1] == 0:
        return (x, p), (y, q), nxt
    a, b, d = JSPEC[t[1]]
    c = cat(d)
    return put(SW3[a], [x, p, c]), put(SW3[b], [y, q, c]), nxt


def counted(c):
    """excess over all 2^n characters (one leaf fixed), Fitch's rule on bit sets"""
    T1, S1, n = written(c[0], 0)
    T2, S2, n = written(c[1], n)
    X = 1 + ((np.arange(2**(n - 1), dtype=np.int64)[None] >> np.arange(n)[:, None]) & 1).astype(np.int8)

    def length(t):
        cost = np.zeros(X.shape[1], np.int64)

        def down(u):
            nonlocal cost
            if isinstance(u, int):
                return X[u]
            a, b = down(u[0]), down(u[1])
            k = a & b
            cost += k == 0
            return np.where(k == 0, a | b, k)
        down(t)
        return cost
    t, s = length((T1, T2)), length((S1, S2))
    return Fr(int((t * (t - 1) * (t - s)).sum()), 2 * int((t * (t - s)).sum())) - Fr(n - 5, 3), n


def groups(t):
    if t[0] == "b":
        return 0
    if t[0] == "l":
        return LINK[t[1]][2] + groups(t[2])
    return JOIN[t[1]][2] + groups(t[2]) + groups(t[3])


def rnd_arm(rng, k):
    t = ("l", rng.randrange(3, len(LINK)), ("b", rng.randint(1, 3)))
    for _ in range(rng.randint(0, k)):
        t = ("l", rng.randrange(len(LINK)), t)
    return t


def rnd_link_run(rng, t, lo, hi):
    for _ in range(rng.randint(lo, hi)):
        t = ("l", rng.randrange(len(LINK)), t)
    return t


def plan(rng, B, D, k):
    """rooted at the end of an arm: B branchings, consecutive ones separated by D to D + 2 links"""
    if B == 0:
        return rnd_arm(rng, k)
    left = rng.randint(0, B - 1)
    a, b = plan(rng, left, D, k), plan(rng, B - 1 - left, D, k)
    a, b = [rnd_link_run(rng, x, D, D + 2) if m else x for x, m in ((a, left), (b, B - 1 - left))]
    return ("j", rng.randrange(len(JOIN)), a, b)


def mutate(rng, t, D, free=True):
    """change one spot; runs between two branchings never get shorter than D"""
    if t[0] == "b":
        return ("b", rng.randint(1, 3))
    if t[0] == "l":
        q = rng.random()
        if q < 0.3:
            return ("l", rng.randrange(3 if t[2][0] == "b" else 0, len(LINK)), t[2])
        run, x = 1, t[2]
        while x[0] == "l":
            run, x = run + 1, x[2]
        if q < 0.36 and (x[0] == "b" and run > 1 and t[2][2][0] != "b" or x[0] == "j" and run > D):
            return t[2]
        if q < 0.42:
            return ("l", rng.randrange(len(LINK)), t)
        return ("l", t[1], mutate(rng, t[2], D))
    q = rng.random()
    if q < 0.25:
        return ("j", rng.randrange(len(JOIN)), t[2], t[3])
    if q < 0.3:
        return ("j", t[1], t[3], t[2])
    if q < 0.65:
        return ("j", t[1], mutate(rng, t[2], D), t[3])
    return ("j", t[1], t[2], mutate(rng, t[3], D))


def size(t):
    return ev(t)[1]


def climb(args):
    seed, B, D, k, steps = args
    rng = random.Random(seed)
    # whole pair = plan with B branchings, closed by an arm behind its root
    cur = (plan(rng, B, D, k), rnd_arm(rng, k))
    val = lambda c: e_of(ev(c[0])[0], ev(c[1])[0])
    v, best = val(cur), None
    for s in range(steps):
        T = 0.03 * (1 - s / steps) ** 2
        new = (mutate(rng, cur[0], D), cur[1]) if rng.random() < 0.75 else (cur[0], mutate(rng, cur[1], D))
        if not valid(new[1]) or not valid(new[0]):
            continue
        w = val(new)
        if w < v or rng.random() < np.exp((v - w) / max(T, 1e-9)):
            cur, v = new, w
            if best is None or v < best[0]:
                best = (v, cur)
    return best[0], size(best[1][0]) + size(best[1][1]), groups(best[1][0]) + groups(best[1][1]), best[1]


def valid(t):
    """every arm starts with a rebuilt link, plans stay below 400 leaves"""
    if t[0] == "b":
        return True
    if t[0] == "l":
        return (t[2][0] != "b" or t[1] >= 3) and valid(t[2])
    return t[2][0] != "b" and t[3][0] != "b" and valid(t[2]) and valid(t[3])


def arms_upto(n):
    """all rebuilt path arms with at most n leaves, as distinct 54-vectors"""
    S = {}
    for m in range(1, n + 1):
        rows = []
        for i, (M, d, r) in enumerate(LINK):
            if r and 1 <= m - d <= 3:
                rows.append((M @ BL[m - d])[None])
            if m - d in S:
                rows.append(S[m - d] @ M.T)
        if rows:
            S[m] = np.unique(np.round(np.vstack(rows), 13), axis=0)
    return S


def exhaustive(n):
    S = arms_upto(n)
    A = np.vstack(list(S.values()))
    sz = np.concatenate([[m] * len(v) for m, v in S.items()])
    best = (9, None)
    for J, d, r in JOIN[:1] + JOIN[1:]:
        for i in range(len(A)):
            z = A @ np.tensordot(A[i], J, (0, 0))              # arm i with every j, root open
            w1, w2 = z @ C1 @ A.T, z @ C2 @ A.T
            e = (w2 / 18 + 7 / 18 * w1) / (w1 / 3)
            j = np.unravel_index(e.argmin(), e.shape)
            if e[j] < best[0]:
                best = (float(e[j]), int(sz[i] + sz[j[0]] + sz[j[1]] + d), "swap" if r else "free vertex")
    return len(A), best


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(3)
    done = 0
    while done < 60:                         # the tables against direct counting
        c = (plan(rng, rng.randint(1, 2), 0, 0), rnd_arm(rng, 0))
        if size(c[0]) + size(c[1]) <= 17:
            e, n = counted(c)
            assert abs(float(e) - e_of(ev(c[0])[0], ev(c[1])[0])) < 1e-9
            done += 1
    print("60 random pairs with one or two branchings, up to 17 leaves: tables agree with direct counting, %d s" % (time.time() - t0), flush=True)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    for n in (6, N):
        c, b = exhaustive(n)
        print("one branching, all triples of the %d arms with at most %d leaves: smallest e = %.4f at n = %d (%s), %d s" % (c, n, *b, time.time() - t0), flush=True)
    jobs = [(1000 * B + 10 * D + s, B, D, k, steps) for B, D, k in
            ((1, 0, 3), (1, 0, 8), (2, 0, 3), (2, 4, 3), (2, 12, 3), (3, 0, 3), (3, 6, 3), (5, 0, 2), (5, 6, 2), (10, 0, 1), (10, 4, 1)) for s in range(4)]
    with Pool(4) as p:
        res = p.map(climb, jobs, chunksize=1)
    for q in range(0, len(jobs), 4):
        b = min(res[q:q + 4], key=lambda r: r[0])
        print("hill climbing, %2d branchings, at least %2d pieces between them: e = %.4f (n = %d, %d groups)" % (jobs[q][1], jobs[q][2], *b[:3]))
        if jobs[q][1:4] == (1, 0, 3):
            print("    ", b[3])
    print("%d s" % (time.time() - t0))
