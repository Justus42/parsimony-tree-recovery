# S-free LP for the cherry step J*. T on leaves 0..n-1 with cherry (n-2,n-1)
import sys, itertools, random, numpy as np, scipy.sparse as sp
from math import comb
from scipy.optimize import linprog


def tree_len(t, n):
    N = 1 << n
    idx = np.arange(N)

    def f(t):
        if isinstance(t, int):
            return np.where(idx >> t & 1, 2, 1), np.zeros(N, int)
        a, c = f(t[0])
        b, d = f(t[1])
        i = a & b
        return np.where(i > 0, i, a | b), c + d + (i == 0)

    return f(t)[1]


def ins(t, l):  # all trees by inserting leaf l on edges (rooted repr with root edge)
    yield (t, l)
    if not isinstance(t, int):
        for u in ins(t[0], l):
            yield (u, t[1])
        for u in ins(t[1], l):
            yield (t[0], u)


def rnd(leaves):
    t = (leaves[0], leaves[1])
    for l in leaves[2:]:
        # avoid the double count of the root edge: harmless
        t = random.choice(list(ins(t, l)))
    return t


def shapes(n):  # representative trees on n leaves having cherry (n-2,n-1), up to iso fixing the cherry
    def canon(t):
        if isinstance(t, int):
            return "c" if t == -1 else "x"
        a, b = sorted((canon(t[0]), canon(t[1])))
        return "(" + a + b + ")"

    seen = {}

    # rooted at the cherry's edge: T = (cherry | rooted tree on n-2 leaves)
    def rooted(m):
        if m == 1:
            return [0]
        o = {}
        for a in range(1, m // 2 + 1):
            for p in rooted(a):
                for q in rooted(m - a):
                    o[repr(tuple(sorted((p, q), key=repr)))] = tuple(sorted((p, q), key=repr))
        return [o[k] for k in sorted(o)]

    out = []
    for t in rooted(n - 2):
        c = itertools.count()

        def lab(t):
            return next(c) if isinstance(t, int) else tuple(lab(u) for u in t)

        out.append((repr(t).replace("0", "x").replace(", ", ""), (lab(t), (n - 2, n - 1))))
    return out


PAT = None


def patterns():
    P = set()
    random.seed(1)
    for _ in range(3000):
        m = random.randint(3, 6)
        s = rnd(random.sample(range(m + 2), m + 2))
        L = tree_len(s, m + 2)
        idx = np.arange(1 << m)
        a = np.stack([L[idx], L[idx | 3 << m], L[idx | 1 << m], L[idx | 2 << m]], 1)
        a = a - a.min(1, keepdims=True)
        P |= set(map(tuple, a.tolist()))
    return sorted(P)


class LP:
    def __init__(s, n, T, opts):
        s.n = n
        N = 1 << n
        m = n - 2
        M = 1 << m
        s.t = tree_len(T, n)
        s.tt = s.t.reshape(4, M).min(0)
        cs = lambda x: min(x, N - 1 - x)
        cv = lambda y: min(y, M - 1 - y)
        sid = {}
        vid = {}
        for x in range(N):
            sid.setdefault(cs(x), len(sid))
        s.S = np.array([sid[cs(x)] for x in range(N)])
        ns = len(sid)
        for y in range(M):
            vid.setdefault(cv(y), len(vid))
        s.V = ns + np.array([vid[cv(y)] for y in range(M)])
        nv = len(vid)
        P = PAT
        pid = ns + nv
        K = len(P)
        s.nvar = pid + M // 2 * K
        ub = []
        eq = []
        be = []
        bu = []

        def le(d, b):
            ub.append(d)
            bu.append(b)

        def subm(I, n):
            for i in range(n):
                for j in range(i + 1, n):
                    for x in range(1 << (n - 1)):
                        if x >> i & 1 or x >> j & 1:
                            continue
                        d = {}
                        for a, c in ((x, 1), (x | 1 << i | 1 << j, 1), (x | 1 << i, -1), (x | 1 << j, -1)):
                            d[I[a]] = d.get(I[a], 0) + c
                        le(d, 0)

        subm(s.S, n)
        subm(s.V, m)
        for y in range(M // 2):
            q = pid + y * K
            eq.append({q + p: 1 for p in range(K)})
            be.append(1)
            for c, x in enumerate((y, y | 3 << m, y | 1 << m, y | 2 << m)):
                d = {s.S[x]: 1, s.V[y]: -1}
                for p in range(K):
                    if P[p][c]:
                        d[q + p] = -P[p][c]
                eq.append(d)
                be.append(0)

        def summ(I, val):
            d = {}
            for a in I:
                d[a] = d.get(a, 0) + 1
            eq.append(d)
            be.append(val)

        summ(s.S, int(s.t.sum()))
        summ(s.V, int(s.tt.sum()))
        s.lo = np.zeros(s.nvar)
        s.hi = np.full(s.nvar, np.inf)
        for I, L in ((s.S, n), (s.V, m)):
            for x in range(1 << L):
                c = bin(x).count("1")
                h = min(c, L - c)
                s.lo[I[x]] = min(1, h)
                s.hi[I[x]] = h
        s.hi[pid:] = 1
        if opts.get("del"):
            # deletion of each leaf: sum of min over the two colours is fixed
            for I, L, T0 in ((s.S, n, s.t), (s.V, m, s.tt)):
                for l in range(L):
                    base = s.nvar
                    ids = {}
                    xs = [x for x in range(1 << L) if not x >> l & 1]
                    tot = {}
                    for x in xs:
                        y = x | 1 << l
                        key = min(tuple(sorted((I[x], I[y]))), tuple(sorted((I[x], I[y]))))
                        if key not in ids:
                            ids[key] = base + len(ids)
                        v = ids[key]
                        tot[v] = tot.get(v, 0) + 1
                    for (a, b), v in ids.items():
                        le({v: 1, a: -1}, 0)
                        le({v: 1, b: -1}, 0)
                        le({a: 1, v: -1}, 1)
                        le({b: 1, v: -1}, 1)
                        le({a: 1, b: 1, v: -2}, 1)
                    s.nvar += len(ids)
                    s.lo = np.append(s.lo, np.zeros(len(ids)))
                    s.hi = np.append(s.hi, np.full(len(ids), np.inf))
                    val = int(sum(min(T0[x], T0[x | 1 << l]) for x in xs))
                    eq.append(tot)
                    be.append(val)
        f = lambda R: sp.csr_matrix(
            (
                np.array([v for d in R for v in d.values()], float),
                (np.repeat(np.arange(len(R)), [len(d) for d in R]), [k for d in R for k in d]),
            ),
            shape=(len(R), s.nvar),
        )
        s.Au = f(ub)
        s.bu = np.array(bu, float)
        s.Ae = f(eq)
        s.be = np.array(be, float)

    def obj(s, k, a):
        n = s.n
        w = lambda e, A: comb(A, e) * 2**e if 0 <= e <= A else 0
        c = np.zeros(s.nvar)
        c0 = 0
        for x in range(1 << n):
            u = w(k - s.t[x], a)
            c[s.S[x]] += u
            c0 -= u * s.t[x]
        for y in range(1 << (n - 2)):
            u = w(k - s.tt[y], a + 1)
            c[s.V[y]] -= u
            c0 += u * s.tt[y]
        return c, c0

    def solve(s, k, a):
        c, c0 = s.obj(k, a)
        o = linprog(c, s.Au, s.bu, s.Ae, s.be, np.stack([s.lo, s.hi], 1), method="highs")
        return (o.fun + c0 if o.status == 0 else None), o


PAT = patterns()
if __name__ == "__main__":
    print("patterns", len(PAT), PAT)
    n = int(sys.argv[1])
    opts = {"del": 1} if "del" in sys.argv else {}
    for name, T in shapes(n):
        L = LP(n, T, opts)
        r = []
        for k in range(1, n + 3):
            a = max(0, -(-(3 * k + 3 - n) // 2))
            r.append((k, a, None if (q := L.solve(k, a)[0]) is None else round(float(q), 4)))
        print(n, name, r, flush=True)
