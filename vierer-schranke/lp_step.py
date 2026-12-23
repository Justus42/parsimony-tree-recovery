# symmetric restriction lift. J* step LP with orbits under Aut(T, cherry)
import sys, time, itertools, numpy as np, scipy.sparse as sp
from math import comb
from scipy.optimize import linprog
from lp_base import tree_len, shapes, patterns

PAT = patterns()
NP = len(PAT)
pc = lambda x: bin(x).count("1")


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def shp(t):
    return "x" if isinstance(t, int) else "(" + "".join(sorted((shp(t[0]), shp(t[1])))) + ")"


def flat(t):  # leaves in canonical order
    if isinstance(t, int):
        return [t]
    a, b = t
    if shp(a) > shp(b):
        a, b = b, a
    return flat(a) + flat(b)


def gens(T):  # T=(rest,cherry): automorphisms fixing the cherry as a set
    out = []

    def rec(t):
        if isinstance(t, int):
            return
        if shp(t[0]) == shp(t[1]):
            a, b = flat(t[0]), flat(t[1])
            out.append(dict(list(zip(a, b)) + list(zip(b, a))))
        rec(t[0])
        rec(t[1])

    rec(T[0])
    rec(T[1])
    return out


class Sym:
    def __init__(L, n, T, filt, facefilt=None):
        full = (1 << n) - 1
        t = tree_len(T, n)
        L.n = n
        L.T = T
        G = []
        for g in gens(T):
            G.append([g.get(i, i) for i in range(n)])
        ap = lambda g, m: sum(1 << g[i] for i in range(n) if m >> i & 1)
        Ks = [K for K in range(1 << n) if pc(K) >= 4 and filt(K)]
        Kset = set(Ks)
        par = {}

        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]
                a = par[a]
            return a

        def subs(K):
            y = K
            while True:
                yield y
                if y == 0:
                    return
                y = (y - 1) & K

        for K in Ks:
            for y in subs(K):
                if y <= K ^ y:
                    par[(K, y)] = (K, y)
        gm = [[ap(g, m) for m in range(1 << n)] for g in G]
        for K, y in list(par):
            for g in gm:
                K2, y2 = g[K], g[y]
                assert K2 in Kset, "filter not invariant"
                b = find((K2, min(y2, K2 ^ y2)))
                a = find((K, y))
                if a != b:
                    par[max(a, b)] = min(a, b)
        L.id = {}
        L.names = []
        cl = {}
        for q in par:
            r = find(q)
            if r not in L.id:
                L.id[r] = len(L.id)
                L.names.append(r)
            cl[q] = L.id[r]
        L.cl = cl
        g = lambda K, y: cl[(K, min(y, K ^ y))]
        L.g = g
        nv = len(L.id)
        TR = {}
        idx = np.arange(1 << n)
        for K in Ks:
            U = t.copy()
            for i in range(n):
                if not K >> i & 1:
                    U = np.minimum(U[idx & ~(1 << i)], U[idx | 1 << i])
            TR[K] = U
        L.TR = TR
        lo = np.zeros(nv)
        hi = np.zeros(nv)
        for (K, y), v in L.id.items():
            h = min(pc(y), pc(K) - pc(y))
            lo[v] = min(1, h)
            hi[v] = h
        eq = []
        be = []
        L.en = []
        seen = set()
        for K in Ks:
            d = {}
            val = 0
            for y in subs(K):
                v = g(K, y)
                d[v] = d.get(v, 0) + 1
                val += int(TR[K][y])
            key = tuple(sorted(d.items()))
            if key in seen:
                continue
            seen.add(key)
            eq.append(d)
            be.append(val)
            L.en.append(("sum", K))
        ncol = nv
        seen = set()
        L.faces = []
        for K in Ks:
            if pc(K) < 6:
                continue
            lv = [i for i in range(n) if K >> i & 1]
            for i, j in itertools.combinations(lv, 2):
                bi, bj = 1 << i, 1 << j
                R = K & ~bi & ~bj
                if R not in Kset or K & ~bi not in Kset or K & ~bj not in Kset:
                    continue
                if facefilt and not facefilt(K, i, j):
                    continue
                for y in subs(R):
                    if y > R ^ y:
                        continue
                    v = g(R, y)
                    xs = (g(K, y), g(K, y | bi | bj), g(K, y | bi), g(K, y | bj))
                    ex = (g(R | bj, y), g(R | bj, y | bj), g(R | bi, y), g(R | bi, y | bi))
                    key = (v, xs, ex)
                    k2 = (v, (xs[0], xs[1], xs[3], xs[2]), ex[2:] + ex[:2])
                    k3 = (v, (xs[1], xs[0], xs[3], xs[2]), (ex[1], ex[0], ex[3], ex[2]))
                    k4 = (v, (xs[1], xs[0], xs[2], xs[3]), (ex[3], ex[2], ex[1], ex[0]))
                    if key in seen or k2 in seen or k3 in seen or k4 in seen:
                        continue
                    seen.add(key)
                    q = ncol
                    ncol += NP
                    L.faces.append((K, i, j, y, q))
                    eq.append({q + p: 1 for p in range(NP)})
                    be.append(1)
                    L.en.append(("hull", K, i, j, y))
                    for c, x in enumerate(xs):
                        d = {x: 1}
                        d[v] = d.get(v, 0) - 1
                        for p in range(NP):
                            if PAT[p][c]:
                                d[q + p] = -PAT[p][c]
                        eq.append(d)
                        be.append(0)
                        L.en.append(("pat", K, i, j, y, c))
                    for x, (c1, c2) in zip(ex, ((0, 2), (1, 3), (0, 3), (1, 2))):
                        d = {x: 1}
                        d[v] = d.get(v, 0) - 1
                        for p in range(NP):
                            w = min(PAT[p][c1], PAT[p][c2])
                            if w:
                                d[q + p] = -w
                        eq.append(d)
                        be.append(0)
                        L.en.append(("min", K, i, j, y, c1))
        L.nv = nv
        L.nvar = ncol
        L.bounds = np.stack([np.append(lo, np.zeros(ncol - nv)), np.append(hi, np.ones(ncol - nv))], 1)
        L.Ae = sp.csr_matrix(
            (
                np.array([v for d in eq for v in d.values()], float),
                (np.repeat(np.arange(len(eq)), [len(d) for d in eq]), [k for d in eq for k in d]),
            ),
            shape=(len(eq), ncol),
        )
        L.be = np.array(be, float)

    def val(L, K, k, a):
        c = np.zeros(L.nvar)
        c0 = 0
        y = K
        t = L.TR[K]
        while True:
            e = k - t[y]
            if 0 <= e <= a:
                u = comb(a, e) * 2**e
                c[L.g(K, y)] += u
                c0 -= u * t[y]
            if y == 0:
                break
            y = (y - 1) & K
        return c, c0

    def solve(L, k, a=None, method="highs-ipm", step=True):
        n = L.n
        full = (1 << n) - 1
        if a is None:
            a = max(0, -(-(3 * k + 3 - n) // 2))
        c, c0 = L.val(full, k, a)
        if step:
            c2, d2 = L.val(full & ~(3 << (n - 2)), k, a + 1)
            c = c - c2
            c0 -= d2
        s = abs(c).max()
        o = linprog(c / s, A_eq=L.Ae, b_eq=L.be, bounds=L.bounds, method=method)
        L.o = o
        return (
            float(o.fun * s + c0) / float(sum(comb(a, k - x) * 2 ** (k - x) for x in L.TR[full] if 0 <= k - x <= a))
            if o.status == 0
            else ("status", o.status)
        )


def fam(n, nm):
    full = (1 << n) - 1
    C = 3 << (n - 2)
    return {
        "C0": lambda K: pc(full & ~K & ~C) == 0,
        "r2": lambda K: pc(full & ~K) <= 2,
        "r3": lambda K: pc(full & ~K) <= 3,
        "C1": lambda K: pc(full & ~K & ~C) <= 1,
        "C2": lambda K: pc(full & ~K & ~C) <= 2,
        "C3": lambda K: pc(full & ~K & ~C) <= 3,
    }[nm]


if __name__ == "__main__":
    n = int(sys.argv[1])
    j = int(sys.argv[2])
    ks = eval(sys.argv[3])
    name, T = shapes(n)[j]
    for nm in sys.argv[4:]:
        t0 = time.time()
        L = Sym(n, T, fam(n, nm))
        t1 = time.time()
        print(
            n,
            name,
            nm,
            "orbits",
            L.nv,
            "vars",
            L.nvar,
            [(k, round(L.solve(k), 6)) for k in ks],
            "%.0f+%.0fs" % (t1 - t0, time.time() - t1),
            flush=True,
        )
