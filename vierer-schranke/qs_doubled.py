import sys, random, math, numpy as np
from blocks import *
from functools import lru_cache


@lru_cache(None)
def Pp(m):
    return ONE if m <= 2 else Pp(m - 1) + 2 * z * Pp(m - 2)


def relabel(sh, subs):
    return subs[sh] if isinstance(sh, int) else (relabel(sh[0], subs), relabel(sh[1], subs))


class B:  # block with state and both trees
    ctr = 0

    def __init__(s, n, st, t, u):
        s.n = n
        s.st = st
        s.t = t
        s.u = u


def lf():
    B.ctr += 1
    return B(1, leaf()[1], B.ctr - 1, B.ctr - 1)


def comb(ch, a, b):
    n, st = combine([(c.n, c.st) for c in ch], a, b)
    return B(n, st, relabel(a, [c.t for c in ch]), relabel(b, [c.u for c in ch]))


def jn(a, b):
    return comb([a, b], (0, 1), (0, 1))


def edges(t):  # internal edges with 4 subtrees harmonic measures; tree given as pair joined at an edge
    n = B.ctr
    out = []

    def down(t):
        v = np.zeros(n)
        if isinstance(t, int):
            v[t] = 1
            return v, 1, []
        a = down(t[0])
        b = down(t[1])
        return (a[0] + b[0]) / 2, a[1] + b[1], [a, b]

    L = down(t[0])
    R = down(t[1])

    def go(x, up, nup):
        if not x[2]:
            return
        for k in (0, 1):
            c = x[2][k]
            s = x[2][1 - k]
            u2 = ((up + s[0]) / 2, nup + s[1])
            if c[2]:
                out.append(((c[2][0][0], c[2][1][0], s[0], up), (c[2][0][1], c[2][1][1], s[1], nup)))
            go(c, *u2)

    if L[2] and R[2]:
        out.append(((L[2][0][0], L[2][1][0], R[2][0][0], R[2][1][0]), (L[2][0][1], L[2][1][1], R[2][0][1], R[2][1][1])))
    go(L, R[0], R[1])
    go(R, L[0], L[1])
    return out


def Srows(t):  # matrix edges x leaves clade indicator, vertex triples
    n = B.ctr
    E = []
    V = []

    def go(t):
        if isinstance(t, int):
            v = np.zeros(n)
            v[t] = 1
            E.append(v)
        else:
            i = go(t[0])
            j = go(t[1])
            E.append(E[i] + E[j])
            V.append((i, j, len(E) - 1))
        return len(E) - 1

    a = go(t[0])
    go(t[1])
    E.pop()  # same edge
    V2 = [tuple(min(x, len(E)) for x in v) for v in V]
    return np.array(E), V, a


def P_right(E, V, top, meas):
    M = E @ np.stack(meas, 1)  # edges x 4 mass on the clade side
    M = np.vstack([M, 1 - M[top]])  # the popped edge = complement of top
    m = M[:-1]
    c = 1 - m
    p = (m[:, 0] * m[:, 1] * c[:, 2] * c[:, 3] + c[:, 0] * c[:, 1] * m[:, 2] * m[:, 3]).sum()
    W = np.array(V)
    X = M[W[:, 0]]
    Y = M[W[:, 1]]
    Z = 1 - M[W[:, 2]]
    for I, J in ((X, Y), (X, Z), (Y, Z)):
        p -= (I[:, 0] * I[:, 1] * J[:, 2] * J[:, 3] + J[:, 0] * J[:, 1] * I[:, 2] * I[:, 3]).sum()
    return p


def Aco(p, k, a):
    q = p * fmpz_poly([1, 2]) ** a
    c = q.coeffs()
    return int(c[k]) if k < len(c) else 0


def beta(b, ks):  # b block joined at top edge (final join)
    n = b.n
    D = Z0
    for p, q in b.st.values():
        D += q
    ed = edges(b.t)
    E, V, top = Srows(b.u)
    res = []
    w = [(1 - P_right(E, V, top, m), szs) for m, szs in ed]
    cache = {}
    for k in ks:
        a = max(0, -(-(3 * k + 3 - n) // 2))
        num = Aco(D, k, a)
        den = 0.0
        cache = {}
        for pw, s in w:
            if pw < 1e-12:
                continue
            key = tuple(sorted(s))
            if key not in cache:
                g = 2 * z * (1 - z)
                for x in key:
                    g = g * Pp(x)
                cache[key] = Aco(g, k, a)
            den += float(fmpq(cache[key], max(num, 1))) * pw
        res.append((k, a, round(1 / den, 4) if den > 0 else None))
    return res, sum(x for x, _ in w)


if __name__ == "__main__":
    # check against qb: caterpillar etc.
    B.ctr = 0
    c = lambda: jn(lf(), lf())
    for nm, f in {
        "ends3": lambda: comb([c(), c(), c()], ((0, 1), 2), ((0, 2), 1)),
        "ends4": lambda: comb([c(), c(), c(), c()], (0, (1, (2, 3))), (0, ((1, 2), 3))),
        "leaf3": lambda: comb([lf(), lf(), lf()], ((0, 1), 2), ((0, 2), 1)),
        "cyc": lambda: comb([lf() for _ in range(5)], (((0, 1), 2), (3, 4)), (((0, 3), 1), (2, 4))),
    }.items():
        for d in range(1, 7):
            B.ctr = 0

            def bal(d):
                return f() if d == 0 else jn(bal(d - 1), bal(d - 1))

            b = bal(d)
            if b.n > 200:
                break
            n = b.n
            K = (n - 3) // 3
            print(nm, n, beta(b, sorted({1, 2, K // 2, K - 1, K, K + 2, 2 * K} - {0})), flush=True)
