"""JQ in the case S° = T° (T and S differ only in where the two leaves i, j of the cherry sit).

There Delta(T°,S°) = 0 and P_Q(T°,S°) = 0, so JQ_gamma says  F - gamma*Q ⪰ 0  (all coefficients of the w-series).
j-stern-gleich/BERICHT.md (PR 167, claimed, computer-assisted) shows  F ⪰ 1/4 * u^(6-N) * Lb  with
    Lb = X_A X_B X_C + D_A X_B X_C + X_A D_B X_C + X_A X_B D_C      (A, B, C = sizes of the three arms, D = [arm empty]).
Hence JQ_gamma for S° = T° follows from   (1/(4 gamma)) * Lb * u^(6-N)  -  P_Q * u^(6-N)  ⪰ 0.
This script measures, for all trees R with N leaves (one per shape) and all places p, q1, q2,
  c* = sup over w-coefficients m <= M of [w^m] P_Q u^(6-N) / [w^m] Lb u^(6-N)   (needs c* <= 1 for gamma = 1/4),
and the best gamma directly:  min_m [w^m] F / [w^m] Q.
Exact rationals.  Arms as in j-stern-gleich/check_arms.py (own code, same definition).
usage: python3 sgleich.py Nmax [M]"""
import sys, itertools
from fractions import Fraction
from math import factorial
import verify as V


def ucoef(r, m):
    if m == 0:
        return Fraction(1)
    p = Fraction(r, factorial(m))
    for i in range(1, m):
        p *= 3 * m + r - 2 * i
    return p


def wser(P, e, M):
    """polynomial P(z) times u^e as w-series up to w^M"""
    out = [Fraction(0)] * (M + 1)
    for j, c in enumerate(P):
        if c == 0:
            continue
        for m in range(j, M + 1):
            out[m] += c * ucoef(3 * j + e, m - j)
    return out


X = [[0], [1], [1]]
for d in range(3, 60):
    a, b = X[-1], [0] + [2 * x for x in X[-2]]
    X.append([(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(max(len(a), len(b)))])


def pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def padd(a, b):
    return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(max(len(a), len(b)))]


def Xs(A):
    return X[A] if A > 0 else [0]


def lb(A, B, C):
    D = lambda s: [1] if s == 0 else [0]
    r = pm(pm(Xs(A), Xs(B)), Xs(C))
    r = padd(r, pm(pm(D(A), Xs(B)), Xs(C)))
    r = padd(r, pm(pm(Xs(A), D(B)), Xs(C)))
    r = padd(r, pm(pm(Xs(A), Xs(B)), D(C)))
    return r


def all_trees(N):
    """one labelled tree per unrooted shape, as adjacency dicts (leaves 0..N-1, internal 100..)"""
    seen, out = set(), []

    def key(t):
        def f(v, p):
            ch = sorted(f(w, v) for w in t[v] if w != p)
            return '(' + ''.join(ch) + ')' if ch else 'x'
        return min(f(v, None) for v in t if v >= 100)

    def rec(t, l, nxt):
        if l == N:
            k = key(t)
            if k not in seen:
                seen.add(k)
                out.append({v: list(w) for v, w in t.items()})
            return
        for u in list(t):
            for v in list(t[u]):
                if u < v:
                    s = {a: list(b) for a, b in t.items()}
                    s[u] = [nxt if x == v else x for x in s[u]]
                    s[v] = [nxt if x == u else x for x in s[v]]
                    s[nxt] = [u, v, l]
                    s[l] = [nxt]
                    rec(s, l + 1, nxt + 1)

    t = {0: [100], 1: [100], 2: [100], 100: [0, 1, 2]}
    rec(t, 3, 101)
    return out


def insert(t, e, leaf, name):
    u, v = e
    t[u] = [name if x == v else x for x in t[u]]
    t[v] = [name if x == u else x for x in t[v]]
    t[name] = [u, v, leaf]
    t[leaf] = [name]


def arms(R, places):
    t = {v: list(a) for v, a in R.items()}
    seg = {}
    for i, (u, v) in enumerate(places):
        key = frozenset((u, v))
        a, b = seg.get(key, (u, v))
        m = ('m', i)
        t[a] = [m if x == b else x for x in t[a]]
        t[b] = [m if x == a else x for x in t[b]]
        t[m] = [a, b]
        seg[key] = (m, b)

    def path(a, b):
        st = [[a]]
        while st:
            P = st.pop()
            if P[-1] == b:
                return P
            st += [P + [y] for y in t[P[-1]] if y not in P]

    def size(v, p):
        return 1 if len(t[v]) == 1 and not isinstance(v, tuple) else sum(size(w, v) for w in t[v] if w != p)

    P01, P02, P12 = path(('m', 0), ('m', 1)), path(('m', 0), ('m', 2)), path(('m', 1), ('m', 2))
    c = next(v for v in P01 if v in P02 and v in P12)
    out = []
    for i in range(3):
        Q = path(('m', i), c)
        tot = 0
        for r, v in enumerate(Q[:-1]):
            for w in t[v]:
                if w not in (Q[r + 1], Q[r - 1] if r else None):
                    tot += size(w, v)
        out.append(tot)
    return out


def main():
    Nmax = int(sys.argv[1])
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    for N in range(2, Nmax + 1):
        if N == 2:
            Rs = [{0: [1], 1: [0]}]
        else:
            Rs = all_trees(N)
        n = N + 2
        worst_c, worst_g, cnt, ex_c, ex_g = Fraction(0), Fraction(10 ** 9), 0, None, None
        for R in Rs:
            E = sorted({tuple(sorted((u, v))) for u in R for v in R[u]})
            for p in E:
                for q1 in E:
                    for q2 in E:
                        if q1 == q2 == p:
                            continue
                        # cherry {i,j} at p
                        T = {v: list(w) for v, w in R.items()}
                        u, v = p
                        T[u] = [900 if x == v else x for x in T[u]]
                        T[v] = [900 if x == u else x for x in T[v]]
                        T[900] = [u, v, 901]
                        T[901] = [900, N, N + 1]
                        T[N] = [901]
                        T[N + 1] = [901]
                        S = {v: list(w) for v, w in R.items()}
                        insert(S, q1, N, 902)
                        e2 = q2 if q2 != q1 else (902, q1[1])
                        insert(S, e2, N + 1, 903)
                        A, B, C = arms(R, [p, q1, q2])
                        if sorted([A, B, C]) == [0, 0, N]:
                            continue  # S = T up to the cherry being kept
                        leaves = set(range(N + 2))
                        pq = V.PQ(T, S, leaves)
                        while pq and pq[-1] == 0:
                            pq.pop()
                        if not pq:
                            continue
                        cnt += 1
                        L = lb(A, B, C)
                        sq = wser(pq, 6 - N, M)
                        sl = wser([Fraction(x) for x in L], 6 - N, M)
                        for m in range(M + 1):
                            if sq[m] > 0:
                                if sl[m] <= 0:
                                    c = Fraction(10 ** 9)
                                else:
                                    c = sq[m] / sl[m]
                                if c > worst_c:
                                    worst_c, ex_c = c, (A, B, C, m)
        print(f'N={N} (n={n}): {cnt} configurations, sup P_Q/Lb over w^0..w^{M} = {float(worst_c):.4f} at arms,m={ex_c}')


if __name__ == '__main__':
    main()
