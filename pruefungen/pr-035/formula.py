"""Formula (1), the limit constants and the lower bound (2) against exact integers (reviewer's program).  usage: formula.py PAIRDIR"""
import cmath
import math
import random
import sys
from itertools import product
from math import comb, pi


def pairs(m):
    for line in open(f"{sys.argv[1]}/own_{m}.txt"):
        yield [[int(x) for x in p.split()] for p in line.split("|")]


def cost(post, col):
    st = []
    for v in post:
        if v >= 0:
            st.append((99 if col[v] == 1 else 0, 99 if col[v] == 0 else 0))
        else:
            b, a = st.pop(), st.pop()
            st.append((min(a[0], a[1] + 1) + min(b[0], b[1] + 1), min(a[1], a[0] + 1) + min(b[1], b[0] + 1)))
    return min(st[0])


def table(T, S, m):
    """(M, t) -> sum of s - t over the colourings of M"""
    D = {}
    for c in product((0, 1, None), repeat=m):
        t, s = cost(T, c), cost(S, c)
        if s != t:
            key = (tuple(x is not None for x in c), t)
            D[key] = D.get(key, 0) + s - t
    return {a: b for a, b in D.items() if b}


def X(d, k):
    return [comb(d - 1 - i, i) << i if d - 1 - i >= 0 else 0 for i in range(k + 1)]


def Y(d, k):
    return [0] * (k + 1) if d == 1 else ([0] + [2 * x for x in X(d - 1, k)])[:k + 1]


def exact(D, sizes, k):
    XY = [(Y(d, k), X(d, k)) for d in sizes]
    total = 0
    for (M, t), v in D.items():
        p = [0] * (k + 1)
        if t <= k:
            p[t] = v
        for i, inM in enumerate(M):
            f = XY[i][inM]
            p = [sum(p[j] * f[e - j] for j in range(e + 1)) for e in range(k + 1)]
        total += p[k]
    return total


def G(D, sizes, q):
    z = -q / (2 * (1 + q) ** 2)
    N = [(1 - q**d) / (1 - q) for d in sizes]
    tot = 0
    for (M, t), v in D.items():
        p = v * z**t
        for i, inM in enumerate(M):
            p *= (1 + q) * N[i] if inM else 1 - N[i]
        tot += p
    return (1 - q) * tot / (1 + q) ** 3


def main():
    rng = random.Random(35)
    P = {m: list(pairs(m)) for m in (4, 5, 6, 7)}
    err = 0
    for it in range(40):  # circle |q| = 0.45, trapezoidal rule converges geometrically
        m = rng.choice((4, 5, 6, 7))
        T, S = rng.choice(P[m])
        k = rng.randint(3, 20)
        sizes = [1] * m
        for _ in range(3 * k + 3 - m):
            sizes[rng.randrange(m) if rng.random() < .5 else 0] += 1
        D = table(T, S, m)
        L, s = 512, 0
        for j in range(L):
            q = 0.45 * cmath.exp(2j * pi * (j + .5) / L)
            s += G(D, sizes, q) * q / (q * (1 + q)) ** (k + 1)
        v, e = (-2) ** k * s / L, exact(D, sizes, k)
        err = max(err, abs(v - e) / e)
    print(f"formula (1) by numerical integration, 40 random cases, k = 3..20: largest relative error {err:.1e}")
    # bound (2) at the transition: exact value / 4^15 * 2 pi / 2^14 must be at least M(14) - R
    low = 1e9
    for m, R in ((4, 0.034e-3), (5, 0.054e-3), (6, 0.206e-3), (7, 0.593e-3)):
        for it in range(25):
            T, S = rng.choice(P[m])
            sizes = [2] * m
            for _ in range(45 - 2 * m):
                sizes[rng.randrange(m) if it % 2 else 0] += 1
            v = exact(table(T, S, m), sizes, 14) * 2 * pi / 2**14 / 4**15
            assert v > 1.081e-3 - R
            low = min(low, v)
    print(f"k = 14, n = 45, 100 random cases: smallest value in the units of (2) {low:.3e}; the proof guarantees 1.081e-3 - R > 0")
    nni = None
    for m in (4, 5, 6, 7):
        best = 1e9
        for T, S in P[m]:
            D = table(T, S, m)
            for big in range(m):
                sizes = [2] * m
                sizes[big] = 200
                y = 1e-3
                best = min(best, G(D, sizes, complex(-.5, y)).real / y**2)
        nni = nni or best
        print(f"m={m}: limit constant for sizes (2,...,2,large) {best:.4f}, relative to the closest neighbour {best / nni:.3f}")


main()
