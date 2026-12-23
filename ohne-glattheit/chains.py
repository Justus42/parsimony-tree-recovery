"""Exact checks for BEWEIS.md on long caterpillars T with many separate rearranged sites.

T is a caterpillar with pendant blocks of 1 to 3 leaves. S permutes the pendant blocks inside
disjoint windows ("sites"); between sites both trees share a chain of D blocks.
sum_x z^t and sum_x z^t (s-t) are computed exactly (integer polynomials) from the joint law of
the two messages running along the chain.

Usage: python3 chains.py        (under one minute)
"""
import itertools, random
from fractions import Fraction as Fr
import numpy as np

MSG = (1, -1, 0)


def join(p, q):
    if p * q == -1:
        return 0, 1
    return (p or q), 0


def polyadd(a, b, shift=0, c=1):
    if len(a) < len(b) + shift:
        a = a + [0] * (len(b) + shift - len(a))
    else:
        a = a[:]
    for i, v in enumerate(b):
        a[i + shift] += c * v
    return a


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                r[i + j] += u * v
    return r


def block(d):
    x, y = [1], [0]
    for _ in range(d - 1):
        x, y = polyadd(x, y), [0] + [2 * v for v in x]
    return {1: x, -1: x, 0: y}


BLOCK = {d: block(d) for d in (1, 2, 3)}


class State:
    """(u_T, u_S) -> (sum z^t, sum z^t (s-t))"""

    def __init__(self, d):
        self.v = {(m, m): (BLOCK[d][m], [0]) for m in MSG if any(BLOCK[d][m])}

    def site(self, sizes, perm):
        new = {}
        g = len(sizes)
        moves = {}
        for ms in itertools.product(MSG, repeat=g):
            w = [1]
            for d, m in zip(sizes, ms):
                w = polymul(w, BLOCK[d][m])
            if not any(w):
                continue
            for start in MSG:
                u, c = start, 0
                for m in ms:
                    u, k = join(u, m)
                    c += k
                r, e = start, 0
                for i in perm:
                    r, k = join(r, ms[i])
                    e += k
                moves.setdefault(start, []).append((ms, w, u, c, r, e))
        for (p, q), (f, h) in self.v.items():
            for (ms, w, u, c, _, _), (_, _, _, _, r, e) in zip(moves[p], moves[q]):
                a, b = new.get((u, r), ([0], [0]))
                fw, hw = polymul(f, w), polymul(h, w)
                a = polyadd(a, fw, c)
                b = polyadd(polyadd(b, hw, c), fw, c, e - c)
                new[(u, r)] = (a, b)
        self.v = new

    def close(self, d):
        """last block at the end of the chain; returns (sum z^t, sum z^t (s-t))"""
        a, b = [0], [0]
        for (p, q), (f, h) in self.v.items():
            for m in MSG:
                w = BLOCK[d][m]
                c, e = join(p, m)[1], join(q, m)[1]
                fw, hw = polymul(f, w), polymul(h, w)
                a = polyadd(a, fw, c)
                b = polyadd(polyadd(b, hw, c), fw, c, e - c)
        return a, b


def pair(sites, gap, size=lambda: 1, ends=6):
    """sites: list of permutations (tuples). returns n, P, Delta"""
    d0 = size()
    s, n = State(d0), d0

    def run(k):
        nonlocal n
        for _ in range(k):
            d = size()
            s.site((d,), (0,))
            n += d

    run(ends)
    for i, perm in enumerate(sites):
        if i:
            run(gap)
        ds = tuple(size() for _ in perm)
        s.site(ds, perm)
        n += sum(ds)
    run(ends)
    d = size()
    P, D = s.close(d)
    return n + d, P, D


def excess(n, D):
    H, acc = [], 0
    for v in D:
        acc += v
        H.append(acc)
    assert H[-1] == 0 and min(H) >= 0
    return Fr(sum(j * h for j, h in enumerate(H)), sum(H)) - Fr(n - 5, 3), H


def wins(n, D):
    return all(D[k] > 0 for k in range(1, (n - 3) // 3 + 1))


def smooth(n, P, H, b):
    """largest |R(rho e^{i theta})| / R(rho) for |theta| <= 1/sqrt(b), R = H/P, and R(rho)/b"""
    big, lo, hi = 0, 1e9, 0
    top = float(sum(P))
    p, h = np.array([v / sum(P) for v in P], float), np.array([v / sum(P) for v in H], float)
    k = np.arange(len(p))
    kh = np.arange(len(h))
    for rho in (0.4, 0.6, 0.8, 0.9, 1.0):
        r0 = (h * rho**kh).sum() / (p * rho**k).sum()
        lo, hi = min(lo, r0 / b), max(hi, r0 / b)
        for th in np.linspace(0, 1 / b**0.5, 9):
            z = rho * np.exp(1j * th)
            big = max(big, abs((h * z**kh).sum() / (p * z**k).sum()) / r0)
    return big, lo, hi


def selftest(rng):
    """against counting all characters"""
    for _ in range(12):
        perms = [tuple(rng.sample(range(3), 3)) for _ in range(2)]
        sizes = [rng.choice((1, 1, 2)) for _ in range(40)]
        it = iter(sizes)
        n, P, D = pair(perms, 1, lambda: next(it), 1)
        m = 1 + 1 + 3 + 1 + 3 + 1 + 1
        sizes = sizes[:m]
        assert n == sum(sizes)
        order = list(range(m))
        so = order[:2] + [2 + i for i in perms[0]] + [5] + [6 + i for i in perms[1]] + order[9:]
        P2, D2 = [0] * (n + 1), [0] * (n + 1)
        for x in itertools.product((1, -1), repeat=n):
            msgs, c0, pos = [], 0, 0
            for d in sizes:
                u = x[pos]
                for j in range(1, d):
                    u, k = join(u, x[pos + j])
                    c0 += k
                msgs.append(u)
                pos += d
            L = []
            for o in (order, so):
                u, c = msgs[o[0]], c0
                for i in o[1:]:
                    u, k = join(u, msgs[i])
                    c += k
                L.append(c)
            P2[L[0]] += 1
            D2[L[0]] += L[1] - L[0]
        assert P2[: len(P)] == P + [0] * (len(P2[: len(P)]) - len(P)) and D2[: len(D)] == D[: n + 1]
    print("selftest: 12 pairs against direct counting: ok")


if __name__ == "__main__":
    rng = random.Random(5)
    selftest(rng)
    swap = (1, 0)
    print("\nTheorem C: six equal sites at distance gap, blocks of one leaf")
    print("columns: gap, e(T,S), weighted mean of e(T,T_j) over the sites j, E W^2 / sum_j E V_j^2")
    for name, perm in (("neighbour swap", swap), ("reverse 3", (2, 1, 0)), ("mixed 5", (2, 4, 1, 3, 0)), ("mixed 6", (3, 0, 4, 1, 5, 2))):
        for gap in (0, 1, 2, 4, 8, 12):
            n, P, D = pair([perm] * 6, gap)
            e, H = excess(n, D)
            num = den = 0
            for j in range(6):
                same = tuple(range(len(perm)))
                _, _, Dj = pair([perm if i == j else same for i in range(6)], gap)
                ej, Hj = excess(n, Dj)
                num, den = num + ej * sum(Hj), den + sum(Hj)
            print("%-15s %2d  %.4f  %.4f  %.4f%s" % (name, gap, e, num / den, Fr(sum(H), den), "" if wins(n, D) else "  LOSES"))
    print("\nswaps mixed with dense sites, sizes 1 to 3, all k with n >= 3k+3")
    worst = 9
    ok = tot = 0
    for _ in range(40):
        sites = [swap if rng.random() < 0.5 else tuple(rng.sample(range(5), 5)) for _ in range(rng.randint(2, 5))]
        if all(list(p) == sorted(p) for p in sites):
            continue
        n, P, D = pair(sites, rng.randint(0, 5), lambda: rng.choice((1, 2, 3)), 3)
        tot += 1
        ok += wins(n, D)
        worst = min(worst, float(excess(n, D)[0]))
    print("T wins everywhere in %d of %d pairs, smallest excess %.3f" % (ok, tot, worst))
    print("\nR = H/P_n: growth off the real axis for |theta| <= 1/sqrt(b), and R(rho)/b for rho in [0.4, 1]; b = number of moved blocks")
    for r in (2, 5, 10, 20):
        for perm in ((1, 0), (2, 4, 1, 3, 0)):
            n, P, D = pair([perm] * r, 3)
            e, H = excess(n, D)
            print("sites %2d of size %d, n=%3d: growth %.3f, R/b from %.4f to %.4f" % ((r, len(perm), n) + smooth(n, P, H, r * len(perm))))
