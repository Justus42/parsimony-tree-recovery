"""Independent checks for pull request 42 (stichproben/BEWEIS.md). Written without reading the programs there.

usage: python3 pr-042.py algebra | satz1 | steps4 | forcing | chains | probes N | pairs | affinity | level
"""
import itertools
import math
import random
import sys
from fractions import Fraction as F
from math import comb, exp, log, sqrt
from multiprocessing import Pool

import numpy as np

A, B, S = 1, 2, 3  # messages: set of optimal colours


def jn(p, q):
    return (p & q) or 3


# ---------- polynomials in z ----------
def padd(p, q):
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def ple(p, q):
    return all((p[i] if i < len(p) else 0) <= (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q))))


def XY(m):
    X, Y = [[0], [1]], [[1], [0]]  # m = 0: only the message *
    for i in range(1, m):
        X.append(padd(X[i], Y[i]))
        Y.append([0] + [2 * c for c in X[i]])
    return X, Y


def size(n, v):
    c = lambda a, b: comb(a, b) if a >= 0 and b >= 0 else 0
    return 2**v * (c(n - 1 - v, v) + c(n - v, v)) if v >= 0 else 0


# ---------- trees: adjacency dict, leaves 0..n-1, inner nodes >= n ----------
def rand_tree(n, rng, kind="random"):
    adj = {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}
    for i in range(3, n):
        if kind == "cat":
            v = i - 1
        elif kind == "few":  # few cherries: mostly extend at the last leaf
            v = i - 1 if rng.random() < 0.9 else rng.choice(list(adj))
        else:
            v = rng.choice(list(adj))
        insert(adj, i, v, rng.choice(adj[v]), n + i - 2)
    return adj


def insert(adj, leaf, u, v, w):
    adj[u][adj[u].index(v)] = w
    adj[v][adj[v].index(u)] = w
    adj[w] = [u, v, leaf]
    adj[leaf] = [w]


def balanced(n):
    adj, nxt = {}, [n]

    def link(u, v):
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)

    def rec(lo, hi):
        if hi - lo == 1:
            return lo
        m = (lo + hi) // 2
        l, r = rec(lo, m), rec(m, hi)
        v = nxt[0]
        nxt[0] += 1
        link(l, v)
        link(r, v)
        return v

    a, b, c = rec(0, n // 3), rec(n // 3, 2 * n // 3), rec(2 * n // 3, n)
    for x in (a, b, c):
        link(x, nxt[0])
    return adj


def relabel(adj, p):
    f = lambda v: p[v] if v < len(p) else v
    return {f(v): [f(w) for w in ws] for v, ws in adj.items()}


def nni(adj, rng):
    n = (len(adj) + 2) // 2
    adj = {v: list(w) for v, w in adj.items()}
    e = [(u, v) for u in adj if u >= n for v in adj[u] if v >= n]
    u, v = rng.choice(e)
    a = rng.choice([x for x in adj[u] if x != v])
    c = rng.choice([x for x in adj[v] if x != u])
    for x, y, o in ((u, c, a), (v, a, c)):
        adj[x][adj[x].index(o)] = y
    adj[a][adj[a].index(u)] = v
    adj[c][adj[c].index(v)] = u
    return adj


def all_trees(n):
    def rec(adj, i):
        if i == n:
            yield adj
            return
        for u in list(adj):
            for v in adj[u]:
                if u < v:
                    b = {x: list(w) for x, w in adj.items()}
                    insert(b, i, u, v, n + i - 2)
                    yield from rec(b, i + 1)

    yield from rec({0: [n], 1: [n], 2: [n], n: [0, 1, 2]}, 3)


def post(adj, v, u):
    """(node, parent) below direction u -> v, children first"""
    o = [(v, u)]
    for x, p in o:
        if len(adj[x]) > 1:
            o.extend((w, x) for w in adj[x] if w != p)
    return o[::-1]


def splits(adj):
    n = (len(adj) + 2) // 2
    m, out = {}, set()
    for v, p in post(adj, adj[0][0], 0):
        m[v] = 1 << v if v < n else sum(m[w] for w in adj[v] if w != p)
        out.add(m[v])
    return out


def shape(adj):
    """canonical form up to renaming leaves"""
    n = (len(adj) + 2) // 2

    def f(v, p):
        return "." if v < n else "(" + "".join(sorted(f(w, v) for w in adj[v] if w != p)) + ")"

    return min(f(adj[l][0], l) for l in range(n))


def scores(adj, n=None):
    """t(x) for all 2^n characters; bit i of the index is the colour of leaf i"""
    n = n or (len(adj) + 2) // 2
    x = np.arange(1 << n)
    m = {}
    c = np.zeros(1 << n, np.int8)
    for v, p in post(adj, adj[0][0], 0) + [(0, None)]:
        if v < n:
            m[v] = (1 + (x >> v & 1)).astype(np.int8)
        else:
            a, b = (m.pop(w) for w in adj[v] if w != p)
            i = a & b
            c += i == 0
            m[v] = np.where(i == 0, 3, i).astype(np.int8)
    c += (m[0] & m[adj[0][0]]) == 0
    return c


def possible(adj, v, u, fix):
    """exact set of messages the direction u -> v can send if the leaves in fix have the given messages and all
    other leaves (blocks) send an arbitrary message"""
    m = {}
    for x, p in post(adj, v, u):
        if len(adj[x]) == 1:
            m[x] = {fix[x]} if x in fix else {A, B, S}
        else:
            a, b = (m[w] for w in adj[x] if w != p)
            m[x] = {jn(s, t) for s in a for t in b}
    return m[v]


# ---------- Section 5: Lemma 3, 4, 6 ----------
class Dirs:
    def __init__(self, adj, Q):
        self.adj, self.Q = adj, Q
        self.n = n = (len(adj) + 2) // 2
        self.ch = {}  # cherries in direction (u -> v)
        cherry = {v: sum(w < n for w in adj[v]) == 2 for v in adj if v >= n}
        self.e = sum(cherry.values())
        o = post(adj, adj[0][0], 0)
        for v, p in o:
            self.ch[p, v] = 0 if v < n else sum(self.ch[v, w] for w in adj[v] if w != p) + (p != 0 and cherry[v] and p >= n) if v >= n else 0
        # directions towards the root, and those that start at a node with a leaf parent, by total count
        for v, p in o[::-1]:
            if p == 0:
                self.ch[v, p] = 0
        for v, p in o[::-1]:
            if v < n:
                continue
            for w in adj[v]:
                if w != p:
                    oth = [x for x in adj[v] if x != w]
                    both = all(x < n for x in oth)
                    self.ch[w, v] = 1 if both else sum(self.ch[v, x] for x in oth)
        r = adj[0][0]
        self.ch[0, r] = 1 if all(x < n for x in adj[r] if x) else sum(self.ch[r, x] for x in adj[r] if x)
        self.forks = {v for v in adj if v >= n and all(self.ch[v, w] > Q for w in adj[v])}

    def kids(self, u, v):
        return [(v, w) for w in self.adj[v] if w != u]

    def light(self, d):
        return self.ch[d] <= self.Q

    def lemma3(self, d):
        u, v = d
        if v < self.n:
            return [v]
        p, q = self.kids(u, v)
        if self.ch[p] and self.ch[q]:
            return self.lemma3(p) + self.lemma3(q)
        if p[1] >= self.n:
            p, q = q, p  # p is a block
        if q[1] < self.n:
            return [p[1], q[1]]
        for z in self.kids(*q):
            if z[1] < self.n:
                return [p[1], z[1]]
        return [p[1]] + self.lemma3(q)

    def heavy2(self, d):
        """case 2 for a heavy direction whose way back is heavy"""
        g1, g2 = self.kids(*d)
        if self.light(g1) and self.light(g2):
            return self.lemma3(g1) + self.lemma3(g2)
        if not self.light(g1):
            g1, g2 = g2, g1
        assert self.light(g1), "Lemma 4: first node"
        h1, h2 = self.kids(*g2)
        if not self.light(h1):
            h1, h2 = h2, h1
        assert self.light(h1), "Lemma 4: second node"
        return self.lemma3(g1) + self.lemma3(h1)

    def lemma4(self, d):
        if self.light(d):
            return self.lemma3(d)
        p, q = self.kids(*d)
        lp, lq = self.light(p), self.light(q)
        if lp and lq:
            return self.lemma3(p) + self.lemma3(q)
        if not lp and not lq:
            return self.heavy2(p) + self.heavy2(q)
        if lq:
            p, q = q, p
        e1, e2 = self.kids(*q)
        for e in (e1, e2):
            if self.light(e):
                return self.lemma3(p) + self.lemma3(e)
        return self.lemma3(p) + self.heavy2(e1) + self.heavy2(e2)

    def near(self, v, r):
        """nodes at distance <= r from v, with distances"""
        d, o = {v: 0}, [v]
        for x in o:
            if d[x] < r:
                for w in self.adj[x]:
                    if w not in d:
                        d[w] = d[x] + 1
                        o.append(w)
        return d


def dirs_ok(d):
    """cherry counts of Dirs against a direct count"""
    for (u, v), c in d.ch.items():
        nodes = {x for x, _ in post(d.adj, v, u)}
        assert c == sum(1 for x in nodes if x >= d.n and sum(w in nodes and w < d.n for w in d.adj[x]) == 2), (u, v)


def cherry_probes(T, U, Q):
    """probe places from cherries of T that are not cherries of U: (N, j, xi, tau, sigma), each checked exactly"""
    dT, dU = Dirs(T, Q), Dirs(U, Q)
    n, out, cand = dT.n, [], 0
    for v in T:
        if v < n:
            continue
        lv = [w for w in T[v] if w < n]
        if len(lv) != 2:
            continue
        cand += 1
        i, j = lv
        if any(f in dT.forks for f in dT.near(j, 6)) or any(f in dU.forks for f in dU.near(j, 6)):
            continue
        D = next((v, w) for w in T[v] if w >= n)
        q = U[j][0]
        d1, d2 = [(q, w) for w in U[q] if w != j]
        if i in {x for x, _ in post(U, d2[1], d2[0])}:
            d1, d2 = d2, d1
        assert d1[1] >= n, "common cherry"
        e, e2 = dU.kids(*d1)
        if i in {x for x, _ in post(U, e2[1], e2[0])}:
            e, e2 = e2, e
        f = set(dT.lemma4(D)) | set(dU.lemma4(d2)) | set(dU.lemma4(e2))
        assert i not in f and j not in f
        assert len(f) <= 45 * Q
        xi = {b: A for b in f}
        xi[i] = B
        aT, aU = possible(T, v, j, xi), possible(U, q, j, xi)
        assert aT == {S} and aU == {A}, (aT, aU)
        out.append((f | {i, j}, j, xi, 0, 1))
    return out, cand, dT, dU


def greedy(pr):
    used, out = set(), []
    for p in sorted(pr, key=lambda p: len(p[0])):
        if not used & p[0]:
            used |= p[0]
            out.append(p)
    return out


def common_cherry(T, U, n):
    c = lambda t: {frozenset(w for w in t[v] if w < n) for v in t if v >= n and sum(w < n for w in t[v]) == 2}
    return c(T) & c(U)


# ---------- modes ----------
def algebra():
    N = 60
    X, Y = XY(2 * N + 2)
    Z = [padd([2 * c for c in X[m]], Y[m]) for m in range(2 * N + 1)]
    for n in range(2, N + 1):
        assert all(size(n, v) == (Z[n][v] if v < len(Z[n]) else 0) for v in range(n))
        assert ple(Z[n], padd(X[n], X[n + 1])) and ple(padd(X[n], X[n + 1]), Z[n]) and ple(Z[n - 1], Z[n])
        for a in range(1, n):
            assert ple(pmul(X[a], X[n - a]), X[n])
        R = lambda v: F(size(n, v + 1), size(n, v))
        for v in range(0, n // 2):
            if n - 2 * v - 1 <= 0:
                continue
            assert R(v) == F(2 * (2 * n - 3 * v - 3) * (n - 2 * v) * (n - 2 * v - 1), (2 * n - 3 * v) * (v + 1) * (n - v - 1))
            assert R(v) <= F(2 * n, v + 1)
            assert v + 1 >= n // 2 or n - 2 * v - 3 <= 0 or R(v + 1) / R(v) <= F(v + 1, v + 2)
        for k in range(1, n // 2):
            pi = F(k * (n - k), (n - 2 * k + 1) * (2 * n - 3 * k))
            assert F(2 * X[n][k - 1], size(n, k)) == pi
            if k <= n / 10:
                assert F(k, 2 * n) <= pi <= F(67, 1000) and 1 / R(k - 1) <= F(k, n) and size(n, k - 2) <= size(n, k) / R(k - 1) ** 2
    rng = random.Random(1)
    for _ in range(4000):  # inequality of Lemma 9
        g = rng.randint(1, 6)
        ms = [rng.choice([1, 1, 2, 3, rng.randint(1, 15)]) for _ in range(g)]
        n = sum(ms) + rng.randint(0, 20)
        r = [1]
        for m in ms:
            r = pmul(pmul(r, [1, 2]), X[m])
        assert ple(Z[n], pmul(r, Z[n - sum(ms) + g] if n - sum(ms) + g else [1]))
    print("algebra: |A_k|, R_v, pi, z_{k-1}, products, block inequality: ok up to n =", N)
    for c in (3.1, 3.3, 3.5, 4, 5, 10):
        a = 1 / c
        h = lambda p: -p * log(p) - (1 - p) * log(1 - p)
        I = log(2) - a * log(2) - (1 - a) * h(a / (1 - a))
        print(f"  n/k = {c}: 1/I = {1 / I:.1f}, 12/eps^2 = {12 / (c - 3) ** 2:.1f}")
    # uniform choice of eta in schranke-5k section 7 with eps = 1, for k >= 800, n >= 5k + 3
    d, E = F(1, 4), 29
    k = 800
    rho = F(5 * k + 3 - 2 * (k + E), 2 * (k + E) + 2)
    eta = F(1, 1000)
    D = 1 + eta
    q = 1 / (D + d)
    print("  5k, eps = 1: eta = 1/1000 works for all k >= 800:", rho >= D + d and d * E >= (D + 2 * q * d) / (1 - q), "rho >=", float(rho))


def satz1():
    for n in range(4, 9):
        seen, tr = set(), [splits(t) for t in all_trees(n)]
        reps = []
        for t in all_trees(n):
            s = shape(t)
            if s not in seen:
                seen.add(s)
                reps.append(splits(t))
        E = 2 * n - 3
        for T in reps:
            T = sorted(T)
            miss = {sum(1 << i for i, s in enumerate(T) if s not in U) for U in tr} - {0}
            # x in A_1(T) has s(x) = 1 iff its split is in S; T wins iff every other S misses a drawn split
            mn = [m for m in miss if not any(q & m == q and q != m for q in miss)]
            win = [0] * (E + 1)
            for U in range(1 << E):
                if all(U & m for m in mn):
                    win[U.bit_count()] += 1
            for m in range(0, 60, 7):
                surj = lambda u: sum((-1) ** (u - i) * comb(u, i) * F(i, E) ** m for i in range(u + 1))
                p = sum(c * surj(u) for u, c in enumerate(win))
                assert p == sum((-1) ** j * comb(n - 3, j) * (1 - F(j, E)) ** m for j in range(n - 2))
        print(f"satz1 n={n}: {len(reps)} shapes against all {len(tr)} trees, exact probabilities agree")
    for n, m in ((200, 1468), (400, 3338)):
        print(f"  Theorem 1 at n={n}, m={m}: {float(sum((-1) ** j * comb(n - 3, j) * (1 - F(j, 2 * n - 3)) ** m for j in range(n - 2))):.4f}")


def all_shapes(n):
    """one labelled tree for every shape with n leaves"""
    level = {"": {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}}
    for i in range(3, n):
        nxt = {}
        for adj in level.values():
            for u in list(adj):
                for v in adj[u]:
                    if u < v:
                        b = {x: list(w) for x, w in adj.items()}
                        insert(b, i, u, v, n + i - 2)
                        nxt.setdefault(shape_of(b, n), b)
        level = nxt
    return list(level.values())


def shape_of(adj, n):
    f = lambda v, p: "." if v < n else "(" + "".join(sorted(f(w, v) for w in adj[v] if w != p)) + ")"
    return min(f(adj[l][0], l) for l in adj if l < n)


def steps4():
    """Theorem 4 (i)-(iii) with all characters, all shapes n <= 11 (inner edges, p_e and p_ee')"""
    worst = [0, 0]
    for n in range(4, 13):
        shapes = all_shapes(n)
        for T in shapes:
            t = scores(T)
            x = np.arange(1 << n)
            K = []
            for u in T:
                for v in T[u]:
                    if n <= u < v:
                        arms = [w for w in T[u] if w != v] + [w for w in T[v] if w != u]
                        ms = []
                        for w, r in zip(arms, (u, u, v, v)):
                            m = {}
                            for y, p in post(T, w, r):
                                if y < n:
                                    m[y] = 1 + (x >> y & 1)
                                else:
                                    a, b = (m[c] for c in T[y] if c != p)
                                    m[y] = np.where(a & b, a & b, 3)
                            ms.append(m[w])
                        a, b, c, d = ms
                        inK = (a == b) & (c == d) & (a & c == 0)
                        K.append(inK)
                        for sw in (0, 1):
                            S_ = {y: list(w) for y, w in T.items()}
                            p, q = arms[0], arms[2 + sw]
                            S_[u][S_[u].index(p)] = q
                            S_[v][S_[v].index(q)] = p
                            S_[p][S_[p].index(u)] = v
                            S_[q][S_[q].index(v)] = u
                            df = scores(S_, n) - t
                            assert df[inK].min(initial=1) == 1 and df[~inK].max() <= 0 and df.min() >= -1
            for k in range(1, n // 2 + 1):
                if not size(n, k):
                    continue
                L = t == k
                assert L.sum() == size(n, k)
                for i, e in enumerate(K):
                    c = int((L & e).sum())
                    assert c <= 2**k * comb(n - k, k - 1)
                    worst[0] = max(worst[0], c / (2**k * comb(n - k, k - 1)))
                    for f in K[:i]:
                        c2 = int((L & e & f).sum())
                        assert c2 <= size(n, k - 2)
                        if size(n, k - 2):
                            worst[1] = max(worst[1], c2 / size(n, k - 2))
        print(f"steps4 n={n}: {len(shapes)} shapes, all characters, all k: (i), (ii), (iii) hold")
    print("  largest ratio to the bound in (ii), (iii):", worst)


def forcing():
    rng = random.Random(3)
    for n in (4, 5, 6, 9, 14, 30):
        for kind in ("cat", "few", "random"):
            for _ in range(10):
                dirs_ok(Dirs(rand_tree(n, rng, kind), 1))
    stat = {}
    for Q in (1, 2, 3, 5):
        for n, reps in ((8, 60), (20, 60), (60, 30), (200, 8)):
            for kind in ("cat", "few", "random", "bal"):
                for _ in range(reps if kind != "bal" else 1):
                    t = balanced(n) if kind == "bal" else rand_tree(n, rng, kind)
                    d = Dirs(t, Q)
                    assert len(d.forks) * Q <= d.e
                    if d.forks:
                        assert d.e > Q * (len(d.forks) + 2)
                    for (u, v), h in d.ch.items():
                        if h <= 40 and h >= 1:
                            f = d.lemma3((u, v))
                            dist = d.near(v, 2 * h + 2)
                            assert len(set(f)) == len(f) <= 3 * h - 1 and all(b in dist for b in f)
                            assert possible(t, v, u, {b: A for b in f}) == {A}
                        nd = {x for x, _ in post(t, v, u)}
                        if not any(f in d.forks for f in d.near(v, 3)):
                            f = d.lemma4((u, v))
                            dist = d.near(v, 2 * Q + 6)
                            assert len(set(f)) == len(f) <= 15 * Q and set(f) <= nd and all(b in dist for b in f)
                            assert possible(t, v, u, {b: A for b in f}) == {A}
                            stat[Q] = stat.get(Q, 0) + (h > Q)
    print("forcing: Lemma 3 and 4 for Q = 1, 2, 3, 5; heavy directions forced:", stat)
    for n in (3 * 2**11, 3 * 2**12, 3 * 2**13, 20000):
        d = Dirs(balanced(n), 384)
        print(f"  Q = 384, balanced n = {n}: {len(d.forks)} fork nodes, e/Q = {d.e / 384:.1f}")
        assert len(d.forks) <= d.e / 384


def _pairs(arg):
    n, T = arg
    c = [0, 0, 0]
    for U in all_trees(n):
        if common_cherry(T, U, n) or splits(U) == splits(T):
            continue
        c[0] += 1
        pr, cand, _, _ = cherry_probes(T, U, 384)
        assert len(pr) == cand >= 2
        c[1] += cand
        c[2] = max(c[2], max(len(p[0]) for p in pr))
    return c


def pairs():
    """every cherry of T is a probe place, for all S without a common cherry (small trees, every shape of T)"""
    for n in range(4, 9):
        reps = {}
        for t in all_trees(n):
            reps.setdefault(shape(t), t)
        jobs = [(n, t) for t in reps.values()]
        with Pool(4) as p:
            r = p.map(_pairs, jobs, 1)
        print(f"pairs n={n}: {len(jobs)} shapes, {sum(x[0] for x in r)} pairs without common cherry, {sum(x[1] for x in r)} probe places, largest {max(x[2] for x in r)}")


def probes(N):
    """big pairs with small Q, disjoint places, loss of cherries near forks; Lemma 2 on long chains"""
    rng = random.Random(5)
    for Q in (1, 2, 4, 16, 384):
        tot = lost = best = 0
        for kt in ("bal", "random", "few"):
            for ks in ("bal", "random", "cat", "nni"):
                T = balanced(N) if kt == "bal" else rand_tree(N, rng, kt)
                p = list(range(N))
                rng.shuffle(p)
                if ks == "nni":
                    U = T
                    for _ in range(3 * N):
                        U = nni(U, rng)
                else:
                    U = relabel(balanced(N) if ks == "bal" else rand_tree(N, rng, ks), p)
                if common_cherry(T, U, N):
                    # recolouring argument needs none in common: swap labels until none is left
                    for _ in range(1000):
                        cc = common_cherry(T, U, N)
                        if not cc:
                            break
                        q = list(range(N))
                        i, j = next(iter(cc)).__iter__().__next__(), rng.randrange(N)
                        q[i], q[j] = j, i
                        U = relabel(U, q)
                    if common_cherry(T, U, N):
                        continue
                pr, cand, dT, dU = cherry_probes(T, U, Q)
                assert len(dT.forks) <= dT.e / Q and len(dU.forks) <= dU.e / Q
                assert cand - len(pr) <= 96 * (len(dT.forks) + len(dU.forks))
                tot += cand
                lost += cand - len(pr)
                best += len(greedy(pr))
        print(f"probes n={N} Q={Q}: {tot} cherries, {lost} too near a fork, {best} disjoint places; every place verified exactly")
    # Lemma 2
    cnt = runs_seen = 0
    for _ in range(1500):
        n = rng.randint(6, 90)
        T = rand_tree(n, rng, rng.choice(["cat", "cat", "few", "random"]))
        U = T
        for _ in range(rng.choice([1, 1, 2, 3, 6])):
            if rng.random() < 0.5:
                U = nni(U, rng)
            else:
                q = list(range(n))
                i, j = rng.sample(range(n), 2)
                q[i], q[j] = j, i
                U = relabel(U, q)
        if splits(T) == splits(U):
            continue
        r = lemma2(T, U, n, rng)
        cnt += 1
        runs_seen += r
    print(f"lemma2: {cnt} pairs, {runs_seen} runs with at least two regular leaves: parts, disjointness, c <= 2b, (2), |s-t| <= c-1 hold")


def chain_info(t, n):
    """deep leaves and their neighbour pairs; here blocks are leaves (common cherries are allowed, see below)"""
    hang = {v: [w for w in t[v] if w < n] for v in t if v >= n}
    deep = {}
    for i in range(n):
        d, o, ok = {t[i][0]: 0}, [t[i][0]], True
        for x in o:
            if len(hang[x]) != 1:
                ok = False
                break
            if d[x] < 4:
                for w in t[x]:
                    if w >= n and w not in d:
                        d[w] = d[x] + 1
                        o.append(w)
        if ok:
            deep[i] = frozenset(hang[w][0] for w in t[t[i][0]] if w >= n)
    return deep, sum(len(h) == 2 for h in hang.values())


def contract(T, U, n):
    """collapse common cherries to blocks; returns both block trees and the block sizes"""
    T, U = ({v: list(w) for v, w in t.items()} for t in (T, U))
    while True:
        m = len([v for v in T if len(T[v]) == 1])
        L = {v for v in T if len(T[v]) == 1}
        ch = lambda t: {frozenset(w for w in t[v] if w in L): v for v in t if v not in L and sum(w in L for w in t[v]) == 2}
        a, b = ch(T), ch(U)
        c = set(a) & set(b)
        if not c or m <= 4:
            break
        f = next(iter(c))
        i, j = f
        for t, v in ((T, a[f]), (U, b[f])):
            w = next(x for x in t[v] if x not in f)
            t[w][t[w].index(v)] = i
            t[i] = [w]
            del t[v], t[j]
    leaves = sorted(v for v in T if len(T[v]) == 1)
    m = len(leaves)
    out = []
    for t in (T, U):
        name = {v: i for i, v in enumerate(leaves)}
        for v in t:
            if v not in name:
                name[v] = m + len(name) - m
        out.append({name[v]: [name[w] for w in ws] for v, ws in t.items()})
    return out[0], out[1], m


def span(t, Y):
    Y = set(Y)
    r = next(iter(Y))
    keep = {r}
    has = {}
    for v, p in post(t, t[r][0], r):
        has[v] = v in Y or any(has[w] for w in t[v] if w != p)
        if has[v]:
            keep.add(v)
    return keep if len(Y) > 1 else Y


def fitch(t, col):
    r = 0
    m, c = {}, 0
    for v, p in post(t, t[r][0], r):
        if len(t[v]) == 1:
            m[v] = col[v]
        else:
            a, b = (m[w] for w in t[v] if w != p)
            c += not a & b
            m[v] = jn(a, b)
    return c + (not m[t[r][0]] & col[r])


def restricted(t, Y):
    """splits induced on Y"""
    out = set()
    for v, p in post(t, t[Y[0]][0], Y[0]):
        s = frozenset(x for x, _ in post(t, v, p) if x in Y)
        out.add(s)
    return out


def lemma2(T, U, n, rng):
    T, U, n = contract(T, U, n)
    if n < 4:
        return 0
    dT, eT = chain_info(T, n)
    dU, eU = chain_info(U, n)
    reg = {i for i in dT if i in dU and dT[i] == dU[i]}
    b = n - len(reg)
    b1 = sum(1 for i in dT if i in dU and dT[i] != dU[i])
    e = max(eT, eU)
    assert n - len(dT) <= 18 * eT and n - len(dU) <= 18 * eU and b <= 36 * e + b1 and b >= 1
    parts, seen = [[i] for i in range(n) if i not in reg], set()
    for i in sorted(reg):
        if i in seen:
            continue
        run, st = {i}, [i]
        while st:
            for y in dT[st.pop()]:
                if y in reg and y not in run:
                    run.add(y)
                    st.append(y)
        seen |= run
        parts.append(sorted(run))
    assert len(parts) <= 2 * b
    big = 0
    for t in (T, U):
        used = set()
        for Y in parts:
            s = span(t, Y)
            assert not used & s
            used |= s
    for Y in parts:
        if len(Y) > 1:
            big += 1
            assert restricted(T, Y) == restricted(U, Y)
    for _ in range(5):
        col = {i: rng.choice([A, B]) for i in range(n)}
        assert abs(fitch(T, col) - fitch(U, col)) <= len(parts) - 1
    return big


def chains():
    """window places (Lemma 5) inside real pairs of long caterpillars, and joint action of all disjoint places"""
    rng = random.Random(13)
    places = joint = 0
    for _ in range(60):
        n = rng.randint(30, 70)
        T = rand_tree(n, rng, "cat")
        p = list(range(n))
        kind = rng.randrange(3)
        if kind == 0:
            rng.shuffle(p)
        elif kind == 1:  # local disorder
            for i in range(0, n - 3, 3):
                q = p[i:i + 3]
                rng.shuffle(q)
                p[i:i + 3] = q
        else:  # two chains zipped together
            p = p[::2] + p[1::2]
        U = relabel(T, p)
        T, U, n = contract(T, U, n)
        if n < 5:
            continue
        dT, dU = chain_info(T, n)[0], chain_info(U, n)[0]
        pr = []
        for i in dT:
            if i in dU and dT[i] != dU[i]:
                N = {b for t in (T, U) for b in t_window(t, i, n)}
                for _ in range(20000):
                    xi = {b: rng.choice([A, B]) for b in N}
                    a, c = possible(T, T[i][0], i, xi), possible(U, U[i][0], i, xi)
                    if len(a) == len(c) == 1 and a != c:
                        d = {A: 1, B: -1, S: 0}
                        pr.append((N | {i}, i, xi, d[min(a)], d[min(c)]))
                        break
                else:
                    raise AssertionError("no colouring found")
        places += len(pr)
        pr = greedy(pr)
        for _ in range(20):
            col = {i: rng.choice([A, B, S]) for i in range(n)}  # S: a block that sends *
            for _, j, xi, _, _ in pr:
                col.update(xi)
                col[j] = A
            t0, s0 = fitch(T, col), fitch(U, col)
            on = [q for q in pr if rng.random() < 0.5]
            for q in on:
                col[q[1]] = B
            assert fitch(T, col) - t0 == sum(q[3] for q in on) and fitch(U, col) - s0 == sum(q[4] for q in on)
            joint += len(on) > 1
    print(f"chains: {places} window places in caterpillar pairs verified exactly, {joint} joint recolourings add up")


def t_window(t, i, n):
    v0, out = t[i][0], []
    for v in t[v0]:
        p = v0
        if v < n:
            continue
        for _ in range(4):
            out.append(next(w for w in t[v] if w < n))
            p, v = v, next((w for w in t[v] if w >= n and w != p), None)
    return out


def affinity():
    """Lemma 7 and 8 with all characters for pairs up to n = 14, with one-leaf and larger blocks"""
    rng = random.Random(9)
    lo, hi8, mult = 1e9, {}, 0
    for trial in range(400):
        n = rng.choice([8, 9, 10, 11, 12, 13])
        kinds = ["cat", "few", "random"]
        T, U = rand_tree(n, rng, rng.choice(kinds)), rand_tree(n, rng, rng.choice(kinds))
        if rng.random() < 0.5:
            U = relabel(U, rng.sample(range(n), n))
        if common_cherry(T, U, n) or splits(T) == splits(U):
            continue
        pr = greedy(cherry_probes(T, U, 384)[0])
        t, s = scores(T), scores(U)
        x = np.arange(1 << n)
        act = []
        for N, j, xi, _, _ in pr:
            a = np.ones(1 << n, bool)
            for i, c in xi.items():
                a &= (x >> i & 1) == c - 1
            act.append(a)
            y = x ^ (1 << j)
            sg = np.where(x >> j & 1, -1, 1)
            assert (t[y] - t == 0)[a].all() and ((s[y] - s) == sg)[a].all()
        nA = sum(a.astype(int) for a in act)
        # simultaneous flips add up
        flip = sum(np.where(a, 1 << p[1], 0) for a, p in zip(act, pr))
        y = x ^ flip
        exp_ = sum(np.where(a, np.where(x >> p[1] & 1, -1, 1), 0) for a, p in zip(act, pr))
        assert (s[y] - s == exp_).all() and (t[y] == t).all()
        mult += len(pr) > 1
        for z in (0.15, 0.4, 0.7, 0.95):
            wT, wS = z ** t.astype(float), z ** s.astype(float)
            Z = wT.sum()
            assert abs(wS.sum() / Z - 1) < 1e-9
            Bt = np.sqrt(wT * wS).sum() / Z
            be = (1 + sqrt(z)) / sqrt(2 * (1 + z))
            mid = sqrt((wT * be**nA).sum() * (wS * be**nA).sum()) / Z
            bound = math.prod(1 - (z / 4) ** len(p[0]) * (1 - be) for p in pr)
            assert Bt <= mid + 1e-12 and mid <= bound + 1e-12
            lo = min(lo, bound - Bt)
        for k in range(1, n // 3 + 1):
            z = size(n, k) / size(n, k + 1)
            if z > 1:
                continue
            L = t == k
            lhs = (z ** ((s[L] - t[L]) / 2.0)).mean()
            w = z ** ((s.astype(float) + t) / 2)
            Bt = w.sum() / (z ** t.astype(float)).sum()
            ratio = lhs / Bt
            assert abs(ratio - (w[L].sum() / w.sum()) / (size(n, k) * z**k / (z ** t.astype(float)).sum())) < 1e-9
            hi8[k] = max(hi8.get(k, 0), ratio)
    print(f"affinity: Lemma 7 chain of inequalities holds; {mult} pairs with several disjoint places; largest C_1 seen in Lemma 8 by k: { {k: round(float(v), 3) for k, v in sorted(hi8.items())} }")


def level():
    """Lemma 9, one level with many differences: exact counts for all levels allowed by the proof"""
    rng = random.Random(11)
    worst, cnt = 1e9, 0
    for _ in range(300):
        n = rng.choice([9, 11, 13, 14])
        T = rand_tree(n, rng, rng.choice(["cat", "few", "random"]))
        U = T
        for _ in range(rng.choice([1, 2, 5, 30])):
            U = nni(U, rng)
        if splits(T) == splits(U):
            continue
        cT, cU, m = contract(T, U, n)
        pr = cherry_probes(cT, cU, 384)[0]
        t, s = scores(T), scores(U)
        g = min(len(p[0]) for p in pr)
        for k in range(g + 1, n // 2 + 1):
            v = k - 1 - g
            have = max(int(((t == w) & (s != w)).sum()) for w in range(max(0, k - 1 - 3 * g), k))
            need = size(n, v) / (6**g * (2 * g + 1))
            assert have >= need
            worst = min(worst, have / need)
            cnt += 1
    print(f"level: {cnt} cases with common subtrees collapsed, smallest ratio {worst:.1f} (must be >= 1)")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    f = {"algebra": algebra, "satz1": satz1, "steps4": steps4, "forcing": forcing, "chains": chains, "pairs": pairs, "affinity": affinity, "level": level}
    if sys.argv[1] == "probes":
        probes(int(sys.argv[2]))
    else:
        f[sys.argv[1]]()
