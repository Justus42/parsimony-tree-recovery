"""Independent checks for the review of pull request 91 (stark-verschieden/BEWEIS.md).

Usage: python3 pr-091.py [part ...]     parts: pairs lemmas expansions coupling limit limit1024 overlap
(numpy; all parts in a row about two minutes, the parts are independent of each other)
Written without using check_steps.py or examples.py. Lengths come from Sankoff's dynamic program, the
message arriving at a leaf is read off from recolouring that leaf (m_i = -2 D_i t), Fourier sums use
explicit coefficient arrays. A passing check is evidence, not a proof.
"""
import math
import random
import sys
from math import comb

import numpy as np

rng = random.Random(91)
gen = np.random.default_rng(91)


# ---- trees as nested pairs; the root sits on an edge ----------------------------------------------
def rand_tree(labels):
    """random shape by random splits, random labels"""
    if len(labels) == 1:
        return labels[0]
    c = rng.randrange(1, len(labels))
    return (rand_tree(labels[:c]), rand_tree(labels[c:]))


def cat(labels):
    t = labels[0]
    for l in labels[1:]:
        t = (t, l)
    return t


def bal(labels):
    if len(labels) == 1:
        return labels[0]
    h = len(labels) // 2
    return (bal(labels[:h]), bal(labels[h:]))


def shuffled(n):
    p = list(range(n))
    rng.shuffle(p)
    return p


def postorder(tree):
    """nodes as (left, right) indices or (leaf,), children before parents, without recursion"""
    out, stack = [], [(tree, False)]
    res = []
    while stack:
        t, done = stack.pop()
        if not isinstance(t, tuple):
            out.append((t,))
            res.append(len(out) - 1)
        elif done:
            r, l = res.pop(), res.pop()
            out.append((l, r))
            res.append(len(out) - 1)
        else:
            stack += [(t, True), (t[1], False), (t[0], False)]
    return out


def lengths(tree, x):
    """Sankoff; x has shape (n, N) with entries +1/-1"""
    cost = []
    for v in postorder(tree):
        if len(v) == 1:
            cost.append((np.where(x[v[0]] == 1, 0, 99), np.where(x[v[0]] == 1, 99, 0)))
        else:
            (a0, a1), (b0, b1) = cost[v[0]], cost[v[1]]
            a = np.minimum(a0, a1 + 1), np.minimum(a1, a0 + 1)
            b = np.minimum(b0, b1 + 1), np.minimum(b1, b0 + 1)
            cost.append((a[0] + b[0], a[1] + b[1]))
    return np.minimum(*cost[-1]).astype(float)


def beta(d):
    return 2 / 3 + (-1) ** d / (3 * 2**d)


def influence_matrix(tree, n, power=1.0):
    """I_ij from the product formula, i != j; zero diagonal"""
    M = np.zeros((n, n))

    def rec(t, root):
        if not isinstance(t, tuple):
            return {t: 1.0}
        L, R = rec(t[0], False), rec(t[1], False)
        up = 1.0 if root else beta(n - len(L) - len(R)) ** power
        for i, wi in L.items():
            for j, wj in R.items():
                M[i, j] = M[j, i] = wi * wj * up
        bl, br = beta(len(L)) ** power, beta(len(R)) ** power
        out = {i: w * br for i, w in L.items()}
        out.update({j: w * bl for j, w in R.items()})
        return out

    rec(tree, True)
    return M


# ---- 1. all identities and pointwise bounds on small pairs ------------------------------------------
class Cube:
    def __init__(self, n):
        self.n, self.N = n, 1 << n
        self.idx = np.arange(self.N)
        self.x = np.array([1 - 2 * ((self.idx >> i) & 1) for i in range(n)])
        self.size = np.array([bin(a).count("1") for a in range(self.N)])

    def hat(self, f):
        f = np.array(f, dtype=float)
        for i in range(self.n):
            lo, hi = self.idx & ~(1 << i), self.idx | (1 << i)
            f = np.where(self.idx & (1 << i), (f[lo] - f[hi]) / 2, (f[lo] + f[hi]) / 2)
        return f

    def back(self, c):
        for i in range(self.n):
            lo, hi = self.idx & ~(1 << i), self.idx | (1 << i)
            c = np.where(self.idx & (1 << i), c[lo] - c[hi], c[lo] + c[hi])
        return c

    def D(self, f, i):
        return (f[self.idx & ~(1 << i)] - f[self.idx | (1 << i)]) / 2

    def A(self, f, i):
        return (f[self.idx & ~(1 << i)] + f[self.idx | (1 << i)]) / 2

    def smooth(self, f):
        """int_0^1 T_r f dr"""
        return self.back(self.hat(f) / (self.size + 1))

    def int_prod(self, f, g):
        """int_0^1 E[f T_r g] dr"""
        return float((self.hat(f) * self.hat(g) / (self.size + 1)).sum())


def small_pairs():
    worst = dict(xi=0, dY=0, var=0, hV=0, EV=0, second=0, cov=0, tripod=0)
    pstar = 0
    for trial in range(16):
        n = 5 + trial % 4
        Q = Cube(n)
        make = [rand_tree, cat, bal][trial % 3]
        Tt, St = make(shuffled(n)), rand_tree(shuffled(n))
        t, s = lengths(Tt, Q.x), lengths(St, Q.x)
        assert np.allclose(np.sort(t), np.sort(s))
        W = s - t
        if not W.any():
            continue
        mT = np.array([-2 * Q.D(t, i) for i in range(n)])
        mS = np.array([-2 * Q.D(s, i) for i in range(n)])
        assert set(np.unique(mT)) <= {-1, 0, 1}
        IT, IS = influence_matrix(Tt, n), influence_matrix(St, n)
        for i in range(n):
            for j in range(n):
                if i != j:
                    for m, I in ((mT, IT), (mS, IS)):
                        d = Q.D(m[i], j)
                        assert d.min() >= 0 and abs(d.mean() - I[i, j]) < 1e-12
                    for l in range(n):
                        if l not in (i, j):
                            worst["tripod"] = max(worst["tripod"], IT[i, l] * IT[j, l] / (2 * IT[i, j]))

        # operator U written out from its definition, term by term
        f = np.array([(Q.x[i] == mT[i]) * Q.x[i] for i in range(n)], dtype=float)

        def U_terms(g):
            return np.array([f[i] * Q.smooth(Q.D(g, i)) for i in range(n)])

        xi = U_terms(W)
        X = xi.sum(0)
        Y = U_terms(X).sum(0)
        for z in (0.7 + 0.4j, -1.3, 0.2j):
            assert abs(np.mean(W * z**t) - (1 - z) * np.mean(X * z**t)) < 1e-9
            assert abs(np.mean((X - X.mean()) * z**t) - (1 - z) * np.mean(Y * z**t)) < 1e-9
        A1, A2, EW2 = X.mean(), Y.mean(), np.mean(W**2)
        assert abs(A1 - EW2 / 2) < 1e-10
        # H from its definition: (1-z) H = sum z^t W
        delta = np.array([W[t == j].sum() for j in range(n)])
        H = np.cumsum(delta)
        cen = (np.arange(n) * H).sum() / H.sum()
        e = cen - (n - 5) / 3
        assert abs(A2 - A1 * (t.mean() - cen)) < 1e-9
        tau, sig = t - t.mean(), s - s.mean()
        assert abs(e - 17 / 18 - np.mean(tau**2 * (tau - sig)) / EW2) <= 2.0**-n
        # P* on this pair, exact integers, a <= 30
        poly = [int(round(v)) for v in delta]
        for a in range(31):
            for k in range(1, (n + 2 * a - 3) // 3 + 1):
                c = poly[k] if k < len(poly) else 0
                assert c > 0, (n, a, k)
                pstar += 1
            poly = [(poly[i] if i < len(poly) else 0) + 2 * (poly[i - 1] if i else 0) for i in range(len(poly) + 1)]

        # Lemma 4: E|D_j xi_i| <= 2 I_ij, E|D_l Y_ij| <= C (I_jl + I_il), variance bound
        Ib = IT + IS + 2 * np.eye(n)
        Yij = np.array([[f[j] * Q.smooth(Q.D(xi[i], j)) for j in range(n)] for i in range(n)])
        assert np.allclose(Yij.sum((0, 1)), Y)
        assert np.abs(xi).max() <= 1 + 1e-12 and np.abs(Yij).max() <= 1 + 1e-12
        E1 = np.zeros((n, n, n))
        for i in range(n):
            for j in range(n):
                worst["xi"] = max(worst["xi"], np.abs(Q.D(xi[i], j)).mean() / (2 * Ib[i, j]))
                for l in range(n):
                    E1[i, j, l] = np.abs(Q.D(Yij[i, j], l)).mean()
                    worst["dY"] = max(worst["dY"], E1[i, j, l] / (Ib[j, l] + Ib[i, l]))
        for thr in (0.05, 0.15, 0.3):
            near = (IT >= thr) | (IS >= thr) | np.eye(n, dtype=bool)
            Z = Yij[near].sum(0)
            E = E1[near]
            bound = sum(np.minimum.outer(E[:, l], E[:, l]).sum() for l in range(n))
            worst["var"] = max(worst["var"], Z.var() / bound)

        # Lemma 6: formula (8) and every single estimate used after it
        q = np.minimum(IT, IS).sum() / n
        worst["cov"] = max(worst["cov"], abs(np.mean(tau * sig)) / (q * n / 4))
        MS = np.array([Q.smooth(mS[i]) for i in range(n)])
        total = 0.0
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                h, V0, mij = Q.D(MS[i], j), Q.A(mT[i], j), Q.A(mT[j], i)
                g0, k0 = Q.A(MS[i], j), Q.D(mT[i], j)
                for F in (h, V0, mij, g0, k0):  # independence of x_i and x_j
                    assert np.abs(Q.D(F, i)).max() < 1e-12 and np.abs(Q.D(F, j)).max() < 1e-12
                first, second = Q.int_prod(h * V0, mij), Q.int_prod(g0 * k0, mij)
                total += first + second
                EV = Q.int_prod(V0, mij)
                others = [l for l in range(n) if l not in (i, j)]
                b1 = sum(min(IS[i, l], IT[i, l] + IT[j, l]) for l in others)
                b2 = sum(min(IT[i, l], IT[j, l]) for l in others)
                worst["hV"] = max(worst["hV"], abs(first - h.mean() * EV) / b1)
                worst["EV"] = max(worst["EV"], abs(EV) / b2)
                worst["second"] = max(worst["second"], abs(second) / b1)
        assert abs(-total / 4 - np.mean(tau**2 * sig)) < 1e-9
    print("1. identities (2), (3), (7), (8) on 16 pairs, 5 to 8 leaves: ok; P* coefficients positive:", pstar)
    print("   largest quotient (left side / bound), must be <= 1, for dY <= the constant C = 2:")
    print("   " + "  ".join(f"{k} {v:.3f}" for k, v in worst.items()))
    assert all(v <= 1 + 1e-9 for k, v in worst.items() if k != "dY") and worst["dY"] <= 2


# ---- 2. Lemma 1 and Lemma 2 --------------------------------------------------------------------------
def lemma1():
    big = max(((beta(a) ** 1.9 + beta(b) ** 1.9), a, b) for a in range(3, 80) for b in range(3, 80))
    small = beta(2) ** 0.95
    # the inequality (0.77 G + 1)^2 <= 0.99 G^2 + C holds with finite C because 0.77^2 < 0.99
    print(f"2. Lemma 1: largest b1^2+b2^2 for sizes >= 3: {big[0]:.4f} at {big[1:]}, b(2) = {small:.4f}")
    for name, make in (("caterpillar", cat), ("balanced", bal), ("random", rand_tree)):
        row = []
        for n in (100, 1000, 10000, 100000):
            G, c, tot = [], [], 0.0
            for v in postorder(make(shuffled(n))):
                if len(v) == 1:
                    G.append(1.0); c.append(1)
                else:
                    l, r = v
                    m = c[l] + c[r]
                    up = beta(n - m) ** 0.95 if n > m else 1.0
                    tot += 2 * G[l] * G[r] * up
                    G.append(beta(c[r]) ** 0.95 * G[l] + beta(c[l]) ** 0.95 * G[r]); c.append(m)
            row.append(tot / n)
        print(f"   sum I^0.95 / n, {name}: " + " ".join(f"{v:.2f}" for v in row))


def lemma2():
    L = 1500
    b = np.array([0.0] + [beta(d) for d in range(1, L + 1)])
    M = np.zeros(L + 1); M[1] = 1
    for m in range(2, L + 1):
        a = np.arange(1, m // 2 + 1)
        M[m] = (b[m - a] * M[a] + b[a] * M[m - a]).max()
    q = M[2:] / np.arange(2, L + 1) ** 0.47
    assert q.max() <= 1
    print(f"   Lemma 2: max over all shapes of M_1/L^0.47, L = 2..{L}: {q.max():.3f}; induction constants "
          f"{11/16*2**.53:.4f} < 1, {.75*2**.06:.4f} < 0.79")
    # moments of Q_l by simulation: flip leaf l, count leaves whose incoming message changes
    for name, make in (("balanced", bal), ("caterpillar", cat), ("random", rand_tree)):
        out = []
        for n in (64, 512, 4096):
            nodes = postorder((0, make(list(range(1, n)))))
            N = 3000
            x = gen.choice(np.array([-1, 1], dtype=np.int8), size=(n, N))
            up = []
            for v in nodes:
                up.append(x[v[0]] if len(v) == 1 else np.sign(up[v[0]] + up[v[1]]))
            root = len(nodes) - 1
            leaf0, rest = nodes[root]
            Qn = np.zeros(N)
            down = {rest: (np.ones(N, np.int8), -np.ones(N, np.int8))}
            for v in range(root - 1, -1, -1):
                if v not in down:
                    continue
                p, m = down.pop(v)
                if len(nodes[v]) == 1:
                    Qn += p != m
                    continue
                l, r = nodes[v]
                down[l] = np.sign(p + up[r]), np.sign(m + up[r])
                down[r] = np.sign(p + up[l]), np.sign(m + up[l])
            out.append("/".join(f"{np.mean(Qn**r)**(1/r)/n**.47:.2f}" for r in (2, 4, 8)))
        print(f"   |Q_l|_r / n^0.47 (r = 2/4/8), {name}, n = 64, 512, 4096: " + "  ".join(out))


# ---- 3. expansions in 4.1 and 4.2, exact integers ------------------------------------------------------
def size(n, k):
    return 2**k * (comb(n - 1 - k, k) + comb(n - k, k)) if 0 <= k <= n // 2 else 0


def frac(a, b):
    """a/b for big integers as float"""
    return a / b if a == 0 else (1 if a > 0 else -1) * math.exp(math.log(abs(a)) - math.log(b))


def expansions():
    for n in (300, 3000, 30000):
        w = [0, 0]
        ks = range(n // 3 - int(n**0.48), n // 3)
        for k in ks:
            d = n / 3 - k
            a, b, c = size(n, k), size(n, k - 1), size(n, k - 2)
            w[0] = max(w[0], abs(frac(a - b, a) - 13.5 / n * (d + 4 / 9)) * n * n / d**2)
            w[1] = max(w[1], abs(frac(a - 2 * b + c, a) + 13.5 / n) * n * n / d**2)
        print(f"3. (5): |error| n^2/d^2 for n = {n}, 1 <= d <= n^0.48: {w[0]:.0f}, {w[1]:.0f}")
    # a >= 1: coefficient of A1(1-z)phi_a + A2(1-z)^2 phi_a against (2 pi)^(-1/2) V^(-3/2) A1 (sigma/3 + e)
    for n in (60, 240, 960):
        P = [size(n, k) for k in range(n // 2 + 1)]
        w = 0
        for a in (1, 2, 3, n // 2, n, 4 * n, 20 * n):
            for a_ in (a, a + 1, a + 2):
                sg = (n + 2 * a_) % 3
                if sg > 1:
                    continue
                k = (n + 2 * a_ - 3 - sg) // 3
                pk = [sum(P[i] * comb(a_, j - i) * 2 ** (j - i) for i in range(max(0, j - a_), min(j, n // 2) + 1))
                      for j in (k, k - 1, k - 2)]
                tot = 2**n * 3**a_
                g1, g2 = frac(pk[0] - pk[1], tot), frac(pk[0] - 2 * pk[1] + pk[2], tot)
                V = 2 * (n + 3 * a_) / 27
                for e in (0.05, 0.5, 5):
                    lhs = (g1 + (13 / 9 - e) * g2) * math.sqrt(2 * math.pi) * V**1.5
                    w = max(w, abs(lhs - sg / 3 - e) / (1 + e) * math.sqrt(n + 3 * a_))
        print(f"   a >= 1, sigma in {{0,1}}, a up to 20n, n = {n}: |error| sqrt(n+3a)/(1+|e|) <= {w:.2f}")
    # 4.2: tilted weight at t = k, and 1 - z_k against d/n
    for n in (1000, 10000):
        lo = hi = None
        mass = 1
        for K in (0.2, 0.5, 1, 1.5, 2):
            k = int(n / 3 - K * math.sqrt(n * math.log(n)))
            d = n / 3 - k
            lk = [math.log(size(n, j)) for j in range(max(0, k - 600 * n // 1000 // 2), min(n // 2, k + 300 * n // 1000))] if n <= 1000 else None
            zk = frac(size(n, k), size(n, k + 1))
            r = (1 - zk) * n / d
            lo, hi = min(lo or r, r), max(hi or r, r)
            if lk:
                j0 = max(0, k - 300)
                e = [v + (j0 + i) * math.log(zk) for i, v in enumerate(lk)]
                top = math.log(size(n, k)) + k * math.log(zk)
                mass = min(mass, math.sqrt(n) / sum(math.exp(v - top) for v in e))
        print(f"   n = {n}: (1-z_k) n/d in [{lo:.1f}, {hi:.1f}]" + (f", sqrt(n) mu(t=k) >= {mass:.2f}" if n <= 1000 else ""))


# ---- 4. Lemma 5: coupling recursion -------------------------------------------------------------------
def lemma5():
    """Upper bound for the coupling distance a against *: couple aa-ab, a*-**, *a-ba (or the mirror image),
    the unmatched mass costs 2(L1+L2)."""
    n = 20000
    for rho in (1.0, 0.97, 0.9):
        X, Yv = [0, 1.0], [0, 0.0]
        for m in range(2, n + 1):
            x, y = X[-1] + Yv[-1], 2 * rho * X[-1]
            X.append(x); Yv.append(y)
            if x > 1e100:
                break
        lim = (math.sqrt(1 + 8 * rho) - 1) / 2
        r = lambda d: Yv[d] / X[d] if d < len(X) else lim
        row = []
        for name, make in (("balanced", bal), ("caterpillar", cat), ("random", rand_tree)):
            lam, c, tot = [], [], 0.0
            for v in postorder(make(shuffled(n))):
                if len(v) == 1:
                    lam.append(1.0); c.append(1); tot += 1
                    continue
                best = None
                for l, rr in (v, v[::-1]):
                    L1, L2, r1, r2 = lam[l], lam[rr], r(c[l]), r(c[rr])
                    p = np.array([1, r2, r1]) / (1 + r1 + r2)
                    q = np.array([rho, r1 * r2, rho]) / (2 * rho + r1 * r2)
                    m = np.minimum(p, q)
                    val = m[0] * 2 * L2 + (m[1] + m[2]) * L1 + (1 - m.sum()) * 2 * (L1 + L2)
                    best = val if best is None else min(best, val)
                lam.append(min(best, c[v[0]] + c[v[1]])); c.append(c[v[0]] + c[v[1]])
                tot += lam[-1] ** 2
            row.append(f"{name} {tot/n:.2f}")
        print(f"4. Lemma 5, n = {n}, rho = {rho}: sum Lambda^2 / n: " + ", ".join(row))


def lemma5_exact():
    """exact distance between the leaf laws given message a and given *, and exact exponential moments"""
    worst = 0
    for trial in range(12):
        n = 8 + trial % 3
        Q = Cube(n)
        t, s = lengths(rand_tree(shuffled(n)), Q.x), lengths(rand_tree(shuffled(n)), Q.x)
        for rho in (0.7, 0.9, 1.0):
            w = rho**t / (rho**t).sum()
            for f in (s - t, s, t, s + t):
                f = f - (w * f).sum()
                for lam in (-2, -1, -0.5, -0.1, 0.1, 0.5, 1, 2):
                    worst = max(worst, math.log((w * np.exp(lam * f)).sum()) / (lam * lam * n))
    print(f"   exponential moment: ln E exp(lam(f-Ef)) / (lam^2 n) <= {worst:.3f} (f = s, t, s-t, s+t; 8 to 10 leaves)")


# ---- 5. limit of the excess, large trees ----------------------------------------------------------------
def fitch(nodes, x):
    u, t = [], np.zeros(x.shape[1], np.int32)
    for v in nodes:
        if len(v) == 1:
            u.append(x[v[0]])
        else:
            a, b = u[v[0]], u[v[1]]
            t += a * b == -1
            u.append(np.sign(a + b))
            u[v[0]] = u[v[1]] = None
    return t


def excess(n, Tt, St, rounds, batch=20000):
    a, b = postorder(Tt), postorder(St)
    mu = n / 3 - 2 / 9  # up to O(2^-n)
    m3, m2, mc, m21 = [], [], [], []
    for _ in range(rounds):
        x = gen.integers(0, 2, size=(n, batch), dtype=np.int8) * 2 - 1
        ta, si = fitch(a, x) - mu, fitch(b, x) - mu
        m3.append(np.mean(ta**2 * (ta - si))); m2.append(np.mean((ta - si) ** 2))
        mc.append(np.mean(ta * si) / n); m21.append(np.mean(ta**2 * si) / n)
    e = 17 / 18 + np.mean(m3) / np.mean(m2)
    err = np.std(m3) / math.sqrt(rounds) / np.mean(m2)
    return e, err, np.mean(m2) / n, np.mean(mc), np.mean(m21), np.std(m21) / math.sqrt(rounds)


def limit(sizes=(8, 16)):
    for r in sizes:
        n = r * r
        row, col = cat(list(range(n))), cat([i * r + j for j in range(r) for i in range(r)])
        for name, S in (("rows/columns", col), ("rows/random", rand_tree(shuffled(n)))):
            q = np.minimum(influence_matrix_iter(row, n), influence_matrix_iter(S, n)).sum() / n
            e, err, w2, c, c21, e21 = excess(n, row, S, 60)
            print(f"5. n = {n:4d} {name:12s} q = {q:.4f}  e = {e:.3f} +- {err:.3f} (7/9 = 0.778)  E W^2/n = {w2:.4f} (4/27 = 0.1481)"
                  f"  E[tau sigma]/n = {c:.4f}  E[tau^2 sigma]/n = {c21:.4f} +- {e21:.4f}")


def influence_matrix_iter(tree, n):
    """same as influence_matrix, without recursion, for large n"""
    M = np.zeros((n, n)); store = []
    nodes = postorder(tree)
    for v in nodes:
        if len(v) == 1:
            store.append((np.array([v[0]]), np.array([1.0])))
            continue
        (li, lw), (ri, rw) = store[v[0]], store[v[1]]
        m = len(li) + len(ri)
        up = beta(n - m) if m < n else 1.0
        B = np.outer(lw, rw) * up
        M[np.ix_(li, ri)] = B; M[np.ix_(ri, li)] = B.T
        store.append((np.concatenate([li, ri]), np.concatenate([lw * beta(len(ri)), rw * beta(len(li))])))
        store[v[0]] = store[v[1]] = None
    return M


# ---- 6. step (d) of section 5, and section 6 ---------------------------------------------------------------
def overlap():
    worst = 9
    for trial in range(3000):
        d = rng.randrange(2, 60)
        make = [rand_tree, cat, bal][trial % 3]
        depth, good = [], 0
        for v in postorder(make(list(range(d)))):
            if len(v) == 1:
                depth.append(0)
            else:
                l, r = depth[v[0]], depth[v[1]]
                good += max(l, r) <= 2
                depth.append(1 + min(l, r))
        worst = min(worst, good / d)
    assert worst >= 3 / 8
    print(f"6. (d): inner nodes with a leaf at most 3 levels below through each child, per leaf: >= {worst:.3f} (3/8 needed)")
    for name, make in (("caterpillar", cat), ("balanced", bal), ("random", rand_tree)):
        row = []
        for n in (64, 256, 1024, 2048):
            IT, IS = influence_matrix_iter(make(shuffled(n)), n), influence_matrix_iter(make(shuffled(n)), n)
            row.append(np.minimum(IT, IS).sum() / n)
        print(f"   overlap q of two trees with independent labels, {name}, n = 64, 256, 1024, 2048: "
              + " ".join(f"{v:.3f}" for v in row))


PARTS = {"pairs": [small_pairs], "lemmas": [lemma1, lemma2], "expansions": [expansions],
         "coupling": [lemma5, lemma5_exact], "limit": [limit], "limit1024": [lambda: limit((32,))], "overlap": [overlap]}

if __name__ == "__main__":
    for part in sys.argv[1:] or PARTS:
        for f in PARTS[part]:
            f()
