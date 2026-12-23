"""Checks of single steps of BEWEIS.md on small trees (all 2^n characters) and on size tables.

Usage: python3 check_steps.py        (about one minute)
A passing check is evidence, not a proof.
"""
import itertools, random, sys
from fractions import Fraction as Fr
import numpy as np

rng = random.Random(7)


# ---------- trees ----------------------------------------------------------
# An unrooted binary tree is a dict vertex -> list of neighbours; leaves are 0..n-1.
def random_tree(n, r=rng):
    adj = {0: [1], 1: [0]}
    order = list(range(n))
    r.shuffle(order)
    adj = {order[0]: [order[1]], order[1]: [order[0]]}
    nxt = n
    for leaf in order[2:]:
        edges = [(u, v) for u in adj for v in adj[u] if u < v]
        u, v = r.choice(edges)
        w, nxt = nxt, nxt + 1
        adj[u][adj[u].index(v)] = w
        adj[v][adj[v].index(u)] = w
        adj[w] = [u, v, leaf]
        adj[leaf] = [w]
    return adj


def caterpillar(order):
    n = len(order)
    adj = {order[0]: [n], order[1]: [n], n: [order[0], order[1]]}
    for i in range(2, n - 1):
        w = n + i - 1
        adj[w - 1].append(w)
        adj[w] = [w - 1, order[i]]
        adj[order[i]] = [w]
    last = order[n - 1]
    adj[2 * n - 3].append(last)
    adj[last] = [2 * n - 3]
    return adj


def balanced(order):
    n = len(order)
    adj, nxt = {}, [n]

    def build(part):
        if len(part) == 1:
            adj[part[0]] = []
            return part[0]
        a, b = build(part[: len(part) // 2]), build(part[len(part) // 2 :])
        w, nxt[0] = nxt[0], nxt[0] + 1
        adj[w] = [a, b]
        adj[a].append(w)
        adj[b].append(w)
        return w

    a, b = build(order[: n // 2]), build(order[n // 2 :])
    adj[a].append(b)
    adj[b].append(a)
    return adj


def path(adj, i, j):
    stack, seen = [(i, [i])], {i}
    while stack:
        v, p = stack.pop()
        if v == j:
            return p
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append((w, p + [w]))


def side_size(adj, n, v, w):
    """number of leaves behind the directed edge v -> w"""
    if w < n:
        return 1
    return sum(side_size(adj, n, w, u) for u in adj[w] if u != v)


# ---------- messages for all characters at once ----------------------------
class Tree:
    """messages u in {1,-1,0}; m[i] = message arriving at leaf i; t = length."""

    def __init__(self, adj, n):
        self.adj, self.n = adj, n
        self.N = 1 << n
        idx = np.arange(self.N)
        self.x = np.array([1 - 2 * ((idx >> i) & 1) for i in range(n)], dtype=np.int8)
        self.memo = {}
        self.m = np.array([self.msg(i, adj[i][0])[0] for i in range(n)])
        u, c = self.msg(0, adj[0][0])
        self.t = c + (u * self.x[0] == -1)

    def msg(self, v, w):
        """message sent from w towards v, and the cost behind the edge"""
        if (v, w) in self.memo:
            return self.memo[(v, w)]
        if w < self.n:
            r = (self.x[w], np.zeros(self.N, dtype=np.int16))
        else:
            (a, ca), (b, cb) = [self.msg(w, u) for u in self.adj[w] if u != v]
            conflict = a * b == -1
            r = (np.where(conflict, 0, np.sign(a + b)).astype(np.int8), ca + cb + conflict)
        self.memo[(v, w)] = r
        return r


def beta(d):
    return Fr(2, 3) + Fr((-1) ** d, 3 * 2**d)


def influence(adj, n, i, j):
    p, r = path(adj, i, j), Fr(1)
    for k in range(1, len(p) - 1):
        side = [u for u in adj[p[k]] if u not in (p[k - 1], p[k + 1])][0]
        r *= beta(side_size(adj, n, p[k], side))
    return r


# ---------- Fourier side ---------------------------------------------------
def wht(f):
    f, h = np.array(f, dtype=float), 1
    while h < len(f):
        f = f.reshape(-1, 2, h)
        f = np.stack([f[:, 0] + f[:, 1], f[:, 0] - f[:, 1]], axis=1).reshape(-1)
        h *= 2
    return f


def tilde(g, n):
    c = wht(g) / 2**n
    size = np.array([bin(a).count("1") for a in range(2**n)], dtype=float)
    size[0] = np.inf
    return wht(c / size)


def D(g, i, n):
    """(g(x_i=1) - g(x_i=-1))/2; bit i = 0 means x_i = 1"""
    idx = np.arange(2**n)
    return (g[idx & ~(1 << i)] - g[idx | (1 << i)]) / 2


def U(g, T, n):
    gt = tilde(g, n)
    return sum((T.x[i] == T.m[i]) * T.x[i] * D(gt, i, n) for i in range(n))


def close(a, b, what, tol=1e-9):
    a, b = np.asarray(a, dtype=float), np.asarray(b, dtype=float)
    if np.max(np.abs(a - b)) > tol * (1 + np.max(np.abs(b))):
        print("FAILED:", what, a, b)
        sys.exit(1)


def check_identities():
    for trial in range(12):
        n = rng.choice([6, 7, 8, 9])
        A, B = random_tree(n), random_tree(n)
        T, S = Tree(A, n), Tree(B, n)
        t, s = T.t.astype(float), S.t.astype(float)
        W = s - t
        z = np.exp(1j * 0.3) * 0.8
        X = U(W, T, n)
        Y = U(X, T, n)
        # (2): E[(g-Eg) z^t] = (1-z) E[Ug z^t] for g = W and g = X
        for g, h in ((W, X), (X, Y)):
            l, r = np.mean((g - g.mean()) * z**t), (1 - z) * np.mean(h * z**t)
            close([l.real, l.imag], [r.real, r.imag], "identity (2)")
        A1, A2 = X.mean(), Y.mean()
        close(A1, np.mean(W**2) / 2, "A1 = E W^2 / 2")
        H = np.array([-sum((W * (t == j)).sum() * -1 for j in range(k + 1)) for k in range(n)])
        m = (np.arange(n) * H).sum() / H.sum() if H.sum() else None
        if m is not None:
            mu = t.mean()
            close(A2, A1 * (mu - m), "A2 = A1 (mu - m)")
            e = m - (n - 5) / 3
            tau, sig = t - mu, s - mu
            close(e, 17 / 18 + 2 / 9 * (-0.5) ** n + np.mean(tau**2 * (tau - sig)) / np.mean(W**2), "excess")
        # influences: coefficient of x_j in m_i, D_j m_i >= 0
        for i in range(n):
            for j in range(n):
                if i != j:
                    d = D(T.m[i].astype(float), j, n)
                    assert d.min() >= 0
                    close(d.mean(), float(influence(A, n, i, j)), "I_ij")
        # covariance bounds
        I_T = np.array([[0 if i == j else float(influence(A, n, i, j)) for j in range(n)] for i in range(n)])
        I_S = np.array([[0 if i == j else float(influence(B, n, i, j)) for j in range(n)] for i in range(n)])
        q = np.minimum(I_T, I_S).sum() / n
        assert abs(np.mean((t - mu) * (s - mu))) <= q * n / 4 + 1e-9
        # (10): E[sigma tau^2] = 1/2 sum_i E[M_i^S m_i^T tau_i]
        st = tilde(s, n)
        tot = 0
        for i in range(n):
            Mi = -2 * D(st, i, n)
            idx = np.arange(2**n)
            ti = ((t - mu)[idx & ~(1 << i)] + (t - mu)[idx | (1 << i)]) / 2
            tot += np.mean(Mi * T.m[i] * ti) / 2
        close(tot, np.mean((s - mu) * (t - mu) ** 2), "formula for E[sigma tau^2]")
    print("identities on 12 random pairs with 6 to 9 leaves: ok")


def check_ratio():
    """p_k: grad p/p = 27/(2n) (d+4/9) + O(d^2/n^2), grad^2 p/p = -27/(2n) + O(d^2/n^2), k = n/3 - d"""
    from math import comb

    def size(n, k):
        return 2**k * (comb(n - 1 - k, k) + comb(n - k, k))

    worst = [0, 0]
    for n in (300, 3000):
        for k in range(n // 3 - int(n**0.48), n // 3):
            d = Fr(n, 3) - k
            a, b, c = size(n, k), size(n, k - 1), size(n, k - 2)
            g1 = Fr(a - b, a) - Fr(27, 2 * n) * (d + Fr(4, 9))
            g2 = Fr(a - 2 * b + c, a) + Fr(27, 2 * n)
            scale = Fr(n * n) / (1 + d * d)
            worst = [max(worst[0], abs(float(g1 * scale))), max(worst[1], abs(float(g2 * scale)))]
    print("ratio expansions: error times n^2/(1+d^2) at most %.1f and %.1f (n = 300, 3000)" % tuple(worst))


def check_G():
    """Largest possible G over all rooted shapes with L leaves, against L^0.47;
    largest sum of G_v^2 per leaf over all shapes is bounded by a potential argument."""
    best = {1: Fr(1)}
    for L in range(2, 161):
        best[L] = max(beta(L - a) * best[a] + beta(a) * best[L - a] for a in range(1, L // 2 + 1))
        assert float(best[L]) <= L**0.47 + 1e-12, L
    print("G(L) <= L^0.47 for L <= 160, largest quotient for L >= 2: %.4f" % max(float(best[L]) / L**0.47 for L in range(2, 161)))
    kap = 0.05
    b = max(float(beta(d)) for d in range(3, 60)) ** (1 - kap)
    print("sizes >= 3: 2 b^2 with exponent 0.95: %.4f (< 1)" % (2 * b * b))


if __name__ == "__main__":
    check_identities()
    check_ratio()
    check_G()
