"""Tests of the steps of BEWEIS.md on concrete pairs of trees. Evidence, not proof.   python3 check_steps.py"""
import math
import os
import random
import sys
from fractions import Fraction as Fr
from itertools import product

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE] + [os.path.join(HERE, "..", d) for d in ("lemma-h", "nachbarweg")]
from blocklib import XY, splits  # noqa: E402
from search_edge import cost, random_tree  # noqa: E402
from search_zeros import h_poly  # noqa: E402


def join(p, q):
    return p or q if not (p and q) or p == q else ""


def opposite(p, q):
    return int({p, q} == {"a", "b"})


def padd(p, q, shift=0, factor=1):
    r = list(p) + [0] * max(0, len(q) + shift - len(p))
    for i, v in enumerate(q):
        r[i + shift] += factor * v
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        for j, w in enumerate(q):
            r[i + j] += v * w
    return r


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def constants():
    """lambda(e^u) = (1 + sqrt(1+8e^u))/2 at u = 0: first three derivatives of log lambda are 1/3, 2/27, -2/81."""
    s0 = Fr(3)
    s1 = 4 / s0
    s2 = s1 - s1 ** 2 / s0
    s3 = s2 - 2 * s1 * s2 / s0 + s1 ** 3 / s0 ** 2
    l0, l1, l2, l3 = (1 + s0) / 2, s1 / 2, s2 / 2, s3 / 2
    k1, k2, k3 = l1 / l0, l2 / l0 - (l1 / l0) ** 2, l3 / l0 - 3 * l1 * l2 / l0 ** 2 + 2 * (l1 / l0) ** 3
    assert (k1, k2, k3) == (Fr(1, 3), Fr(2, 27), Fr(-2, 81))
    print("constants at z = 1: mean n/3, variance 2n/27, third cumulant -2n/81, so k3/(2 k2) = -1/6")


def weights_g(u):
    """polynomial G_u as dict exponent -> coefficient (exponents may be negative)"""
    return {i: u - 1 - i for i in range(u - 1)} if u >= 0 else {u + i: i + 1 for i in range(-u)}


def test_g():
    """(z^u - 1 - u(z-1)) = (z-1)^2 G_u, and for real z in [1/2, 2]: G_u >= 1 (u >= 2), G_u >= 1/2 and G_u >= |z^u - 1|/|z - 1| (u < 0)."""
    for u in range(-12, 13):
        g = weights_g(u)
        for z in (Fr(1, 2), Fr(9, 10), Fr(11, 10), Fr(2)):
            G = sum(c * z ** e for e, c in g.items())
            assert G * (z - 1) ** 2 == z ** u - 1 - u * (z - 1)
            assert u in (0, 1) or G >= (1 if u >= 2 else Fr(1, 2))
            assert u >= 0 or G >= abs(z ** u - 1) / abs(z - 1)
    print("weights G_u: identity and lower bounds for |u| <= 12")


def scan(m, msgs):
    c = 0
    for r in msgs:
        c += opposite(m, r)
        m = join(m, r)
    return m, c


def test_runs(rng):
    """A chain whose hanging messages contain an equal pair at places 2p-1, 2p: K(p, q) = left(p) + const + right(q)."""
    for _ in range(3000):
        ell = rng.randrange(2, 9)
        r = [rng.choice(["a", "b", ""]) for _ in range(ell)]
        K = {}
        for p, q in product(["a", "b", ""], repeat=2):
            m, c = scan(p, r)
            K[p, q] = c + opposite(m, q)
        assert all(0 <= K[p, q] - K["", ""] <= 2 for p, q in K)
        if any(r[2 * i] and r[2 * i] == r[2 * i + 1] for i in range(ell // 2)):
            assert all(K[p, q] + K["", ""] == K[p, ""] + K["", q] for p, q in K)
    # sums over a chain of blocks, started with the message a
    for _ in range(200):
        sizes = [rng.randrange(1, 7) for _ in range(rng.randrange(1, 7))]
        u = {"a": [1], "b": [], "": []}
        d = [1]
        for s in sizes:
            X, Y = (trim(p) for p in XY(s))
            new = {"a": [], "b": [], "": []}
            for m, r in product(["a", "b", ""], repeat=2):
                P = pmul(u[m], Y if r == "" else X) if u[m] and (r or Y) else []
                new[join(m, r)] = padd(new[join(m, r)], P, opposite(m, r))
            u = new
            d = pmul(d, padd(X, Y))
        assert trim(padd(u["a"], u["b"])) == trim(XY(sum(sizes) + 1)[0])
        assert trim(padd(u["a"], u["b"], 0, -1)) == trim(d)
    print("chains: additive cost after an equal pair (3000 cases); free sums are X_{M+1} and prod (X+Y) (200 cases)")


def roots_lm(z):
    d = np.sqrt(1 + 8 * complex(z))
    return (1 + d) / 2, (1 - d) / 2


def weights(size, z):
    """X_size and Y_size divided by lambda^size"""
    la, mu = roots_lm(z)
    x = lambda j: (la ** j - mu ** j) / (la - mu)
    return x(size) / la ** size, (x(size + 1) - x(size)) / la ** size


def test_transfer(rng):
    """Common eigenvector (1, 1, lambda - 1), and sums over the types of a run, for complex z, stay bounded in the length of the run."""
    msgs = ["a", "b", ""]
    for _ in range(200):
        z, s = rng.uniform(.125, 1.1), rng.randrange(1, 9)
        la = roots_lm(z)[0]
        v = {"a": 1, "b": 1, "": la - 1}
        x, y = weights(s, z)
        new = dict.fromkeys(msgs, 0)
        for m, r in product(msgs, repeat=2):
            new[join(m, r)] += v[m] * z ** opposite(m, r) * (x if r else y)
        assert max(abs(new[m] - v[m]) for m in msgs) < 1e-12
    worst = {}
    for _ in range(40):
        z = rng.choice([.25, .5, 1.]) + .1 * np.exp(1j * rng.uniform(0, math.pi))
        small = rng.choice([[1], [1, 2], [2, 3, 7], [1, 30]])
        # state: messages and extra costs for the three incoming messages, relative to the incoming message *
        table = {(("a", 0), ("b", 0), ("", 0)): 1 + 0j}
        for ell in range(1, 61):
            x, y = weights(rng.choice(small), z)
            new = {}
            for state, val in table.items():
                for r in msgs:
                    base = opposite(state[2][0], r)
                    key = tuple((join(m, r), c + opposite(m, r) - base) for m, c in state)
                    new[key] = new.get(key, 0) + val * (x if r else y) * z ** base
            table = new
            if ell in (5, 20, 60):
                worst[ell] = max(worst.get(ell, 0), max(abs(v) for v in table.values()))
    print("runs: eigenvector (200 cases); largest |type sum| / |lambda|^M at distance 0.1 from the segment:",
          ", ".join("%d blocks %.3f" % kv for kv in sorted(worst.items())))


def test_ratio(rng):
    """R = H / P_n: smallest R(rho) and largest |R(z)| / R(rho) for |z - rho| = 0.2"""
    low, high = 9, 0
    for m in (4, 5, 6, 7):
        st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
        for _ in range(25):
            T, S = random_tree(m, rng), random_tree(m, rng)
            if splits(T, m) == splits(S, m):
                continue
            z = [rng.choice([1, 2, 3, 6]) for _ in range(m)]
            n = sum(z)
            h = [float(v) for v in h_poly(T, S, z, st)]
            P = [float(v) for v in padd(XY(n)[0], XY(n + 1)[0])]
            R = lambda w: np.polyval(h[::-1], w) / np.polyval(P[::-1], w)
            for rho in (.25, .5, .75, 1.):
                low = min(low, R(rho))
                high = max(high, max(abs(R(rho + .2 * np.exp(1j * a))) for a in np.linspace(0, math.pi, 13)) / R(rho))
    print("ratio R: smallest value %.4f, largest |R(z)|/R(rho) at |z - rho| = 0.2: %.3f" % (low, high))


def pair(m, rng, n, small):
    while True:
        T, S = random_tree(m, rng), random_tree(m, rng)
        if splits(T, m) != splits(S, m):
            z = [rng.choice(small) for _ in range(m)]
            rest = n - sum(z)
            for i in rng.sample(range(m), 2):
                z[i] += rest // 2
            z[0] += n - sum(z)
            return T, S, z


def test_local(rng):
    """h_k rho^k - h_{k-1} rho^(k-1) = H(rho) (y - k3/(2 k2) + o(1)) / (sqrt(2 pi) k2^(3/2)), y = mean - k + 1/2."""
    lam = lambda r: (1 + math.sqrt(1 + 8 * r)) / 2

    def cumulants(r, e=1e-3):
        f = lambda u: math.log(lam(r * math.exp(u)))
        return ((f(e) - 2 * f(0) + f(-e)) / e ** 2, (f(2 * e) - 2 * f(e) + 2 * f(-e) - f(-2 * e)) / (2 * e ** 3))
    for m, small in ((4, [2]), (6, [1, 2, 3])):
        st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
        for rho in (Fr(1), Fr(4, 5)):
            c2, c3 = cumulants(float(rho))
            line = []
            for n in (30, 60, 120, 240):
                worst = 0
                for _ in range(6):
                    T, S, z = pair(m, rng, n, small)
                    h = [v * rho ** j for j, v in enumerate(h_poly(T, S, z, st))]
                    H = sum(h)
                    mean = float(sum(j * v for j, v in enumerate(h)) / H)
                    for k in range(math.ceil(mean) - 2, math.ceil(mean) + 3):
                        left = float((h[k] - h[k - 1]) / H) * math.sqrt(2 * math.pi) * (c2 * n) ** 1.5
                        worst = max(worst, abs(left - (mean - k + .5 - c3 / (2 * c2))))
                line.append("n=%d %.3f" % (n, worst))
            print("local formula, %d blocks, rho = %s: largest error for |y| <= 3:" % (m, rho), ", ".join(line))


def test_tail(rng):
    """|H(rho e^{i theta})| <= H(rho) exp(-c n theta^2) + ...: smallest c seen"""
    best = 9
    for m in (4, 5, 6, 7):
        st = np.indices((3,) * m).reshape(m, -1).T.astype(np.int8)
        for _ in range(12):
            T, S = random_tree(m, rng), random_tree(m, rng)
            if splits(T, m) == splits(S, m):
                continue
            z = [rng.choice([2, 3, 5, 6]) for _ in range(m)]
            h = np.array([float(v) for v in h_poly(T, S, z, st)])
            for rho in (.5, 1.):
                for th in np.linspace(.2, math.pi, 30):
                    v = abs((h * (rho * np.exp(1j * th)) ** np.arange(len(h))).sum()) / (h * rho ** np.arange(len(h))).sum()
                    best = min(best, -math.log(max(v, 1e-14)) / (sum(z) * th ** 2))
    print("tail: |H(rho e^{i theta})| <= H(rho) exp(-c n theta^2) with c = %.4f in all cases tried" % best)


def main():
    rng = random.Random(7)
    constants()
    test_g()
    test_runs(rng)
    test_transfer(rng)
    test_ratio(rng)
    test_tail(rng)
    test_local(rng)


if __name__ == "__main__":
    main()
