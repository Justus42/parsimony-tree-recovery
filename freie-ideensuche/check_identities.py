"""Exact checks of the identities in BERICHT.md, section 2. Integers and fractions only, except (U2).

Run: python3 check_identities.py        (about half a minute)"""
import math
import random
from fractions import Fraction
from math import comb

import numpy as np

from ptools import P, lead, polymul, profile, rand_tree, score, score_sankoff, splits, spr_random


def positive_control():
    # Below the range the conjecture fails: four cherries, n = 8, k = 2 (known from Fischer).
    T = (((0, 1), (2, 3)), ((4, 5), (6, 7)))
    S = (((0, 1), (4, 5)), ((2, 3), (6, 7)))
    assert lead(T, S, 8) == [0, 2, -2, 0, 0]
    rng = random.Random(1)
    for n in (6, 8, 10, 12):
        for _ in range(10):
            T = rand_tree(n, rng)
            assert (score(T, n) == score_sankoff(T, n)).all()
    # Neighbour formula D_k = 2(q_{k-1} - q_{k-2}), q = coefficients of the product of four P's.
    A, B, C, D = (0, (1, 2)), (3, 4), ((5, 6), (7, 8)), (9, 10)
    T, S = ((A, B), (C, D)), ((A, C), (B, D))
    q = polymul(polymul(P(3), P(2)), polymul(P(4), P(2))) + [0] * 6
    d = lead(T, S, 11)
    assert all(d[k] == 2 * (q[k - 1] - (q[k - 2] if k >= 2 else 0)) for k in range(1, 6))
    print("positive control passed: (8,2) has D_2 = -2, Fitch = Sankoff, neighbour formula")


def pairs(rng, sizes=(7, 8, 9, 10, 11), per=12):
    for n in sizes:
        for i in range(per):
            T = rand_tree(n, rng)
            S = rand_tree(n, rng) if i % 2 else spr_random(spr_random(T, rng), rng)
            if splits(T, n) != splits(S, n):
                yield n, T, S


def main():
    positive_control()
    rng = random.Random(2)
    cnt = 0
    for n, T, S in pairs(rng):
        t, s = score(T, n), score(S, n)
        w = s - t
        h = profile(T, S, n)
        d = lead(T, S, n)
        assert h[-1] == 0 and min(h) >= 0                      # Lemma H of the repo
        # (U1) sum f(t)(s-t) = - sum_j (f(j+1) - f(j)) h_j for every f
        f = [rng.randint(-9, 9) for _ in range(n // 2 + 2)]
        lhs = int((np.array(f)[t] * w).sum())
        assert lhs == -sum((f[j + 1] - f[j]) * h[j] for j in range(n // 2 + 1))
        # (U1) for M: Lambda = sum (-3t^2 + (2n-7)t) w = -3 sum (t-c)^2 w = 2 sum (3j-(n-5)) h_j
        lam = int(((-3 * t * t + (2 * n - 7) * t) * w).sum())
        c = Fraction(n, 3) - Fraction(7, 6)
        assert sum((Fraction(int(a)) - c) ** 2 * int(b) for a, b in zip(t, w)) * -3 == lam
        assert 2 * sum((3 * j - (n - 5)) * h[j] for j in range(len(h))) == lam
        w2 = sum(Fraction(int(b)) ** 2 * (int(a) + int(a) + int(b) - 2 * c) for a, b in zip(t, w))
        assert Fraction(3, 2) * (w2 - Fraction(int((w ** 3).sum()), 3)) == lam
        # (U2) Delta(z) = ln(1/z) sum w^2 int_0^1 (1-u) z^(t+uw) du, closed form of the integral
        for z in (0.3, 0.8):
            L = -math.log(z)
            ww = w.astype(float)
            inner = np.where(w == 0, 0.5, (z ** ww - 1 + ww * L) / np.where(w == 0, 1, (ww * L) ** 2))
            rhs = L * float((ww ** 2 * z ** t * inner).sum())
            assert abs(rhs - sum(d[k] * z ** k for k in range(len(d)))) < 1e-7 * (1 << n)
        # (U3) K [z^K](1+2z)^a Delta = [z^(K-1)] (1+2z)^a G, G = (1+2z)H' - (n-5)H, whenever n + 2a = 3K + 3
        g = [(j + 1) * (h[j + 1] if j + 1 < len(h) else 0) - (n - 5 - 2 * j) * h[j] for j in range(len(h))]
        for a in range(0, 9):
            if (n + 2 * a - 3) % 3 == 0:
                K = (n + 2 * a - 3) // 3
                lhs = K * sum(d[i] * comb(a, K - i) * 2 ** (K - i) for i in range(len(d)) if 0 <= K - i <= a)
                rhs = sum(g[j] * comb(a, K - 1 - j) * 2 ** (K - 1 - j) for j in range(len(g)) if 0 <= K - 1 - j <= a)
                assert lhs == rhs
        cnt += 1
    print("identities (U1), (U2), (U3) hold on", cnt, "random pairs with 7 to 11 leaves")

    # (U4) moving the weight tree: sum_x (z^t - z^t') g = z(1-z) (sum over pattern AB|CD - sum over pattern AC|BD) z^tau g
    cnt = 0
    for _ in range(25):
        sizes = [rng.randint(1, 3) for _ in range(4)]
        n = sum(sizes)
        lab = list(range(n))
        rng.shuffle(lab)
        blocks, pos = [], 0
        for m in sizes:
            sub = rand_tree(m + 1, rng)[0] if m >= 2 else 0     # rooted shape on m leaves
            names = lab[pos:pos + m]
            pos += m

            def relabel(t):
                return names[t] if isinstance(t, int) else tuple(relabel(c) for c in t)

            blocks.append(relabel(sub))
        A, B, C, D = blocks
        T, T2 = ((A, B), (C, D)), ((A, C), (B, D))
        t, t2 = score(T, n), score(T2, n)
        g = np.array([rng.randint(-5, 5) for _ in range(1 << n)])
        states, tau = [], np.zeros(1 << n, dtype=np.int64)
        for X in blocks:
            if isinstance(X, int):
                st = np.where(((np.arange(1 << n) >> X) & 1) == 1, 1, -1)
            else:
                sub_score = score(X, n)                         # changes inside the block, written at its root edge
                tau += sub_score
                st = fitch_root_state(X, n)
            states.append(st)
        a, b, c, d = states
        dec = (a != 0) & (b != 0) & (c != 0) & (d != 0)
        p1 = dec & (a == b) & (c == d) & (a != c)
        p2 = dec & (a == c) & (b == d) & (a != b)
        K = n // 2 + 2
        lhs = np.bincount(t, weights=g, minlength=K) - np.bincount(t2, weights=g, minlength=K)
        base = np.bincount(tau[p1], weights=g[p1], minlength=K) - np.bincount(tau[p2], weights=g[p2], minlength=K)
        rhs = np.zeros(K + 2)
        rhs[1:K + 1] += base            # times z
        rhs[2:K + 2] -= base            # times -z^2
        assert np.allclose(lhs, rhs[:K])
        cnt += 1
    print("identity (U4) holds on", cnt, "random four-block trees with arbitrary g")


def fitch_root_state(X, n):
    """+1 / -1 if the Fitch set at the root of the rooted tree X is {1} / {0}, 0 if it is both."""
    from ptools import _cols
    cols = _cols(n)

    def rec(t):
        if isinstance(t, int):
            c = cols[t]
            return 1 - c, c
        a0, a1 = rec(t[0])
        b0, b1 = rec(t[1])
        i0, i1 = a0 & b0, a1 & b1
        emp = 1 - (i0 | i1)
        return i0 | (emp & (a0 | b0)), i1 | (emp & (a1 | b1))

    c0, c1 = rec(X)
    return (c1.astype(np.int64) - c0.astype(np.int64))


def common_cherry_recursion():
    """Section 4: H_n = H' + 2z H° for a common cherry, and g_j(n) = g_j' + 2 g°_{j-1} + (2 h°_j - h'_j)."""
    from ptools import _insert_at, _positions
    rng, cnt = random.Random(3), 0

    def g(h, n):
        return [(j + 1) * h[j + 1] - (n - 5 - 2 * j) * h[j] for j in range(len(h) - 1)]

    for _ in range(40):
        m = rng.randint(6, 10)
        A = rand_tree(m, rng)
        B = spr_random(spr_random(A, rng), rng) if rng.random() < 0.5 else rand_tree(m, rng)
        if splits(A, m) == splits(B, m):
            continue
        pa, pb = rng.choice(_positions(A[0])), rng.choice(_positions(B[0]))
        leaf = [(_insert_at(X[0], p, m), m - 1) for X, p in ((A, pa), (B, pb))]
        cherry = [(_insert_at(X[0], p, (m, m + 1)), m - 1) for X, p in ((A, pa), (B, pb))]
        h0, h1, h2 = (profile(A, B, m) + [0, 0], profile(*leaf, m + 1) + [0, 0], profile(*cherry, m + 2) + [0, 0])
        assert all(h2[j] == h1[j] + 2 * (h0[j - 1] if j else 0) for j in range(len(h0)))
        g0, g1, g2 = g(h0, m), g(h1, m + 1), g(h2, m + 2)
        assert all(g2[j] == g1[j] + 2 * (g0[j - 1] if j else 0) + 2 * h0[j] - h1[j] for j in range(len(g0)))
        cnt += 1
    print("common-cherry recursions for H and G (section 4) hold on", cnt, "pairs")


if __name__ == "__main__":
    main()
    common_cherry_recursion()
