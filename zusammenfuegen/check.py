"""Exact checks for BEWEIS.md.  Usage: python3 check.py [MAX_HALF]   (default 6, about a minute)"""
import random
import sys
from fractions import Fraction as Fr
import numpy as np
from model import (TABLE, NAMES, block, colourings, combine, evaluate, F_functional, join, shape, state, state_from,
                   trees, at_sqrt3)

MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
random.seed(1)
ok = True


def report(name, good):
    global ok
    ok &= bool(good)
    print(("ok   " if good else "FAIL ") + name, flush=True)


# Theorem 1: 3 l(x,T) = n - sum_nodes u_L u_R - u_root^2
def node_sum(tree, col):
    if isinstance(tree, int):
        return 0, col[tree]
    a, u = node_sum(tree[0], col)
    b, v = node_sum(tree[1], col)
    p = u * v
    return a + b + p, np.where(u == v, u, np.where(p == 0, u + v, 0))


good, count = True, 0
for n in range(1, 8):
    for T in trees(tuple(range(n))):
        t, _ = evaluate(T, colourings(n))
        s, u = node_sum(T, colourings(n))
        good &= bool((3 * t == n - s - u * u).all())
        count += 1
report(f"theorem 1 on all {count} rooted trees with up to 7 leaves, all colourings", good)

# all states with up to MAX leaves (T up to relabelling, S arbitrary)
STATES = {}
for n in range(1, MAX + 1):
    c = colourings(n)
    ev = {S: evaluate(S, c) for S in trees(tuple(range(n)))}
    reps = {}
    for T in ev:
        reps.setdefault(shape(T), T)
    seen = {}
    for T in reps.values():
        for S in ev:
            st = state_from(ev[T], ev[S], n)
            seen.setdefault(st.tobytes(), (st, T, S))
    STATES[n] = list(seen.values())
print("     different states per number of leaves:", {n: len(v) for n, v in STATES.items()})

# joining states = counting the joined pair directly
good = True
for _ in range(200):
    n, m = random.randint(1, 5), random.randint(1, 5)
    (A, T1, S1), (B, T2, S2) = random.choice(STATES[min(n, MAX)]), random.choice(STATES[min(m, MAX)])
    shift = lambda t: t + n if isinstance(t, int) else (shift(t[0]), shift(t[1]))
    T, S = (T1, shift(T2)), (S1, shift(S2))
    good &= (join(A, B, n + m) == state(T, S, n + m)).all()
    c = colourings(n + m)
    t, s = evaluate(T, c)[0], evaluate(S, c)[0]
    delta = combine("D", A, B)
    good &= all(delta[k] == int((s - t)[t == k].sum()) for k in range(len(delta)))
report("joining two states agrees with direct counting (200 random pairs)", good)


# Theorem 2 at u = sqrt 3
def features(st, n):
    """D = E(v-u)^2, Q = E(v^2-u^2)^2 as integers times 2^n."""
    q, a = int(st[2].sum()), int(st[3].sum())
    assert a == int(st[4].sum())
    return 8 * q + 4 * a, 4 * a


def delta_form(n, m):
    """Integer matrix G with K(U o V) * 2^(n+m) = U G V (flattened states)."""
    K1, K2 = n // 2 + 1, m // 2 + 1
    G = np.zeros((7 * K1, 7 * K2), np.int64)
    for i in range(K1):
        for j in range(K2):
            for e in (0, 1):
                G[i::K1, j::K2] -= TABLE["D"][e] * (i + j + e)
    return G


good_formula = good_bound = good_low = True
low, high, pairs = Fr(9), Fr(0), 0
for n in range(3, MAX + 1):
    for m in range(n, MAX + 1):
        A = [(s, features(s, n)) for s, _, _ in STATES[n]]
        B = [(s, features(s, m)) for s, _, _ in STATES[m]]
        A = [x for x in A if x[1][0]]
        B = [x for x in B if x[1][0]]
        G = delta_form(n, m)
        MA = np.array([s.reshape(-1) for s, _ in A])
        MB = np.array([s.reshape(-1) for s, _ in B])
        KA, KB = MA @ G @ block(m).reshape(-1), MB @ G.T @ block(n).reshape(-1)
        DA, DB = np.array([f for _, f in A]), np.array([f for _, f in B])
        # lower bound for one changed half: K_U >= (p' D + p'(1-p') Q)/8
        for k, d, other in ((KA, DA, m), (KB, DB, n)):
            p = Fr(2, 3) * (1 - Fr(-1, 2) ** other)
            for kk, (dd, qq) in {(int(x), tuple(map(int, y))) for x, y in zip(k, d)}:
                good_low &= Fr(kk, 2 ** other) >= (p * dd + p * (1 - p) * qq) / 8
        for lo in range(0, len(MA), 1000):
            k = MA[lo:lo + 1000] @ G @ MB.T
            s = KA[lo:lo + 1000, None] + KB[None]
            good_formula &= (16 * (s - k) == DA[lo:lo + 1000] @ DB.T).all()
            good_bound &= (9 * k >= 4 * s).all() and (k <= s).all()
            r = k / s
            i, j = np.argmin(r), np.argmax(r)
            low, high = min(low, Fr(int(k.flat[i]), int(s.flat[i]))), max(high, Fr(int(k.flat[j]), int(s.flat[j])))
            pairs += k.size
report(f"theorem 2 (a): exact formula for K on {pairs} pairs with both halves changed", good_formula)
report("theorem 2 (b): lower bound for one changed half", good_low)
report(f"theorem 2 (c): 4/9 <= ratio <= 1; extreme ratios found {float(low):.4f} and {float(high):.4f}", good_bound)

# the 16 corner polynomials in theorem 2 (c), p = 5/8 + s/8, p' = 5/8 + s'/8, by Bernstein coefficients


def corner(i, p):
    return [(Fr(0), Fr(0)), (2 * p, Fr(0)), (2 * p, 2 * (1 - p)), (2 * (1 - p), 2 * (1 - p))][i]


def G16(i, j, p, r):
    (D, Q), (D1, Q1) = corner(i, p), corner(j, r)
    return Fr(10, 9) * (r * D + p * D1 + r * (1 - r) * Q + p * (1 - p) * Q1) - D * D1 - Q * Q1


def bernstein(values):
    """Coefficients of a cubic through its values at 0, 1/3, 2/3, 1."""
    a, b, c, d = values
    return [a, (-5 * a + 18 * b - 9 * c + 2 * d) / 6, (2 * a - 9 * b + 18 * c - 5 * d) / 6, d]


smallest = Fr(99)
for i in range(4):
    for j in range(4):
        grid = [[G16(i, j, Fr(5, 8) + Fr(x, 24), Fr(5, 8) + Fr(y, 24)) for y in range(4)] for x in range(4)]
        rows = [bernstein(r) for r in grid]
        coef = [bernstein([rows[x][y] for x in range(4)]) for y in range(4)]
        if i or j:
            smallest = min(smallest, min(min(c) for c in coef))
        else:
            assert all(c == 0 for r in coef for c in r)
report(f"theorem 2 (c): corner polynomials positive on [5/8, 3/4]^2, smallest coefficient {float(smallest):.5f}", smallest > 0)

# control: with 1/2 instead of 4/9 the corner argument must fail
report("control: constant 1/2 is not covered by the corner argument",
       (2 * (1 - Fr(1, 2)) * (4 * Fr(25, 64) + 4 * Fr(5, 8) * Fr(9, 64)) - 4 * Fr(25, 64) - 4 * Fr(9, 64)) < 0)
# Theorem 5: signs of the product expansion over large arms (basis 1, u_i, h_i = u_i^2 - 2/3)


def expand(tree):
    """(u, h) of the root as {(arms with u, arms with h): coefficient}; arms have P(u=0) = 1/3."""
    if isinstance(tree, int):
        return {(1 << tree, 0): Fr(1)}, {(0, 1 << tree): Fr(1)}
    (u1, h1), (u2, h2) = expand(tree[0]), expand(tree[1])

    def times(a, b, c, out):
        for (m, p), x in a.items():
            for (m2, p2), y in b.items():
                key = (m | m2, p | p2)
                out[key] = out.get(key, 0) + c * x * y

    u, h = {}, {}
    for a in (u1, u2):
        for k, x in a.items():
            u[k] = u.get(k, 0) + Fr(2, 3) * x
    times(u1, h2, Fr(-1, 2), u)
    times(h1, u2, Fr(-1, 2), u)
    times(h1, h2, Fr(-3, 2), h)
    times(u1, u2, Fr(1, 2), h)
    return u, h


bits = lambda x: bin(x).count("1")
good, count = True, 0
for n in range(2, 7):
    for T in trees(tuple(range(n))):
        u, h = expand(T)
        good &= all(c * (-1) ** (bits(p) + (bits(m) - 1) // 2) > 0 for (m, p), c in u.items())
        good &= all(c * (-1) ** (bits(p) + bits(m) // 2 + 1) > 0 for (m, p), c in h.items())
        count += 1
report(f"theorem 5: signs for all {count} trees with 2 to 6 large arms", good)

good = True
for n in range(1, MAX + 1):
    for st, _, _ in STATES[n]:
        good &= int(st[0].sum() - 2 * st[2].sum() - st[3].sum()) >= 0          # E[u v] >= 0 (Harris)
report("E[u v] >= 0 for all states", good)
print("ALL OK" if ok else "SOMETHING FAILED")
