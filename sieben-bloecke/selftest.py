"""Checks of the formulas in BEWEIS.md with code that shares nothing with kernel.cpp and finite.cpp.

usage: selftest.py FINITE_BINARY
"""
import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from itertools import product
from math import comb

import numpy as np


def read(m):
    out = []
    for line in open(f"pairs_{m}.txt"):
        out.append([[int(x) for x in part.split()] for part in line.split("|")])
    return out


def fitch(post, sets):
    st, c = [], 0
    for v in post:
        if v >= 0:
            st.append(sets[v])
        else:
            b, a = st.pop(), st.pop()
            j = a & b
            if not j:
                c, j = c + 1, a | b
            st.append(j)
    return c, st[0]


def leaf_tree(post, sizes, rng):
    """replace block i by a caterpillar on its leaves (joined in random order), blocks identical in T and S"""
    start = [sum(sizes[:i]) for i in range(len(sizes))]
    blocks = []
    for s, z in zip(start, sizes):
        order = list(range(s, s + z))
        rng.shuffle(order)
        b = [order[0]]
        for x in order[1:]:
            b += [x, -1]
        blocks.append(b)

    def put(p):
        out = []
        for v in p:
            out += blocks[v] if v >= 0 else [-1]
        return out
    return put


def delta_direct(T, S, sizes, rng):
    """coefficients of Delta(z) by running through all 2^n colourings of the leaves"""
    put = leaf_tree(T, sizes, rng)
    t, s = put(T), put(S)
    n = sum(sizes)
    out, sq = [0] * (n + 1), 0
    for x in product((1, 2), repeat=n):
        a, b = fitch(t, x)[0], fitch(s, x)[0]
        out[a] += b - a
        sq += (b - a) ** 2
    return out, sq


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def coefficient_in_q(T, S, sizes, k):
    """(-2)^k [q^k] G-hat(q) / (1+q)^(n-2k+1), where Delta-hat = sum z^c (s-t) prod w and z = -q/(2(1+q)^2); exact"""
    m, n = len(sizes), sum(sizes)
    total = Fraction(0)
    acc = {}
    for x in product((1, 2, 3), repeat=m):
        a, b = fitch(T, x)[0], fitch(S, x)[0]
        if a != b:
            p = [Fraction(b - a)]
            for d, msg in zip(sizes, x):
                N = [1] * d
                p = pmul(p, pmul([1, 1], N) if msg < 3 else [0] + [-1] * (d - 1) if d > 1 else [0])
            q = acc.setdefault(a, [Fraction(0)] * (n + m + 2))
            for i, v in enumerate(p):
                q[i] += v
    for a, p in acc.items():
        num = pmul([1, -1], pmul(p, [0] * a + [Fraction(-1, 2) ** a]))
        e = n - 2 * k + 1 + 2 * a
        for j in range(min(k, len(num) - 1) + 1):
            i = k - j
            c = (-1) ** i * comb(e + i - 1, i) if e > 0 else (comb(-e, i) if i <= -e else 0)
            total += num[j] * c
    return (-2) ** k * total


def G(T, S, sizes, q):
    z = -q / (2 * (1 + q) ** 2)
    tot = 0
    for x in product((1, 2, 3), repeat=len(sizes)):
        a, b = fitch(T, x)[0], fitch(S, x)[0]
        if a != b:
            p = (b - a) * z**a
            for d, msg in zip(sizes, x):
                N = (1 - q**d) / (1 - q)
                p = p * ((1 + q) * N if msg < 3 else 1 - N)
            tot = tot + p
    return (1 - q) * tot / (1 + q) ** 3


def main():
    rng = random.Random(4)
    n1 = 0
    for m in (5, 6, 7):
        P = read(m)
        for _ in range(12):
            T, S = rng.choice(P)
            n = rng.randint(m, 11)
            sizes = [1] * m
            for _ in range(n - m):
                sizes[rng.randrange(m)] += 1
            d, sq = delta_direct(T, S, sizes, rng)
            assert sum(d) == 0
            # Lemma H: Delta = (1-z) H with H >= 0 and H(1) = half the sum of squares
            H = np.cumsum(d)
            assert (H >= 0).all() and 2 * int(H.sum()) == sq
            for k in range(1, 5):
                assert coefficient_in_q(T, S, sizes, k) == d[k], (T, S, sizes, k)
                with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
                    f.write(" ".join(map(str, T)) + " | " + " ".join(map(str, S)) + "\n")
                    f.flush()
                    out = subprocess.run([sys.argv[1], str(m), str(k), str(k), f.name, str(n)], capture_output=True, text=True).stdout
                least = int(out.split("minimum ")[1].split()[0])
                assert least <= d[k]
                n1 += 1
    print("direct counts = formula in q, consistent with finite.cpp, Lemma H:", n1)
    y = np.linspace(0.02, 0.54, 27)
    q = -0.5 + 1j * y
    worst = {}
    for m in (5, 6, 7):
        P = read(m)
        for _ in range({5: 200, 6: 150, 7: 60}[m]):
            T, S = rng.choice(P)
            sizes = [rng.choice([1, 2, 2, 3, 4, 6]) for _ in range(m)]
            sizes[rng.randrange(m)] += 45 - sum(sizes) if sum(sizes) < 45 else 0
            assert abs(G(T, S, sizes, complex(-0.5))) < 1e-9
            v = G(T, S, sizes, q).real / y**2
            assert (v[y <= 0.4] > 0.5).all() and (v > 0).all()
            worst[m] = min(worst.get(m, 9), float(v[y <= 0.4].min()))
    print("sampled minimum of Re G / y^2 for y <= 0.4:", {a: round(b, 3) for a, b in worst.items()})
    print("OK")


if __name__ == "__main__":
    main()
