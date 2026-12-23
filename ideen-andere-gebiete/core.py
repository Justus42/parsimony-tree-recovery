"""Exact basics: parsimony lengths, the polynomial R, block polynomials, coefficients of powers of u.

u^2 = 1 + 2z, z = w u^3.  Trees are nested pairs of integers; a rooted tree is read as unrooted.
"""
from fractions import Fraction
from itertools import product
from math import factorial


def leaves(tree):
    return [tree] if isinstance(tree, int) else leaves(tree[0]) + leaves(tree[1])


def fitch(tree, colour):
    """Return (message, length); message is 1, -1 or 0 (undecided)."""
    if isinstance(tree, int):
        return colour[tree], 0
    a, x = fitch(tree[0], colour)
    b, y = fitch(tree[1], colour)
    s = a + b
    return (s > 0) - (s < 0), x + y + (a * b == -1)


def characters(names):
    """All characters up to exchanging the two colours."""
    first, *rest = names
    for bits in product((1, -1), repeat=len(rest)):
        yield {first: 1, **dict(zip(rest, bits))}


def r_vector(T, S):
    """r_j = sum of s - t over characters (up to colour exchange) with t <= j + 1."""
    names = sorted(leaves(T))
    level = [0] * (len(names) // 2 + 1)
    for colour in characters(names):
        t = fitch(T, colour)[1]
        level[t] += fitch(S, colour)[1] - t
    out, total = [], 0
    for value in level[1:]:
        total += value
        out.append(total)
    assert total == 0
    return out


def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [x + (b[i] if i < len(b) else 0) for i, x in enumerate(a)]


def mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c


def u_power(e, K):
    """[w^K] u^e = e/K! * prod_{i=1}^{K-1} (3K + e - 2i)."""
    if K == 0:
        return Fraction(1)
    p = e
    for i in range(1, K):
        p *= 3 * K + e - 2 * i
    return Fraction(p, factorial(K))


def in_w(poly, e, K):
    """[w^K] poly(z) u^e for a polynomial in z = w u^3."""
    return sum(c * u_power(3 * j + e, K - j) for j, c in enumerate(poly[: K + 1]))


def F(r, n, K):
    return in_w(r, 8 - n, K)


def G(r, n, K, e=None):
    """F_K divided by [w^K] u^e, default e = n - 2."""
    return F(r, n, K) / u_power(n - 2 if e is None else e, K)


def block_x(d):
    """Characters of a common block with d leaves and root state 1, counted by length."""
    a, b = [1], [1]
    if d <= 2:
        return a
    for _ in range(d - 2):
        a, b = b, add(b, [0] + [2 * c for c in a])
    return b


def block_y(d):
    """The same for the undecided root state."""
    return [0] if d == 1 else [0] + [2 * c for c in block_x(d - 1)]
