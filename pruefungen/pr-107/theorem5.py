"""Theorem 5 with coefficients read off by projection (no use of the author's recursion), and the consequence for E[uv], E[hh']."""
import itertools
import random
from fractions import Fraction as Fr
from trees import all_trees, random_tree

sgn = lambda x: (x > 0) - (x < 0)
rng = random.Random(5)
bit = {"1": lambda u: Fr(1), "u": lambda u: Fr(u), "h": lambda u: Fr(u * u) - Fr(2, 3)}
norm = {"1": Fr(1), "u": Fr(2, 3), "h": Fr(2, 9)}


def root(t, x, acc):
    if not isinstance(t, tuple):
        return x[t]
    a, b = root(t[0], x, acc), root(t[1], x, acc)
    acc[0] += a * b
    return sgn(a + b)


def coefficients(t, n, what):
    """Projection on every product of 1, u_i, h_i; arms uniform on {1,-1,0}.  Done arm by arm."""
    f = {}
    for x in itertools.product((1, -1, 0), repeat=n):
        acc = [0]
        u = root(t, x, acc)
        f[x] = {"u": Fr(u), "h": Fr(u * u) - Fr(2, 3), "sum": Fr(acc[0] + u * u)}[what]
    for i in range(n):
        g = {}
        for x, val in f.items():
            for k in "1uh":
                key = x[:i] + (k,) + x[i + 1:]
                g[key] = g.get(key, 0) + val * bit[k](x[i]) / 3 / norm[k]
        f = g
    return f


total = {"u": 0, "h": 0, "sum": 0}
count = 0
for n in range(2, 8):
    ts = all_trees(n)
    for t in ts if n <= 4 else rng.sample(ts, 100) if n == 5 else [random_tree(range(n), rng) for _ in range(30 if n == 6 else 8)]:
        count += 1
        for what in total:
            for key, c in coefficients(t, n, what).items():
                a, b = key.count("u"), key.count("h")
                if not c:
                    continue
                if what == "u":
                    assert a % 2 == 1 and c * (-1) ** (b + (a - 1) // 2) > 0
                elif a + b:
                    assert a % 2 == 0 and c * (-1) ** (b + a // 2 + 1) > 0
                else:
                    assert what == "sum" and c > 0
                total[what] += 1
print(f"{count} trees with 2 to 7 large arms, non-zero coefficients checked:", total)

# three single leaves: E[h h'] is negative for different trees, as stated
val = 0
for x in itertools.product((1, -1), repeat=3):
    u, v = root(((0, 1), 2), x, [0]), root(((0, 2), 1), x, [0])
    val += Fr(u * u * v * v, 8)
print("three leaves, covariance of u^2 and v^2:", val - Fr(9, 16))
