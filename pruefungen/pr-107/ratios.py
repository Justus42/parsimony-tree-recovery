"""Section 6: reversed caterpillars, ratio F(U o U) / (2 F(U o block)), exact, own power series and own counting."""
from fractions import Fraction as Fr
import numpy as np
from trees import length_and_message, patterns

ORD = 4


def smul(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(ORD)]


def spow(a, e):
    if e < 0:
        inv = [Fr(1)]
        for k in range(1, ORD):
            inv.append(-sum(a[i] * inv[k - i] for i in range(1, k + 1)))
        a, e = inv, -e
    out = [Fr(1)] + [Fr(0)] * (ORD - 1)
    for _ in range(e):
        out = smul(out, a)
    return out


# u^2 = 1 + 2 w u^3, one coefficient at a time
U = [Fr(1)]
for k in range(1, ORD):
    pad = U + [Fr(0)] * (ORD - len(U))
    U.append((2 * smul(smul(pad, pad), pad)[k - 1] - sum(U[i] * U[k - i] for i in range(1, k))) / 2)


def F(delta, n):
    """Coefficients of F = R u^(8-n), Delta = 2 z (1-z) R, z = w u^3."""
    d, H = list(map(int, delta)), []
    for c in d:
        H.append(c + (H[-1] if H else 0))
    assert H[-1] == 0 and H[0] == 0 and not any(c % 2 for c in H)
    R, out = [c // 2 for c in H[1:]], [Fr(0)] * ORD
    for k, r in enumerate(R[:ORD]):
        for i, c in enumerate(spow(U, 3 * k + 8 - n)[:ORD - k]):
            out[i + k] += r * c
    return out


def table(T, S, n):
    col = patterns(n)
    (t, u), (s, v) = length_and_message(T, col), length_and_message(S, col)
    keys, c = np.unique(np.stack([t, s, u, v]), axis=1, return_counts=True)
    return [tuple(map(int, k)) + (int(x),) for k, x in zip(keys.T, c)]


def delta(A, B, n):
    out = [0] * (n + 1)
    for t, s, u, v, c in A:
        for t2, s2, u2, v2, c2 in B:
            x, y = t + t2 + (u * u2 == -1), s + s2 + (v * v2 == -1)
            out[x] += (y - x) * c * c2
    return out


for n in range(4, 17):
    cat, rev = 0, n - 1
    for i in range(1, n):
        cat, rev = (cat, i), (rev, n - 1 - i)
    A, B = table(cat, rev, n), table(cat, cat, n)
    j, s = F(delta(A, A, 2 * n), 2 * n), F(delta(A, B, 2 * n), 2 * n)
    print(n, "| ratios w^0..w^3:", *(x / (2 * y) if k < 2 and n < 8 else f"{float(x / (2 * y)):.4f}" for k, (x, y) in enumerate(zip(j, s))),
          "| all positive:", all(x > 0 for x in j))
