"""Theorem 4: the disturbance is unbounded.  Exact rational arithmetic, blocks with n -> infinity leaves.

x = (P(1,-1), P(1,0), E[theta;(1,-1)], E[theta;(1,0)], E[theta;(0,1)]),  theta = t - n/3.
"""
from fractions import Fraction as Fr
from itertools import product
from model import CLASSES, cost, fit

P1, P0 = Fr(1, 3), Fr(1, 3)              # P(u=1), P(u=0) of an unchanged block
A1, A0 = Fr(-4, 27), Fr(2, 27)           # E[theta; u=1], E[theta; u=0]
E = (0, 0, 0, 1, 1)


def law(x):
    q, a, q1, a1, b1 = map(Fr, x)
    out = {}
    for u, v in CLASSES:
        if u:
            out[u, v] = (P1 - q - a, A1 - q1 - a1) if v == u else ((q, q1) if v == -u else (a, a1))
        else:
            out[u, v] = (a, b1) if v else (P0 - 2 * a, A0 - 2 * b1)
    return out


def merge(tT, tS, arms):
    """tT, tS: functions (messages) -> (message, changes)."""
    laws = [law(x) for x in arms]
    out = {c: [Fr(0), Fr(0)] for c in CLASSES}
    for cs in product(CLASSES, repeat=len(arms)):
        nu, ct = tT([c[0] for c in cs])
        nv, _ = tS([c[1] for c in cs])
        p, d = Fr(1), Fr(0)
        for l, c in zip(laws, cs):
            p, d = p * l[c][0], d * l[c][0] + p * l[c][1]
        out[nu, nv][0] += p
        out[nu, nv][1] += d + ct * p
    return (out[1, -1][0], out[1, 0][0], out[1, -1][1], out[1, 0][1], out[0, 1][1])


def pair(m):
    return fit(*m), cost(*m)


def join(x, y):
    return merge(pair, pair, (x, y))


def chain(i, j, k):
    def f(m):
        a = fit(m[i], m[j])
        return fit(a, m[k]), cost(m[i], m[j]) + cost(a, m[k])
    return f


ZERO = (0,) * 5
add = lambda x, y: tuple(a + b for a, b in zip(x, y))
sub = lambda x, y: tuple(a - b for a, b in zip(x, y))
scale = lambda c, x: tuple(c * a for a in x)
unit = lambda i: tuple(Fr(int(i == j)) for j in range(5))

if __name__ == "__main__":
    assert join(ZERO, ZERO) == ZERO
    M = [join(unit(i), ZERO) for i in range(5)]                                  # columns of the linear part
    lin = lambda x: tuple(sum(x[i] * M[i][k] for i in range(5)) for k in range(5))
    Q = lambda x, y: sub(sub(join(x, y), lin(x)), lin(y))                         # bilinear part
    assert all(join(x, ZERO) == lin(x) for x in (unit(0), unit(3), (1, 2, 3, 4, 5)))
    print("M e = 2/3 e:", lin(E) == scale(Fr(2, 3), E), "   Q(e,e) = 0:", Q(E, E) == ZERO)
    # start: one neighbour swap ((1,2),3) -> ((1,3),2) of large blocks
    z = merge(chain(0, 1, 2), chain(0, 2, 1), (ZERO,) * 3)
    print("one swap of large blocks:", [str(c) for c in z])
    # generalised eigenspace: (M-2/3)^2 (M-1/3)^2 M = 0, and the 2/3 part of z has a non-zero e-component
    shift = lambda c, x: sub(lin(x), scale(c, x))
    ann = lambda x: shift(Fr(2, 3), shift(Fr(2, 3), shift(Fr(1, 3), shift(Fr(1, 3), lin(x)))))
    print("(M-2/3)^2 (M-1/3)^2 M = 0:", all(ann(unit(i)) == ZERO for i in range(5)))
    y = shift(Fr(2, 3), shift(Fr(1, 3), shift(Fr(1, 3), lin(z))))
    print("(M-2/3)(M-1/3)^2 M z =", [str(c) for c in y], " (a non-zero multiple of e)")
    assert y[:3] == (0, 0, 0) and y[3] == y[4] != 0
    print("\nblocks appended | doublings | P(1,-1), P(1,0) | E[theta;(1,0)] | E[theta | (1,0)]")
    for m in (4, 20, 60, 120, 240):
        x = z
        for _ in range(m):
            x = join(x, ZERO)
        best = None
        for k in range(1, 500):
            x = join(x, x)
            x = tuple(Fr(c).limit_denominator(10 ** 90) for c in x)               # display only
            if best is None or x[3] > best[1][3]:
                best = (k, x)
            elif k > best[0] + 15:
                break
        k, x = best
        print(f"{m:15d} | {k:9d} | {float(x[0]):.3f}, {float(x[1]):.3f}    | {float(x[3]):14.3f} | {float(x[3] / x[1]):.2f}")
