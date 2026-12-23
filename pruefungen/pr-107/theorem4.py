"""Theorem 4: the disturbance is unbounded.  Three independent looks.

1. limit map, derived here from the class distribution, exact: linear part M, bilinear part B, spectrum, e, start vector
2. real finite trees: class moments exp(a*theta + b*W) truncated at a^2, b^1, with 400 digits, no limit n -> infinity
3. on the same trees: excess F0 of the pair, the interaction I at an edge, number of swaps
"""
import sys
from fractions import Fraction as Fr
from mpmath import mp, mpf

mp.dps = 400
MSG = (1, -1, 0)
sgn = lambda x: (x > 0) - (x < 0)
J = lambda a, b: int(a * b == -1)

# ---------- 1. limit ----------
# E[theta; u = 0] and E[theta; u = 1] of a large block: fixed point of the joining rule
# theta0 = 2 * theta1-type terms; solve the 1-dim linear equation from 2*A1 + A0 = lim E[theta].


def finite_block_law(n):
    """(P, E[theta; .]) for u = 1 and u = 0 of an unchanged block, exact, by adding leaves one at a time."""
    P, T = {1: Fr(1, 2), -1: Fr(1, 2), 0: Fr(0)}, {1: Fr(0), -1: Fr(0), 0: Fr(0)}
    for _ in range(n - 1):
        P2, T2 = dict.fromkeys(MSG, Fr(0)), dict.fromkeys(MSG, Fr(0))
        for u in MSG:
            for l in (1, -1):
                w = sgn(u + l)
                P2[w] += P[u] / 2
                T2[w] += T[u] / 2 + J(u, l) * P[u] / 2
        P, T = P2, T2
    return P, {u: T[u] - Fr(n, 3) * P[u] for u in MSG}


P, A = finite_block_law(80)
A1, A0 = (A[1].limit_denominator(1000), A[0].limit_denominator(1000))
assert abs(A[1] - A1) < Fr(1, 10 ** 15) and abs(A[0] - A0) < Fr(1, 10 ** 15)
print("large block: E[theta; u=1], E[theta; u=0] =", A1, A0)


def law(x):
    q, a, q1, a1, b1 = x
    third = Fr(1, 3)
    half = {(1, 1): (third - q - a, A1 - q1 - a1), (1, -1): (q, q1), (1, 0): (a, a1), (0, 1): (a, b1)}
    out = dict(half)
    for (u, v), val in half.items():
        out[-u, -v] = val
    out[0, 0] = (third - 2 * a, A0 - 2 * b1)
    return out


def up(x, y):
    """New root over two arms."""
    out = {}
    for (u, v), (p, t) in law(x).items():
        for (g, h), (r, s) in law(y).items():
            key = sgn(u + g), sgn(v + h)
            c = out.get(key, (0, 0))
            out[key] = c[0] + p * r, c[1] + p * s + t * r + J(u, g) * p * r
    pick = lambda key, i: out.get(key, (Fr(0), Fr(0)))[i]
    return (pick((1, -1), 0), pick((1, 0), 0), pick((1, -1), 1), pick((1, 0), 1), pick((0, 1), 1)), out


O = (Fr(0),) * 5
z0, full = up(O, O)
assert z0 == O and full[1, 1] == (Fr(1, 3), A1) and full[0, 0] == (Fr(1, 3), A0)
basis = [tuple(Fr(int(i == j)) for j in range(5)) for i in range(5)]
cols = [up(b, O)[0] for b in basis]
M = lambda x: tuple(sum(x[i] * cols[i][k] for i in range(5)) for k in range(5))
B = lambda x, y: tuple(c - a - b for c, a, b in zip(up(x, y)[0], M(x), M(y)))
e = (Fr(0),) * 3 + (Fr(1), Fr(1))
print("M (rows):", [[str(cols[j][i]) for j in range(5)] for i in range(5)])
assert M(e) == tuple(Fr(2, 3) * c for c in e) and B(e, e) == O
print("M e = 2/3 e and B(e,e) = 0: ok;  e v e = 4/3 e:", up(e, e)[0] == tuple(Fr(4, 3) * c for c in e))
print("B(e, unit vectors) =", [[str(c) for c in B(e, b)] for b in basis])


def swap_start():
    """((1,2),3) against ((1,3),2), three large blocks."""
    one = {u: ((Fr(1, 3), A1) if u else (Fr(1, 3), A0)) for u in MSG}
    out = {}
    for a in MSG:
        for b in MSG:
            for c in MSG:
                (p, t), (q, s), (r, w) = one[a], one[b], one[c]
                ab, ac = sgn(a + b), sgn(a + c)
                key = sgn(ab + c), sgn(ac + b)
                cost = J(a, b) + J(ab, c)
                o = out.get(key, (0, 0))
                out[key] = o[0] + p * q * r, o[1] + t * q * r + p * s * r + p * q * w + cost * p * q * r
    pick = lambda key, i: out.get(key, (Fr(0), Fr(0)))[i]
    return pick((1, -1), 0), pick((1, 0), 0), pick((1, -1), 1), pick((1, 0), 1), pick((0, 1), 1)


z = swap_start()
print("one swap:", [str(c) for c in z])
sh = lambda lam, x: tuple(a - lam * b for a, b in zip(M(x), x))
f = lambda x: sh(Fr(1, 3), sh(Fr(1, 3), M(x)))
assert all(sh(Fr(2, 3), sh(Fr(2, 3), f(b))) == O for b in basis)
top = sh(Fr(2, 3), f(z))
assert top[:3] == (0, 0, 0) and top[3] == top[4] > 0
# without the factor (M-2/3) once more the start would have no k*(2/3)^k term; M/(2/3)^k k -> c e
k, x = 400, z
for _ in range(k):
    x = M(x)
print("c =", float(x[3] / Fr(2, 3) ** k / k), "(k = 400), predicted", float(top[3] / (Fr(1, 9) * Fr(2, 3)) * Fr(3, 2)))
# quotient by e: eigenvalue 2/3 simple there, so (4/3)^j bounds hold for the rest vector
rank_defect = [sh(Fr(2, 3), b) for b in basis]
modulo = [tuple(r[:3]) + (r[3] - r[4],) for r in rank_defect]


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                g = rows[i][c] / rows[r][c]
                rows[i] = [a - g * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


square = [sh(Fr(2, 3), r) for r in rank_defect]
print("2/3 on the quotient by e: geometric multiplicity", 4 - rank(modulo), " algebraic (whole space)", 5 - rank(square))

# ---------- 2. and 3. finite trees ----------
# class -> 3 x 2 table of E[theta^i/i! * W^j; class]; joining = truncated product, times exp(a*cost_T + b*(cost_S-cost_T))
IDX = [(i, j) for i in range(3) for j in range(2)]
fact = (1, 1, 2)


def mul(f, g):
    out = [mpf(0)] * 6
    for m, (i, j) in enumerate(IDX):
        if f[m]:
            for l, (i2, j2) in enumerate(IDX):
                if i + i2 < 3 and j + j2 < 2 and g[l]:
                    out[2 * (i + i2) + j + j2] += f[m] * g[l]
    return out


def shift_exp(f, a, b):
    if not a and not b:
        return f
    return mul(f, [mpf(a) ** i / fact[i] * (mpf(b) if j else 1) for i, j in IDX])


def glue(A, B, close=False):
    out = {}
    for (u, v), f in A.items():
        for (g, h), k in B.items():
            r = shift_exp(mul(f, k), J(u, g), J(v, h) - J(u, g))
            key = 0 if close else (sgn(u + g), sgn(v + h))
            out[key] = [p + q for p, q in zip(out[key], r)] if key in out else r
    return out


def shift_exp3(f):
    """theta = t - n/3 with n = 1 for a leaf."""
    return mul(f, [(-mpf(1) / 3) ** i / fact[i] * (0 if j else 1) for i, j in IDX])


LEAF = {(c, c): shift_exp3([mpf(1) / 2] + [mpf(0)] * 5) for c in (1, -1)}


def block(d):
    b = LEAF
    for _ in range(d - 1):
        b = glue(b, LEAF)
    return b


def F0(A, B):
    m = glue(A, B, True)[0]
    assert abs(m[1]) < mpf(10) ** -200                       # E W = 0
    return -m[5] - mpf(7) / 6 * m[3]                         # -1/2 E[theta^2 W] - 7/6 E[theta W]


def swapped(a, b, c):
    out = {}
    for (x, _), f in a.items():
        for (y, _), g in b.items():
            for (w, _), h in c.items():
                r = mul(mul(f, g), h)
                xy, xw = sgn(x + y), sgn(x + w)
                ct, cs = J(x, y) + J(xy, w), J(x, w) + J(xw, y)
                key, r = (sgn(xy + w), sgn(xw + y)), shift_exp(r, ct, cs - ct)
                out[key] = [p + q for p, q in zip(out[key], r)] if key in out else r
    return out


def interaction(x, y):
    """I from verzweigt/BEWEIS.md, formula (2) with delta = 0, in the five numbers (both colour classes counted)."""
    def parts(v):
        q, a, q1, a1, b1 = v
        return -4 * q - 2 * a, -2 * a, 2 * (b1 - a1), -4 * q1 - 2 * a1, -2 * a1
    (al, ga, ze, be, b2), (al2, ga2, ze2, be2, b22) = parts(x), parts(y)
    return -ze * ze2 / 2 - (b2 * ga2 + ga * b22 + be * al2 + al * be2) / 4 - (al * al2 + ga * ga2) * mpf(5) / 12


def numbers(U):
    g = lambda key, i: U[key][i] if key in U else mpf(0)
    return g((1, -1), 0), g((1, 0), 0), g((1, -1), 2), g((1, 0), 2), g((0, 1), 2)


if __name__ == "__main__":
    size = 12
    big = block(size)
    # small check of the moment engine against direct counting
    from trees import length_and_message, patterns, shift
    import numpy as np
    U = swapped(block(2), block(1), block(3))
    T, S = (((0, 1), 2), ((3, 4), 5)), (((0, 1), ((3, 4), 5)), 2)
    col = patterns(12)
    t = length_and_message((T, shift(T, 6)), col)[0]
    s = length_and_message((S, shift(S, 6)), col)[0]
    W = s - t
    want = Fr(int(-(9 * t * t - 72 * t + 144) @ W), 2 * 9 * 4096) - Fr(7, 6) * Fr(int(t @ W), 4096)
    assert abs(F0(U, U) - mpf(want.numerator) / want.denominator) < mpf(10) ** -100
    d = [int(W[t == k].sum()) for k in range(13)]
    H1, dH1 = -sum(k * c for k, c in enumerate(d)), Fr(-sum(k * (k - 1) * c for k, c in enumerate(d)), 2)
    assert (dH1 - Fr(12 - 5, 3) * H1) / 4096 == want
    print("moment engine and the formula for F0 against direct counting: ok")
    print(f"\nfinite trees, blocks with {size} leaves; at the doubling with the largest E[theta;(1,0)]")
    print("blocks | doublings | leaves     | P(1,-1) P(1,0) | E[theta;(1,0)] | -2 E[theta;(1,0)] (P(1,-1)+P(1,0)) | I(x,x)  | F0(U o U)  | F0(U o U)/swaps | I(x, one swap)")
    for m in map(int, sys.argv[1:] or ("4", "20", "60")):
        U = swapped(big, big, big)
        for _ in range(m):
            U = glue(U, big)
        best, n = None, (m + 3) * size
        for j in range(1, 400):
            U, n = glue(U, U), 2 * n
            x = numbers(U)
            if best is None or x[3] > best[1][3]:
                best = (j, x, n, U)
            elif j > best[0] + 2:
                break
        j, x, n, U = best
        both = F0(U, U)
        inter = both - 2 * F0(U, block(60))
        assert abs(inter - interaction(x, x)) < mpf(10) ** -15 * (1 + both)
        one = swapped(big, big, big)                         # fixed partner: a single swap
        fixed = F0(U, one) - F0(U, block(60)) - F0(block(60), one)
        assert abs(fixed - interaction(x, numbers(one))) < mpf(10) ** -3
        print(f"{m:6d} | {j:9d} | {float(n):.3e}  | {float(x[0]):.4f} {float(x[1]):.4f}  | {float(x[3]):14.4f} | {float(-2 * x[3] * (x[0] + x[1])):34.4f} | {float(inter):7.4f} | {float(both):.4e} | {float(both / 2 ** (j + 1)):.4e} | {float(interaction(x, numbers(one))):.4f}")
