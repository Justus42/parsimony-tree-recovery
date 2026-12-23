"""Can R be written as a nonnegative sum of products over four clusters of blocks? No, from six blocks on.

Exact infeasibility certificate (Farkas) for one pair of caterpillars with six blocks. Each generator is
z^j (1+2z)^i times the product of block polynomials X of r >= 4 disjoint clusters with 2i + 3j >= 2r - 8
(exactly the condition that makes F nonnegative term by term), expanded over all sets of decided blocks.
The certificate is a vector y with <y, generator> >= 0 for every generator and <y, R> < 0.
"""
from fractions import Fraction
from itertools import combinations, product
from math import lcm

import numpy as np
from scipy.optimize import linprog

from core import block_x, mul, r_vector

M = 6


def restrict(tree, keep):
    if isinstance(tree, int):
        return tree if tree in keep else None
    a, b = restrict(tree[0], keep), restrict(tree[1], keep)
    return b if a is None else a if b is None else (a, b)


def partitions(items, r):
    if not items:
        if r == 0:
            yield []
        return
    if len(items) < r or r == 0:
        return
    head, rest = items[0], items[1:]
    for p in partitions(rest, r - 1):
        yield [[head]] + p
    for p in partitions(rest, r):
        for i in range(len(p)):
            yield p[:i] + [[head] + p[i]] + p[i + 1:]


SETS = [K for q in range(4, M + 1) for K in combinations(range(M), q)]
J = M // 2
ROW = {(K, j): i * J + j for i, K in enumerate(SETS) for j in range(J)}


def generators():
    for K in SETS:
        for r in range(4, len(K) + 1):
            need = 2 * r - 8
            for j in range(need // 3 + 2):
                i = max(0, -((3 * j - need) // 2))
                factor = [0] * j + [1]
                for _ in range(i):
                    factor = mul(factor, [1, 2])
                for clusters in partitions(list(K), r):
                    vector = [0] * len(ROW)
                    subsets = [[B for q in range(1, len(c) + 1) for B in combinations(c, q)] for c in clusters]
                    for choice in product(*subsets):
                        poly = factor
                        for B in choice:
                            poly = mul(poly, block_x(len(B)))
                        chosen = tuple(sorted(v for B in choice for v in B))
                        for a, c in enumerate(poly):
                            if c and a >= J:
                                vector = None
                                break
                            if c:
                                vector[ROW[chosen, a]] += c
                        if vector is None:
                            break
                    if vector:
                        yield (K, clusters, j, i), vector


def target(T, S):
    b = [0] * len(ROW)
    for K in SETS:
        for j, c in enumerate(r_vector(restrict(T, K), restrict(S, K))[:J]):
            b[ROW[K, j]] = c
    return b


def main():
    gens = list(generators())
    A = np.array([v for _, v in gens], float)
    # positive control: five blocks (block 5 always undecided) must be feasible
    T5, S5 = (0, (((1, 2), 3), 4)), (0, (((1, 3), 2), 4))
    keep = [i for i, K in enumerate(SETS) if 5 not in K]
    b5 = [c for K in SETS if 5 not in K for c in (r_vector(restrict(T5, K), restrict(S5, K)) + [0] * J)[:J]]
    cols = [g for g, _ in gens if 5 not in g[0]]
    sub = np.array([[v[i * J + j] for i in keep for j in range(J)] for g, v in gens if 5 not in g[0]], float)
    res = linprog(np.ones(len(cols)), A_eq=sub.T, b_eq=b5, bounds=(0, None), method="highs")
    print("control, five blocks: feasible =", res.status == 0)

    T, S = (0, ((((1, 5), 4), 2), 3)), (0, ((((1, 2), 3), 4), 5))
    b = target(T, S)
    # small integer certificate: minimise <y, b> with <y, g> >= 0, -1 <= y <= 1
    res = linprog(np.array(b, float), A_ub=-A, b_ub=np.zeros(len(gens)), bounds=(-1, 1), method="highs")
    y = [Fraction(float(x)).limit_denominator(60) for x in res.x]
    scale = lcm(*(x.denominator for x in y))
    y = [int(x * scale) for x in y]
    low = min(sum(a * c for a, c in zip(y, v)) for _, v in gens)
    value = sum(a * c for a, c in zip(y, b))
    print(f"six blocks: T = {T}, S = {S}, R = {b[ROW[SETS[-1], 0]:]}")
    print(f"{len(gens)} generators, integer certificate: min <y, generator> = {low}, <y, R> = {value}")
    print("not a nonnegative sum of cluster products:", low >= 0 and value < 0)


main()
