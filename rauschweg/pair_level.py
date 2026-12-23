"""Large trees: sign of the pair part C_2 (slope of the noise path at r -> 0) by the product formula.
Floating point hill climb, a hint only. usage: pair_level.py n k a seconds seed"""
import random
import sys
import time

import numpy as np

from trees import move_leaf, random_tree


def path_products(tree, n, factor, one):
    """M[i, j] = product of factor(m) over the vertices on the path i..j, m = size of the side branch."""
    M = np.zeros((n, n) + np.shape(one), dtype=np.result_type(one))

    def rec(t):
        if isinstance(t, int):
            return {t: one}
        A, B = rec(t[0]), rec(t[1])
        top = n - len(A) - len(B)
        for i, x in A.items():
            for j, y in B.items():
                M[i, j] = M[j, i] = x * y * factor(top)
        fa, fb = factor(len(B)), factor(len(A))
        return {**{i: x * fa for i, x in A.items()}, **{j: y * fb for j, y in B.items()}}

    for i, x in rec(tree[1]).items():
        M[0, i] = M[i, 0] = x
    return M


def s_part(S, n):
    return path_products(S, n, lambda m: 2 / 3 + (-.5) ** m / 3, np.float64(1))


def t_part(T, n, k, a, z, table):
    M = path_products(T, n, lambda m: table[m], np.ones(len(z), complex))
    c = (1 + 2 * z) ** a * (1 - z) * z ** (-k) / len(z)
    A = (M * c).sum(-1).real
    return A / np.abs(A).max()


def balanced(ls):
    return ls[0] if len(ls) == 1 else (balanced(ls[:len(ls) // 2]), balanced(ls[len(ls) // 2:]))


def caterpillar(ls):
    return ls[0] if len(ls) == 1 else (ls[0], caterpillar(ls[1:]))


def main():
    n, k, a, seconds, seed = map(int, sys.argv[1:6])
    rng = random.Random(seed)
    gap = (n + 2 * a) / 3 - k + .5
    z = max(.05, min(1, .5 * k / gap)) * np.exp(2j * np.pi * np.arange(n + a + 4) / (n + a + 4))
    p, q, table = .5 + 0 * z, 0 * z, {}
    for m in range(1, n):
        table[m] = p + q
        p, q = (p + q) / 2, z * p

    def value(A, D):
        size = (np.abs(A) * np.abs(D)).sum()
        return (A * D).sum() / size if size > 1e-9 else None

    end = time.time() + seconds
    best, evals = (9.0,), 0
    while time.time() < end:
        form = rng.choice([balanced, caterpillar, None, None])
        T = random_tree(n, rng) if form is None else (0, form(list(range(1, n))))
        S = rng.choice([move_leaf(T, n, rng), random_tree(n, rng), (0, balanced(rng.sample(range(1, n), n - 1))),
                        (0, caterpillar(rng.sample(range(1, n), n - 1)))])
        A, L = t_part(T, n, k, a, z, table), s_part(T, n)
        v, idle = value(A, L - s_part(S, n)), 0
        while v is not None and idle < 60 and time.time() < end:
            if rng.random() < .15:
                T2 = move_leaf(T, n, rng)
                new = T2, S, t_part(T2, n, k, a, z, table), s_part(T2, n)
            else:
                new = T, move_leaf(S, n, rng), A, L
            v2 = value(new[2], new[3] - s_part(new[1], n))
            evals += 1
            if v2 is not None and v2 < v - 1e-12:
                (T, S, A, L), v, idle = new, v2, 0
            else:
                idle += 1
        if v is not None and v < best[0]:
            best = (v, T, S)
    print(f"n={n} k={k} a={a}: smallest normalised pair part {best[0]:+.4f}, evaluations {evals}"
          + (f", pair {best[1]} | {best[2]}" if best[0] < 0 else ""), flush=True)


if __name__ == "__main__":
    main()
