"""Test "mean of H >= (n - 5)/3" for all tree pairs on m blocks without a common cherry.

H is the polynomial with Delta(z) = (1 - z) H(z).  With W = s - t the claim is E[W^2 (2t + s - n + 3.5)] >= 0 for uniformly random
characters.  Blocks enter through value and derivative of X_d, Y_d at z = 1; d = 0 stands for the limit d -> infinity.
usage: python3 mean_of_h.py m [sizes ...]       default sizes 1 2 3 4 5 8 0
"""
import os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'nachbarweg'))
from blocklib import all_trees, shapes, splits, states, tree_cost  # noqa: E402


def block(d):
    """probabilities of the messages a, b, * and 3 * (mean inner cost given the message) - d"""
    if d == 0: return (1 / 3,) * 3, (-4 / 3, -4 / 3, 2 / 3)
    X = [(0, 0), (1, 0)]
    while len(X) <= d: (a, da), (b, db) = X[-1], X[-2]; X.append((a + 2 * b, da + 2 * db + 2 * b))
    x, dx = X[d]
    y, dy = (2 * X[d - 1][0], 2 * X[d - 1][0] + 2 * X[d - 1][1]) if d > 1 else (0, 0)
    tc = 3 * dx / x - d
    return (x / 2 ** d, x / 2 ** d, y / 2 ** d), (tc, tc, 3 * dy / y - d if y else 0)


def contract(A, m, mats):
    A = A.reshape((3,) * m)
    for i in range(m): A = np.moveaxis(np.tensordot(mats[i], A, axes=(1, i)), 0, i)
    return A


def cherries(sp, m): return {q for q in sp if bin(q).count('1') in (2, m - 2)}


if __name__ == '__main__':
    m = int(sys.argv[1]); D = list(map(int, sys.argv[2:])) or [1, 2, 3, 4, 5, 8, 0]
    P = np.array([block(d)[0] for d in D]); Q = np.array([block(d)[1] for d in D]) * P
    st, best, pairs = states(m), [], 0
    trees = [(S, splits(S, m)) for S in all_trees(m)]
    for T in shapes(m):
        t = tree_cost(T, st).astype(float); ct = cherries(splits(T, m), m)
        for S, sp in trees:
            if cherries(sp, m) & ct: continue
            pairs += 1
            s = tree_cost(S, st).astype(float); w = (s - t) ** 2
            E = contract(w, m, [P] * m)
            B = contract(w * (2 * t + s + 3.5), m, [P] * m)
            for i in range(m): B = B + contract(w, m, [Q if j == i else P for j in range(m)])
            q = B / E; j = np.unravel_index(q.argmin(), q.shape)
            best.append((q[j] / 3, T, S, [D[i] for i in j]))   # mean of H minus (n - 5)/3
    best.sort(key=lambda r: r[0])
    print('m = %d: %d pairs, smallest value of mean(H) - (n - 5)/3: %.6f for sizes %s' % (m, pairs, best[0][0], best[0][3]))
    print('   T =', best[0][1], ' S =', best[0][2])
    assert best[0][0] > -1e-9
