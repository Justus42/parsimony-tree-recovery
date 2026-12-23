"""Exact functionals of a group (BEWEIS.md, section 3).

A group is a pair (T_v, S_v) of different binary trees on the same m arms.  Arm U carries a rooted pair with state
(x, y, q, a, b) (viele-tausche/model.py), the other arms are blocks of size 1 or 2.  Replacing T_v by S_v changes R by
    L(U) = l_x x + l_y y + l_q q + l_a a + l_b b ,
where l_x, ..., l_b are polynomials in z that depend only on T_v, S_v, the arm U and the sizes of the other arms.
"""
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'viele-tausche'))
from p_plus import parse                                                                    # noqa: E402

MSG = (1, -1, 0)                       # index 0, 1, 2 of an axis; 0 means '*'
_M = np.array([[0, 2, 0], [2, 1, 1], [0, 1, 2]])          # Fitch step on indices
_C = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]])


def pairs(m):
    """all pairs of different trees on m arms up to relabelling, without common cherry (sieben-bloecke/pairs.py)"""
    out = subprocess.run([sys.executable, '-B', os.path.join(HERE, '..', 'sieben-bloecke', 'pairs.py'), str(m)],
                         capture_output=True, text=True, check=True).stdout.split('\n')
    return [parse(x, m)[:2] for x in out if x.strip()]


def cost(tree, m):
    """number of changes for all 3^m message vectors, array of shape (3,)*m"""
    grid = np.indices((3,) * m)

    def go(t):
        if isinstance(t, int):
            return grid[t], 0
        (a, c), (b, d) = go(t[0]), go(t[1])
        return _M[a, b], c + d + _C[a, b]
    return go(tree)[1]


def functionals(T, S, m):
    """yields (arm, L), L[sizes][s][j]: coefficient of z^j in l_s, s = x, y, q, a, b;
    bit i of sizes set: the i-th of the other arms has 2 leaves, otherwise 1"""
    cT, cS = cost(T, m), cost(S, m)
    k, J = m - 1, 2 * m
    star = np.zeros((3,) * k, dtype=np.int64)
    for i, g in enumerate(np.indices((3,) * k)):
        star += (g == 2) * (1 << i)
    star = star.ravel()
    pop = np.array([bin(s).count('1') for s in range(1 << k)])
    for arm in range(m):
        t = np.moveaxis(cT, arm, 0).reshape(3, -1)
        d = np.moveaxis(cS, arm, 0).reshape(3, -1) - t

        def cell(g, h):
            """sum over the messages of the other arms of z^(cost_T with g) * (cost_S - cost_T with h)"""
            idx = star * J + t[g] + pop[star]                       # '*' of a block with 2 leaves has weight 2z
            r = np.bincount(idx, weights=d[h] * 2 ** pop[star], minlength=J << k)
            return np.rint(r).astype(np.int64).reshape(1 << k, J)
        p, o = cell(0, 0), cell(2, 2)
        D = np.stack([2 * p, o, 2 * (cell(0, 1) - p), 2 * (cell(0, 2) - p), 2 * (cell(2, 0) - o)], 1)
        for i in range(k):                                          # blocks outside `sizes` never send '*'
            for q in range(1 << k):
                if q >> i & 1:
                    D[q] += D[q ^ 1 << i]
        H = np.cumsum(D, axis=2)                                    # division by 1 - z
        assert not H[:, :, -1].any() and not H[:, :, 0].any() and not (H & 1).any()
        yield arm, H[:, :, 1:-1] // 2                               # division by 2z
