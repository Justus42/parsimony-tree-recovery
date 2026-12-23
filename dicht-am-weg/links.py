"""The same links as model.all_links, but computed with numpy for all S_j at once (needed for w = 4).
Everything stays far below 2^53, so the float weights in bincount are exact integers."""
import itertools
import numpy as np
from model import MSG, REP, block, cls, evaluate, join, trees

CLS = np.array([[cls(u, v) for v in MSG] for u in MSG])
JOIN1 = np.array([[join(a, b)[1] for b in MSG] for a in MSG])
U = np.array([MSG.index(u) for u, v in REP])
V = np.array([MSG.index(v) for u, v in REP])


def shape(t):
    """tree up to renaming the blocks (label 0, the port, stays marked)"""
    if isinstance(t, int):
        return "0" if t == 0 else "x"
    return "(" + "".join(sorted((shape(t[0]), shape(t[1])))) + ")"


def tables(w):
    tr = trees(list(range(w + 1)))
    out = np.zeros((len(tr), 3, 3**w), int)
    cost = np.zeros_like(out)
    for i, t in enumerate(tr):
        for p in range(3):
            for j, ms in enumerate(itertools.product(MSG, repeat=w)):
                u, c = evaluate(t, (MSG[p],) + ms)
                out[i, p, j], cost[i, p, j] = MSG.index(u), c
    return tr, out, cost


def block_moments(sizes):
    m = np.array([[1], [0], [0]])
    for d in sizes:
        b = np.array(block(d)).T
        m = np.array([np.outer(m[0], b[0]).ravel(),
                      (np.outer(m[1], b[0]) + np.outer(m[0], b[1])).ravel(),
                      (np.outer(m[2], b[0]) + 2 * np.outer(m[1], b[1]) + np.outer(m[0], b[2])).ravel()])
    return m


def links(w):
    """yields (sizes, index of T_j, matrices [S, 10, 10], moments [S, d, 2, 10]) for one T_j per shape,
    all S_j and all sizes in {1, 2, 3}; moments are theta W and theta^2 W, right block d = 1, 2, 3"""
    tr, out, cost = tables(w)
    first = {}
    for i, t in enumerate(tr):
        first.setdefault(shape(t), i)
    N, K = len(tr), 3**w
    right = [np.array(block(d)) for d in (1, 2, 3)]
    pos = (np.arange(N)[:, None, None] * 25 + np.arange(5)[None, :, None])
    for sizes in itertools.product((1, 2, 3), repeat=w):
        m = block_moments(sizes)
        for a in first.values():
            xT, eT = out[a][U], cost[a][U]                   # [5, K]
            k = CLS[xT[None], out[:, V]]                     # [N, 5, K]
            idx = (pos + 5 * k).ravel()
            M = np.zeros((N, 10, 10), np.int64)

            def add(weight):
                x = np.bincount(idx, np.broadcast_to(weight, (N, 5, K)).ravel(), 25 * N)
                return np.rint(x).astype(np.int64).reshape(N, 5, 5)

            M[:, :5, :5] = M[:, 5:, 5:] = add(np.broadcast_to(m[0], (5, K)))
            M[:, 5:, :5] = add(m[1] + 3 * eT * m[0])
            mom = np.zeros((N, 3, 2, 10), np.int64)
            for r in range(3):
                W = cost[:, V] + JOIN1[out[:, V], r] - (cost[a][V] + JOIN1[out[a][V], r])[None]
                s = 3 * (eT + JOIN1[xT, r])
                for di in range(3):
                    b = right[di][r]
                    if not b.any():
                        continue
                    k0 = m[0] * b[0]
                    k1 = m[1] * b[0] + m[0] * b[1]
                    k2 = m[2] * b[0] + 2 * m[1] * b[1] + m[0] * b[2]
                    q1, q2 = k1 + s * k0, k2 + 2 * s * k1 + s * s * k0
                    mom[:, di, 0, :5] += (W * q1).sum(2)
                    mom[:, di, 0, 5:] += (W * k0).sum(2)
                    mom[:, di, 1, :5] += (W * q2).sum(2)
                    mom[:, di, 1, 5:] += 2 * (W * q1).sum(2)
            yield sizes, a, M, mom
