"""Chunked evaluation for large state files (n = 10): same quantities as ana.py / kegel.py, without object arrays.

Every feature is a sum of raw blocks (D, E0, E1, Q, Qo) convolved with a short polynomial; a range functional applied to
a convolution is a matrix on the raw block.  Values in long double, then the same tolerance as ana.py.
"""
import struct, sys
import numpy as np
import lesen

TOL = 1e-14
# feature -> list of (block, multiplier polynomial, scale exponent: divide by 2^(n-4) if 1)
FEAT = {
    'D': [('D', [1], 0)],
    'E': [('E0', [1], 0), ('E1', [0, 1], 0)],
    'L': [('D', [1], 0), ('E0', [-2, -2], 0), ('E1', [-1, -3], 0)],
    'PD': [('E0', [1, 2], 0), ('E1', [1, 2], 0)],
    'ZD': [('E0', [0, 1], 0), ('E1', [0, 1], 0)],
    'DQ': [('Q', [0, 2, -2], 1)],
    'PQ': [('Qo', [0, 8, 8, -16], 1)],
    'ZQ': [('Qo', [0, 0, 8, -8], 1)],
    'J': [('D', [1], 0), ('E0', [-1, -2], 0), ('E1', [-1, -2], 0)],      # J* step D - PD = E + L
    'JQ': [('Q', [0, 2, -2], 1), ('Qo', [0, -8, -8, 16], 1)],           # DQ - PQ
    'QN': [('Qn', [0, 2, -2], 1)],                                       # new quartets (contain i or j)
    'QA': [('Q', [0, 2, -2], 1), ('Qn', [0, -2, 2], 1), ('Qo', [0, -8, -8, 16], 1)],  # change of the old quartets
}


def blocks_of(n):
    return {'D': (0, n + 1), 'E0': (n + 1, 2 * n), 'E1': (2 * n, 3 * n - 1), 'Q': (3 * n - 1, 4 * n), 'Qo': (4 * n, 5 * n + 1), 'Qn': (5 * n + 1, 6 * n + 2)}


def func_matrix(n, deg):
    rows, names = lesen.range_matrix(n, deg, 3 * n)
    B = np.array([[np.longdouble(x) / np.longdouble(max(abs(y) for y in r) or 1) for x in r] for r in rows], dtype=np.longdouble)
    return B, names


def feature_mats(n):
    deg = n + 4
    B, names = func_matrix(n, deg)
    bl = blocks_of(n)
    mats = {}
    for f, parts in FEAT.items():
        m = {}
        for blk, poly, sc in parts:
            a, b = bl[blk]
            M = np.zeros((b - a, B.shape[0]), dtype=np.longdouble)
            for j in range(b - a):
                for l, s in enumerate(poly):
                    if s and j + l < deg:
                        M[j] += s * B[:, j + l]
            if sc:
                M /= np.longdouble(2) ** (n - 4)
            m[blk] = m.get(blk, 0) + M
        mats[f] = m
    return mats, names


def chunks(fn, size=200000):
    with open(fn, 'rb') as f:
        n, ln = struct.unpack('ii', f.read(8))
        (cnt,) = struct.unpack('q', f.read(8))
        done = 0
        while done < cnt:
            k = min(size, cnt - done)
            raw = np.frombuffer(f.read(8 * k * (ln + 2)), dtype=np.int64).reshape(k, ln + 2)
            yield n, done, raw[:, 0], raw[:, 1], raw[:, 2:]
            done += k


def values(v, mats, n, feats):
    bl = blocks_of(n)
    out = {}
    for f in feats:
        val = 0
        scl = 0
        for blk, M in mats[f].items():
            a, b = bl[blk]
            R = v[:, a:b].astype(np.longdouble)
            val = val + R @ M
            scl = scl + np.abs(R) @ np.abs(M)
        val[np.abs(val) <= TOL * scl] = 0
        out[f] = val
    return out
