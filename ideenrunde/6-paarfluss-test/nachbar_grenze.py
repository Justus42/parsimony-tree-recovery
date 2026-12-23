"""Neighbour trees with block sizes (2,2,2,m): the pair flow at level k is equivalent to a perfect placement of X^(k-2) into X^(k-1) by at most
two leaves, X^i = colourings of the rooted fourth block D with root set exactly {0} and i changes.  Necessary test for D = r copies of a small block B
on a balanced skeleton: u = sum over copies of f, where f changes by at most one per leaf (f chosen by a linear program to follow the number of changes).
Two leaves move u by at most 2, so for every interval I the sources with u in I must fit into the places with u in I +- 2.
Floating point (discrete Fourier transform); a ratio below 1 would refute, a ratio of at least 1 proves nothing."""
import sys
from itertools import product
import numpy as np
from scipy.optimize import linprog
from joint import parse, fitch, leaves


def best_f(B, amb):
    b = len(leaves(B)); X = list(product((0, 1), repeat=b)); ix = {x: i for i, x in enumerate(X)}; g = []
    for x in X:
        p, c = fitch(B, x); g.append(c + amb * (p == 3))
    g = np.array(g) - np.mean(g); A, rhs = [], []
    for x in X:
        for i in range(b):
            y = x[:i] + (1 - x[i],) + x[i + 1:]; z = np.zeros(len(X)); z[ix[x]] = 1; z[ix[y]] = -1; A.append(z); rhs.append(1)
    f = np.round(linprog(-g, A_ub=np.array(A), b_ub=rhs, bounds=[(0, b)] * len(X), method='highs').x).astype(int); return X, f - f.min()


def run(B, r, amb):
    X, f = best_f(B, amb); b = len(X[0]); m = b * r; Lt = m // 2 + 1; Lu = f.max() * r + 1
    zt = np.exp(-2j * np.pi * np.arange(Lt) / Lt)[:, None]; zu = np.exp(-2j * np.pi * np.arange(Lu) / Lu)[None, :]
    base = {p: np.zeros((Lt, Lu), complex) for p in (1, 2, 3)}
    for x, u in zip(X, f): p, c = fitch(B, x); base[p] += zt ** c * zu ** u / 2 ** b
    memo = {1: base}
    def go(r):
        if r not in memo:
            P, Q, o = go(r // 2), go(r - r // 2), {p: 0 for p in (1, 2, 3)}
            for a in P:
                for c in Q: o[a & c or a | c] = o[a & c or a | c] + P[a] * Q[c] * (1 if a & c else zt)
            memo[r] = o
        return memo[r]
    M = np.fft.ifft2(go(r)[1]).real; j = m // 3; src, snk = M[j - 1], M[j]      # level k = j+1, n = m+6 >= 3k+3
    U = np.arange(Lu); slope = (snk @ U / snk.sum() - src @ U / src.sum()); out = [m + 6, j + 1, slope, snk.sum() / src.sum()]
    cs, ck = np.concatenate(([0], np.cumsum(src))), np.concatenate(([0], np.cumsum(snk))); tot = src.sum()
    for q in (1, 2):
        lo, hi = np.meshgrid(np.arange(Lu + 1), np.arange(Lu + 1), indexing='ij'); s = cs[hi] - cs[lo]; ok = (hi > lo) & (s > 1e-7 * tot)
        k = ck[np.minimum(hi + q, Lu)] - ck[np.maximum(lo - q, 0)]; out.append((k[ok] / s[ok]).min())
    return out


if __name__ == '__main__':
    for name, B in (('cherry', '(0,1)'), ('((..)(..))', '((0,1),(2,3))'), ('caterpillar 4', '0,1,2,3'), ('caterpillar 6', '0,1,2,3,4,5'), ('((..).)((..).)', '(((0,1),2),((3,4),5))')):
        for size in (96, 384, 960):
            res = [run(parse(B), size // len(leaves(parse(B))), amb) for amb in (-1, -.5, 0, .5)]; z = max(res, key=lambda z: z[2])
            print(f'{name:16s} n={z[0]} k={z[1]} largest slope {z[2]:.3f}; |X^(k-1)|/|X^(k-2)| {z[3]:.4f}; smallest places/weight: one leaf {min(z[4] for z in res):.4f}, two leaves {min(z[5] for z in res):.4f}', flush=True)
