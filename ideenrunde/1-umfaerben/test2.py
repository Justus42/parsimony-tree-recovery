"""Idea 3 in detail. N(i,j) = #{x : l(x,T)=i, l(x,S)=j}, colourings modulo global flip.
  diag(k): N(k-d,k) <= N(k,k+d) for d = 1..k          (raise both by d)
  cell(k): N(k,k-d) <= N(k,k+d) for d = 1..k          (stronger than the conjecture, cell by cell)
  tail(k): #{t=k, s<=k-d} <= #{t=k, s>=k+d}           (also implies the conjecture)
n <= 8: all leaf labelled S for every rooted shape of T. n = 9: one shape only, all_pairs.cpp does the rest."""
import sys, random
import numpy as np
from lib import *


def table(t, s, n):
    return np.bincount(t * n + s, minlength=n * n).reshape(n, n)


def checks(N, k):
    n = len(N)
    g = lambda i, j: int(N[i, j]) if 0 <= i < n and 0 <= j < n else 0
    diag = min(g(k, k + d) - g(k - d, k) for d in range(1, k + 1))
    cell = min(g(k, k + d) - g(k, k - d) for d in range(1, k + 1))
    tail = min(int(N[k, k + d:].sum()) - int(N[k, :max(0, k - d + 1)].sum()) for d in range(1, k + 1))
    D = sum((j - k) * g(k, j) for j in range(n))
    return D, diag, cell, tail


def shape(t):
    return 0 if isinstance(t, int) else tuple(sorted((shape(t[0]), shape(t[1])), key=repr))


def all_trees(n):
    ts = [0]
    for i in range(1, n - 1):
        def ins(u):
            yield (u, i)
            if not isinstance(u, int):
                for a in ins(u[0]): yield (a, u[1])
                for b in ins(u[1]): yield (u[0], b)
        ts = [w for t in ts for w in ins(t)]
    return ts


if __name__ == '__main__':
    T = ((((0, 1), (2, 3)), (4, 5)), 6)
    S = ((((0, 1), (4, 5)), (2, 3)), 6)
    a, b = Tree(T, 8).len, Tree(S, 8).len
    print('control n=8 k=2 (D must be -2 per half, 4 cherries):', checks(table(a, b, 8), 2))
    for n in (6, 7, 8, 9):
        ts = all_trees(n)
        lens = [Tree(t, n).len for t in ts]
        reps = {}
        for i, t in enumerate(ts):
            reps.setdefault(shape(t), i)       # rooted shapes: covers every unrooted shape
        for k in range(1, n // 2):
            r = [[], [], [], []]
            for i in reps.values():
                for j in range(len(ts)):
                    if i != j:
                        for q, v in zip(r, checks(table(lens[i], lens[j], n), k)):
                            q.append(v)
                if n == 9 and len(r[0]) > 60000: break
            print(n, k, 'in range' if n >= 3 * k + 3 else 'outside', 'pairs', len(r[0]),
                  'min D/diag/cell/tail', [min(q) for q in r], flush=True)
