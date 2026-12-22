"""End-to-end test of the balance lemma on real tree pairs: every step of the proof, character by character, floating point.

For random T, S and the tables k = 2, 3, 4 at their smallest n (and n + 1): the charges on all flips sum to <= 0, no character receives
more flow than the flow lemma allows, the drift bound holds pointwise, and sum_{t=k}(s - k) >= eps * #{t < k <= s}.
usage: python3 check_balance.py [pairs]
"""
import os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '..', 'nachbarweg'), HERE]
from blocklib import tree_cost  # noqa: E402
from check_tables import Table  # noqa: E402


def random_tree(n, rng):
    ts = list(range(n))
    while len(ts) > 2:
        i, j = sorted(rng.choice(len(ts), 2, replace=False))
        b = ts.pop(j); a = ts.pop(i); ts.append((a, b))
    return tuple(ts)


def swap(T, x, y):
    return (y if T == x else x if T == y else T) if isinstance(T, int) else tuple(swap(c, x, y) for c in T)


def test(z, k, n, T, S):
    N = 1 << (n - 1); Q = z.Q
    st = 1 + ((np.arange(N)[:, None] >> np.arange(n)) & 1).astype(np.int8)
    t, s = tree_cost(T, st).astype(int), tree_cost(S, st).astype(int)
    m = n // 2 + 1
    tab = np.zeros((5, m + 1, m + 1))
    for a in range(1, m + 1):
        for b in range(1, m + 1): tab[:, a, b] = z.at(a - k, b - k)
    lam, al, be = tab[:3, t, s] / k / Q
    f, h = tab[3:, t, s] / Q
    charge, got_f, got_h = np.zeros(N), np.zeros(N), np.zeros(N)
    ut, us = np.zeros(N), np.zeros(N)
    nb = []
    for i in range(n):
        y = np.arange(N) ^ (1 << i)
        y = np.where(y >= N, (2 * N - 1) ^ y, y); nb.append(y)
        ut += t[y] > t; us += s[y] > s
    con = t == 0
    for y in nb:
        charge += np.where(con, 0, lam + al * (t[y] - t) + be * (s[y] - s))
        up = (t[y] > t) & (f > 0); np.add.at(got_f, y[up], (f / np.maximum(ut, 1))[up])
        up = (s[y] > s) & (h > 0); np.add.at(got_h, y[up], (h / np.maximum(us, 1))[up])
    assert charge.sum() <= 1e-6 * N
    assert abs(got_f.sum() - f.sum()) < 1e-6 * N and abs(got_h.sum() - h.sum()) < 1e-6 * N      # everything sent arrives
    g = np.array([z.g(v - k) for v in range(m + 1)]) / Q
    cap = np.where(t == k, s - k, 0) + g[t] - g[s] - z.eps / Q * ((t < k) & (s >= k))
    x = (cap + f + h + charge - got_f - got_h)[~con]
    assert x.min() >= -1e-9, x.min()                                                           # pointwise, actual values
    P, c = int((s - k)[t == k].sum()), int(((t < k) & (s >= k)).sum())
    assert P >= z.eps / Q * c and c > 0
    return 2 * P, 2 * c


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    for k, reps in ((2, 40), (3, 12), (4, 2)):
        z = Table(os.path.join(HERE, 'tabellen', 'k%02d.json' % k))
        for n in (z.n, z.n + 1) if k < 4 else (z.n,):
            out = []
            for r in range(int(sys.argv[1]) if len(sys.argv) > 1 else reps):
                T = random_tree(n, rng)
                S = random_tree(n, rng) if r % 2 else swap(T, *map(int, rng.choice(n, 2, replace=False)))
                if (tree_cost(T, 1 + ((np.arange(1 << n - 1)[:, None] >> np.arange(n)) & 1).astype(np.int8)) ==
                        tree_cost(S, 1 + ((np.arange(1 << n - 1)[:, None] >> np.arange(n)) & 1).astype(np.int8))).all(): continue
                out.append(test(z, k, n, T, S))
            print('k = %d, n = %d: %d pairs fine, smallest margin %d' % (k, n, len(out), min(o[0] for o in out)), flush=True)
