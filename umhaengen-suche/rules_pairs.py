"""rules_pairs.py < pairs ("k sizes T S")   the rules of rules.py on single larger pairs, exact integers.

Prints E(S), the gain of the best regrafting and the best gain under each rule (n * E / |A_k|; > 0 = rule works)."""
import sys
from itertools import combinations, product
from math import comb
import numpy as np
from improve_moves import regraftings
sys.path.insert(0, "../gegensuche")
from blocks import _mul, block, splits  # noqa


def tables(z, k):
    m = len(z)
    st = np.array([c for c in product((1, 2, 3), repeat=m) if next((x for x in c if x < 3), 0) == 1
                   and all(x < 3 or y > 1 for x, y in zip(c, z))], np.uint8).T
    P = np.zeros((k + 1, st.shape[1]), np.int64); P[0] = 1
    for i in range(m):
        new = np.zeros_like(P)
        for kind in (0, 1):
            at = (st[i] == 3) == bool(kind)
            for a, c in enumerate(block(z[i])[kind]):
                if c and a <= k:
                    new[a:, at] += c * P[:k + 1 - a, at]
        P = new
    return st, P


def cost(t, st):
    def go(u):
        if isinstance(u, int):
            return st[u], 0
        (a, c), (b, d) = go(u[0]), go(u[1])
        x = a & b
        return np.where(x, x, 3), c + d + (x == 0)
    (a, c), (b, d) = go(t[0]), go(t[1])
    return c + d + ((a & b) == 0)


def quartets(t, m, z):
    x = splits(t)
    n = np.zeros((comb(m, 4),), np.int8)
    q = np.array(list(combinations(range(m), 4)))
    for y in x:
        v = np.array([(y >> i) & 1 for i in range(m)])[q]
        two = v.sum(axis=1) == 2
        n[two] = np.where(v[two, 0] == v[two, 1], 1, np.where(v[two, 0] == v[two, 2], 2, 3))
    return n, np.prod(np.array(z)[q], axis=1)


for line in sys.stdin:
    k, z, t, s = line.split()
    k, z, t, s = int(k), tuple(map(int, z.split(","))), eval(t), eval(s)
    m, n = len(z), sum(z)
    st, P = tables(z, k)
    lt = cost(t, st)
    w = np.where(lt <= k, P[np.clip(k - lt, 0, k), np.arange(st.shape[1])], 0)
    keep = w > 0
    st, w, lt = st[:, keep], w[keep], lt[keep]
    A = (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k
    unit = 2 * n / A
    E = lambda x: int(cost(x, st) @ w)
    qt, qw = quartets(t, m, z)
    qs = quartets(s, m, z)[0]
    e0, seen, rows = E(s), {}, []
    base = (qs == qt)
    for r, c, d in regraftings(s, m):
        key = frozenset(splits(r))
        if key not in seen:
            q = quartets(r, m, z)[0] == qt
            seen[key] = (e0 - E(r), int(q.sum()) - int(base.sum()), int((q * qw).sum()) - int((base * qw).sum()))
        rows.append((*seen[key], c, d))
    R = np.array(rows)
    best = lambda mask: f"{R[mask, 0].max() * unit:.4f}" if mask.any() else "-"
    print(f"k={k} n={n} m={m} E={(e0 - int(lt @ w)) * unit:.4f} best={best(R[:, 0] > -10**9)} one-block={best(R[:, 3] == 1)} "
          f"quartets+={best(R[:, 1] > 0)} leafquartets+={best(R[:, 2] > 0)} one-block,quartets+={best((R[:, 3] == 1) & (R[:, 1] > 0))} "
          f"NNI={best(R[:, 4] == 1)} two-edges={best(R[:, 4] <= 2)} | {','.join(map(str, z))}", flush=True)
