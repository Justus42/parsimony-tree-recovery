"""Reviewer's own recount for gemeinsame-kirsche/BERICHT.md, section 4: J, L and P+ on m <= 8 blocks, all orders in w.

Independent of step.py / blocks.py / nonneg.py:
  * change counts by Sankoff costs (min over both states at every node), not by messages;
  * counts are grouped by the set of undecided blocks, every choice of sizes 0 (absent), 1, 2 is read off afterwards;
  * sign proof in another form:  z^j u^(8-n) = w^j u^(3j+8-n), and [w^(k-j)] u^(3j+8-n) contains only factors N - 2i with the
    same N = 3k+8-n for all j.  So k! [w^k] F is one positive product times ONE integer polynomial in k (no Gamma bounds).
usage: python3 blocks8.py [largest m, default 8]
"""
import itertools
import sys
import time

import numpy as np


def grow(t, leaf):
    yield (t, leaf)
    if isinstance(t, tuple):
        for a in grow(t[0], leaf):
            yield (a, t[1])
        for b in grow(t[1], leaf):
            yield (t[0], b)


def all_trees(m):
    ts = [1]
    for leaf in range(2, m):
        ts = [s for t in ts for s in grow(t, leaf)]
    return ts                      # rooted at block 0


def sankoff(t, P):
    """Cheapest number of changes for each row of P (entries 1, -1, 0 = undecided)."""
    def rec(t):
        if not isinstance(t, tuple):
            return [np.where(P[:, t] == -1, 99, 0).astype(np.int16), np.where(P[:, t] == 1, 99, 0).astype(np.int16)]
        a, b = rec(t[0]), rec(t[1])
        return [np.minimum(a[c], a[1 - c] + 1) + np.minimum(b[c], b[1 - c] + 1) for c in (0, 1)]
    a, b = rec(t), rec(0)
    return np.minimum(a[0] + np.minimum(b[0], b[1] + 1), a[1] + np.minimum(b[1], b[0] + 1))


def edges(t, m):
    adj, cnt = {}, itertools.count(m)

    def rec(t):
        if not isinstance(t, tuple):
            return t
        a, b, v = rec(t[0]), rec(t[1]), next(cnt)
        for x in (a, b):
            adj.setdefault(v, []).append(x)
            adj.setdefault(x, []).append(v)
        return v
    v = rec(t)
    adj.setdefault(v, []).append(0)
    adj.setdefault(0, []).append(v)
    return adj


def canon(adj, m, lab):
    def rec(v, p):
        return ('L', lab[v]) if v < m else ('N',) + tuple(sorted((rec(x, v) for x in adj[v] if x != p), key=repr))
    return min(repr((lab[i], rec(adj[i][0], i))) for i in range(m))


def ff(k, j):
    r = 1
    for i in range(j):
        r *= k - i
    return r


def signs(J, n, strict):
    """Rows J: coefficients in z.  Is J(z) u^(8-n) >= 0 (> 0) in every order of w?  Returns a boolean per row (True = proved)."""
    top = J.shape[1] - 1
    Jo = J.astype(object)
    ok = np.ones(len(J), bool)
    done = np.zeros(len(J), bool)
    k, k0 = 0, max(16, n + 4)
    while True:
        while k < k0:                              # k! [w^k], exactly
            col = []
            for j in range(top + 1):
                if j > k:
                    col.append(0)
                elif j == k:
                    col.append(ff(k, k))
                else:
                    r = (3 * j + 8 - n) * ff(k, j)
                    for i in range(1, k - j):
                        r *= 3 * k + 8 - n - 2 * i
                    col.append(r)
            v = Jo @ np.array(col, dtype=object)
            ok &= np.array([x >= (1 if strict else 0) for x in v]) | done
            k += 1
        # k = k0 + x:  sum_j J_j e_j k(k-1)..(k-j+1) prod_{i=k-top}^{k-j-1} (3k+8-n-2i), i = k-q, q = j+1..top: factor k+8-n+2q
        B = np.zeros((top + 1, top + 1), dtype=object)
        for j in range(top + 1):
            p = [3 * j + 8 - n]
            for c in [k0 - i for i in range(j)] + [k0 + 8 - n + 2 * q for q in range(j + 1, top + 1)]:
                assert c > 0
                p = [(p[i] if i < len(p) else 0) * c + (p[i - 1] if i else 0) for i in range(len(p) + 1)]
            B[j, :len(p)] = p
        poly = Jo @ B
        good = np.array([all(x >= 0 for x in r) and r[0] >= strict for r in poly])
        done |= good & ok
        if (done | ~ok).all() or k0 > 800:
            return done
        k0 *= 2


def main():
    for m in range(4, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
        t0 = time.time()
        trees = all_trees(m)
        P = np.array(list(itertools.product((1, -1, 0), repeat=m)), dtype=np.int8)
        L = np.stack([sankoff(t, P) for t in trees]).astype(np.float32)
        star = ((P == 0) * (1 << np.arange(m))).sum(1)
        shapes = {}
        for a, t in enumerate(trees):
            shapes.setdefault(canon(edges(t, m), m, [0] * m), a)
        found = {'J': {}, 'L': {}, 'P+': {}}
        cases, marked, equal, zero = dict.fromkeys(found, 0), dict.fromkeys(found, 0), dict.fromkeys(found, 0), dict.fromkeys(found, 0)
        for a in shapes.values():
            adj, tl = edges(trees[a], m), L[a].astype(int)
            K = m // 2 + 1
            E = L - L[a]
            A = np.zeros((len(trees), 1 << m, K), dtype=np.int64)
            for q in range(1 << m):
                for k in range(K):
                    c = np.flatnonzero((star == q) & (tl == k))
                    if len(c):
                        A[:, q, k] = np.rint(E[:, c].sum(1)).astype(np.int64)

            def R(size):
                """R(T,S) for block sizes 0, 1, 2: one row per S."""
                n, absent = sum(size), sum(1 << i for i in range(m) if size[i] == 0)
                two = [i for i in range(m) if size[i] == 2]
                D = np.zeros((len(trees), K + len(two) + 1), dtype=np.int64)
                for r in range(len(two) + 1):
                    for c in itertools.combinations(two, r):
                        D[:, r:r + K] += A[:, absent + sum(1 << i for i in c)] << r
                H = np.cumsum(D, 1)                # Delta/(1-z)
                assert not H[:, 0].any() and not H[:, -1].any() and not (H & 1).any()
                return H[:, 1:] >> 1

            seen = set()
            other = np.arange(len(trees)) != a
            jobs = [('P+', ())]
            jobs += [('J', (i, j)) for i in range(m) for j in range(i) if adj[i][0] == adj[j][0]] + [('L', (i,)) for i in range(m)]
            for kind, mark in jobs:
                rest = [i for i in range(m) if i not in mark]
                for s in itertools.product((1, 2), repeat=len(rest)):
                    size = [{'J': 1, 'L': 2, 'P+': 0}[kind]] * m
                    for i, d in zip(rest, s):
                        size[i] = d
                    key = (kind, canon(adj, m, [size[i] + (10 if i in mark else 0) for i in range(m)]))
                    if key in seen:
                        continue
                    seen.add(key)
                    n = sum(size)
                    X = R(size)
                    if kind != 'P+':
                        small = list(size)
                        for i in mark:
                            small[i] = 0
                        Y = R(small)
                        W = max(X.shape[1], Y.shape[1] + 1)
                        G = np.zeros((len(X), W), dtype=np.int64)
                        G[:, :X.shape[1]] += X
                        G[:, :Y.shape[1]] -= Y
                        G[:, 1:Y.shape[1] + 1] -= 2 * Y        # u^2 = 1 + 2z
                        equal[kind] += int((~Y[other].any(1)).sum())
                        X = G
                    X = X[other]
                    marked[kind] += 1
                    cases[kind] += len(X)
                    zero[kind] += int((~X.any(1)).sum())
                    U, first = np.unique(X, axis=0, return_index=True)
                    f = found[kind].setdefault(n, {})
                    for row, b in zip(U, first):
                        f.setdefault(tuple(np.trim_zeros(row, 'b').tolist()), (a, int(b), tuple(size)))
        for kind in found:
            bad, polys = [], 0
            for n, f in found[kind].items():
                rows = list(f)
                polys += len(rows)
                W = max(1, max(map(len, rows)))
                ok = signs(np.array([r + (0,) * (W - len(r)) for r in rows], dtype=np.int64).reshape(len(rows), W), n, kind == 'P+')
                bad += [(n, r, f[r][2]) for r, g in zip(rows, ok) if not g]
            print('%-2s m = %d: %d sized trees T, %d cases, %d polynomials, zero %d, smaller pair equal %d, NOT PROVED %d %s'
                  % (kind, m, marked[kind], cases[kind], polys, zero[kind], equal[kind], len(bad), bad[:3] if bad else ''), flush=True)
        print('   (%d s)' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
