"""Reviewer's program for pull request 170. Own code, nothing is taken from the repository.

For pairs T, S with the same n leaves such that {i, j} is a cherry of T, not of S, and T = S after removing i and j:
is the coefficient of z^k in (1+2z)^a Delta(T,S) positive for all k >= 1, a >= 0 with n + 2a >= 3k + 3?
Delta(T,S) = sum over all 2^n characters x of z^l(x,T) * (l(x,S) - l(x,T)).

Pairs are found in two independent ways, and the two lists are compared:
  A  among ALL pairs of trees, by the definition: remove i, j, smooth vertices of degree 2, compare the splits;
  B  by construction: a tree R without i, j; the cherry on an edge of R; i and j inserted one by one elsewhere.
Scores: minimum over all states of the inner vertices (Sankoff's recursion), and for n <= 7 also literally over all 2^(n-2) states.
Without loss of generality i = n-2, j = n-1 (renaming the leaves), and R runs over one tree of every shape for n > 8.

Usage: python3 -I pr-170.py 12
"""
import sys, time
from math import comb
import numpy as np


def insert(t, e, x, new):
    """Subdivide edge e of the edge list t by the vertex `new` and hang x there."""
    a, b = t[e]
    return t[:e] + t[e + 1:] + [(a, new), (new, b), (new, x)]


def trees(leaves, inner):
    ts = [[(leaves[0], leaves[1])]]
    for m, x in enumerate(leaves[2:]):
        ts = [insert(t, e, x, inner + m) for t in ts for e in range(len(t))]
    return ts


def adjacency(t):
    adj = {}
    for a, b in t:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    return adj


def splits(t, n):
    """The set of splits, each as the side that does not contain leaf 0; vertices < n are leaves."""
    adj, out = adjacency(t), set()
    def down(v, p):
        s = 1 << v if v < n else 0
        for w in adj[v]:
            if w != p:
                s |= down(w, v)
        out.add(s)
        return s
    (nb,) = adj[0]
    down(nb, 0)
    return frozenset(out)


def remove(t, gone, n):
    adj = adjacency(t)
    for x in gone:
        (p,) = adj.pop(x)
        adj[p].discard(x)
        if p >= n and len(adj[p]) == 2:
            a, b = adj.pop(p)
            adj[a].discard(p); adj[b].discard(p)
            adj[a].add(b); adj[b].add(a)
    return [(a, b) for a in adj for b in adj[a] if a < b]


def is_cherry(t, i, j, n):
    adj = adjacency(t)
    (p,), (q,) = adj[i], adj[j]
    return p == q and p >= n


def score_table(t, n):
    """l(x, t) for all characters x, by Sankoff's recursion from leaf 0."""
    adj = adjacency(t)
    x = np.arange(1 << n)
    def cost(v, p):
        if v < n:
            b = (x >> v) & 1
            c = [np.where(b == s, 0, 99).astype(np.int16) for s in (0, 1)]
        else:
            c = [np.zeros(1 << n, np.int16), np.zeros(1 << n, np.int16)]
        for w in adj[v]:
            if w != p:
                d = cost(w, v)
                c = [c[s] + np.minimum(d[s], d[1 - s] + 1) for s in (0, 1)]
        return c
    c = cost(0, None)
    return np.minimum(*c)


def score_literal(t, n):
    inner = sorted({v for e in t for v in e if v >= n})
    pos = {v: n + r for r, v in enumerate(inner)} | {v: v for v in range(n)}
    g = np.arange(1 << (n + len(inner)))
    c = sum((((g >> pos[a]) ^ (g >> pos[b])) & 1) for a, b in t)
    return c.reshape(-1, 1 << n).min(axis=0)


def delta(tt, ts, n):
    return [int(v) for v in np.bincount(tt, weights=(ts - tt).astype(float), minlength=n)[:n]]


def coeff(D, k, a):
    return sum(D[m] * comb(a, k - m) * 2 ** (k - m) for m in range(min(len(D), k + 1)))


def check(D, n, K, shift=3):
    """Number of (k, a) with a value <= 0, and the smallest value. a: the smallest four in the range."""
    bad, low = 0, None
    for k in range(1, K + 1):
        a0 = max(0, -((n - 3 * k - shift) // 2))
        for a in range(a0, a0 + 4):
            v = coeff(D, k, a)
            low = v if low is None else min(low, v)
            bad += v <= 0
    return bad, low


def shapes(ts, n):
    seen, out = set(), []
    for t in ts:
        adj = adjacency(t)
        def canon(v, p):
            return "(" + "".join(sorted(canon(w, v) for w in adj[v] if w != p)) + ")"
        c = min(canon(v, None) for v in adj)
        if c not in seen:
            seen.add(c); out.append(t)
    return out


def shapes_grow(leaves, inner):
    """One tree of every shape, grown leaf by leaf."""
    ts = [[(leaves[0], leaves[1])]]
    for m, x in enumerate(leaves[2:]):
        ts = shapes([insert(t, e, x, inner + m) for t in ts for e in range(len(t))], None)
    return ts


def construct(R, i, j, v):
    """All T and all S over R: T with the cherry on an edge, S with i, j inserted one by one, not as a cherry."""
    Ts, Ss = [], []
    for e in range(len(R)):
        t1 = insert(R, e, i, v)
        Ts.append(insert(t1, len(t1) - 1, j, v + 1))            # on the pendant edge of i: a cherry
        for f in range(len(t1) - 1):
            Ss.append(insert(t1, f, j, v + 1))
    return Ts, Ss


def main(top):
    for n in range(4, top + 1):
        t0 = time.time()
        i, j = n - 2, n - 1
        K = 60 if n <= 9 else 40
        rest = list(range(n - 2))
        pairs, bad, low, out2, out1, classes = 0, 0, None, 0, 0, set()
        Rs = trees(rest, n) if n <= 8 else shapes_grow(rest, n)
        listB = set()
        for R in Rs:
            Ts, Ss = construct(R, i, j, n + len(rest))
            for t in Ts: assert is_cherry(t, i, j, n)
            seenS = {}
            for s in Ss:
                assert not is_cherry(s, i, j, n)
                seenS.setdefault(splits(s, n), s)
            tabS = {q: score_table(s, n) for q, s in seenS.items()}
            for t in Ts:
                tt, qt = score_table(t, n), splits(t, n)
                if n <= 7:
                    assert (tt == score_literal(t, n)).all()
                for q, ts in tabS.items():
                    pairs += 1
                    if n <= 7: listB.add((qt, q))
                    classes.add(tuple(delta(tt, ts, n)))
            if n <= 7:
                for q, s in seenS.items(): assert (tabS[q] == score_literal(s, n)).all()
        for D in classes:
            b, l = check(D, n, K)
            bad += b
            low = l if low is None else min(low, l)
            out2 += check(D, n, 30, 2)[0]; out1 += check(D, n, 30, 1)[0]
        text = ""
        if n <= 7:                                               # A: by the definition, all pairs of trees
            allt = trees(list(range(n)), n)
            qs = [(splits(t, n), is_cherry(t, i, j, n), splits(remove(t, (i, j), n), n)) for t in allt]
            listA = {(a[0], b[0]) for a in qs if a[1] for b in qs if not b[1] and a[2] == b[2]}
            assert listA == listB
            text = f"; same list from all {len(allt)}^2 pairs by definition"
        print(f"n={n}: {len(Rs)} trees R, {pairs} pairs, {len(classes)} different Delta; k <= {K}: values <= 0: {bad}, smallest {low}; "
              f"outside the range (k <= 30): {out2} with 3k+2, {out1} with 3k+1{text}  [{time.time() - t0:.0f} s]", flush=True)


main(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
