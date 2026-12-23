"""Recount, over all 2^n characters, of the pairs in versuche/behauptung-d-mittel.md, section 3.

Independent of moves.cpp: trees are expanded to single leaves, l(x, .) is computed by Sankoff's
algorithm, edges are compared as splits of the leaf set.

For every common block B: cut B out of S and re-attach it at an edge of S - B whose split is also
a split of T - B.  "Distance" is the number of inner nodes of T - B between that edge and the
true place of B.  Printed: best gain (decrease of the sum over A_k(T)) for every distance.
Edges inside other blocks are listed too (moves.cpp ignores them).
"""
import numpy as np

PAIRS = [  # name, T, S, block sizes, k; n = 3k + 3
    ("radius 0", (0, ((5, (6, (3, 2))), (4, 1))), (0, (6, (5, (2, (1, (3, 4)))))), (1, 2, 2, 2, 2, 2, 1), 3),
    ("radius 1", (0, ((7, (((2, 6), 1), 3)), (4, 5))), (0, (1, (((6, 4), (5, 2)), (3, 7)))), (1, 2, 2, 2, 2, 2, 2, 2), 4),
    ("radius 5", (0, ((7, 2), ((8, (4, (3, (1, 6)))), 5))), (0, (3, (((4, 5), 8), ((1, 7), (2, 6))))), (2,) * 9, 5),
]


def expand(sizes):
    """Block i becomes a caterpillar on its own leaves."""
    out, c = [], 0
    for d in sizes:
        t = c
        for q in range(c + 1, c + d):
            t = (t, q)
        out.append(t)
        c += d
    return out


def subst(t, blocks):
    return blocks[t] if isinstance(t, int) else tuple(subst(c, blocks) for c in t)


def leafset(t):
    return frozenset([t]) if isinstance(t, int) else leafset(t[0]) | leafset(t[1])


def length(t, colour):
    """Sankoff: cost of the subtree when its root has colour 0 resp. 1."""
    def go(t):
        if isinstance(t, int):
            c = colour[t]
            return np.where(c == 0, 0, 99).astype(np.int16), np.where(c == 1, 0, 99).astype(np.int16)
        r0 = r1 = 0
        for c in t:
            a, b = go(c)
            r0, r1 = r0 + np.minimum(a, b + 1), r1 + np.minimum(b, a + 1)
        return r0, r1
    a, b = go(t)
    return np.minimum(a, b)


def remove(t, B):
    if leafset(t) == B:
        return None
    if isinstance(t, int):
        return t
    a, b = remove(t[0], B), remove(t[1], B)
    return b if a is None else a if b is None else (a, b)


def attach(t, B):
    """All ways to attach the rooted tree B, with the leaf set below the chosen edge."""
    yield (t, B), leafset(t)
    if not isinstance(t, int):
        for u, s in attach(t[0], B):
            yield (u, t[1]), s
        for u, s in attach(t[1], B):
            yield (t[0], u), s


def graph(t):
    adj, ids = {}, [10 ** 6]

    def go(t):
        if isinstance(t, int):
            adj.setdefault(t, [])
            return t
        v = ids[0]
        ids[0] += 1
        adj[v] = []
        for c in t:
            w = go(c)
            adj[v].append(w)
            adj[w].append(v)
        return v
    a, b = go(t[0]), go(t[1])
    adj[a].append(b)
    adj[b].append(a)
    return adj


def side(adj, v, p):
    return frozenset([v]) if v < 10 ** 6 else frozenset().union(*(side(adj, q, v) for q in adj[v] if q != p))


def places(T, B):
    """split of T - B  ->  distance from the true place of B."""
    adj = graph(T)
    edge = next((v, p) for v in adj for p in adj[v] if side(adj, v, p) == B)
    everything = leafset(T) - B
    dist = {}

    def walk(v, p, d):          # edge p-v lies d inner nodes away
        s = side(adj, v, p) - B
        dist[frozenset([s, everything - s])] = d
        if v >= 10 ** 6:
            for q in adj[v]:
                if q != p:
                    walk(q, v, d + 1)
    for q in adj[edge[1]]:
        if q != edge[0]:
            walk(q, edge[1], 0)
    return dist, everything


def main():
    for name, T, S, sizes, k in PAIRS:
        n = sum(sizes)
        assert n == 3 * k + 3
        blocks = expand(sizes)
        T, S = subst(T, blocks), subst(S, blocks)
        x = np.arange(2 ** (n - 1))
        colour = [(x >> i) & 1 for i in range(n)]   # last leaf always 0, hence the factor 2
        keep = length(T, colour) == k
        colour = [c[keep] for c in colour]
        total = lambda t: 2 * int(length(t, colour).sum())
        base, own = total(S), total(T)
        best, inner, anywhere = {}, {}, None
        for b in blocks:
            B = leafset(b)
            dist, rest = places(T, B)
            R = remove(S, B)
            for new, s in attach(R, b):
                gain = base - total(new)
                in_block = any(s < leafset(c) or rest - s < leafset(c) for c in blocks)
                if not in_block:
                    anywhere = gain if anywhere is None else max(anywhere, gain)
                d = dist.get(frozenset([s, rest - s]))
                if d is not None:
                    tab = inner if in_block else best
                    tab[d] = max(gain, tab.get(d, -10 ** 9))
        print(f"{name}: n={n} k={k} |A_k|={2 * int(keep.sum())}  E(S)={base - own}")
        print("   best gain by distance:", dict(sorted(best.items())))
        print("   edges inside blocks  :", dict(sorted(inner.items())))
        print("   any single block, any place:", anywhere)


main()
