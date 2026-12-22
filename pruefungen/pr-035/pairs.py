"""Independent check of the pair lists in sieben-bloecke/ (reviewer's program, does not import pairs.py or blocklib.py).

usage: python3 pairs.py DIR_WITH_PAIR_FILES [OUTDIR]
Trees are built by inserting leaves into edges and stored as sets of nontrivial splits.  Orbits of ordered pairs (T,S) without a
common cherry under all relabellings are found by spreading minimal labels over all pairs, and counted a second time with Burnside's lemma.
"""
import sys
from math import factorial

import numpy as np


def insertion_trees(m):
    """all unrooted binary trees on m leaves as edge lists, leaves 0..m-1, by inserting leaf j into every edge"""
    trees = [[(0, m), (1, m), (2, m)]]
    for j in range(3, m):
        new, v = [], m + j - 2
        for t in trees:
            for i, (a, b) in enumerate(t):
                new.append(t[:i] + t[i + 1:] + [(a, v), (v, b), (j, v)])
        trees = new
    return trees


def splitset(edges, m):
    nb = {}
    for a, b in edges:
        nb.setdefault(a, []).append(b)
        nb.setdefault(b, []).append(a)
    out = set()

    def below(v, p):
        if v < m:
            r = 1 << v
        else:
            r = 0
            for w in nb[v]:
                if w != p:
                    r |= below(w, v)
        if 2 <= bin(r).count("1") <= m - 2:
            out.add(r)
        return r
    below(nb[0][0], 0)  # sides without leaf 0
    return frozenset(out)


def act(s, p, m):
    full, out = (1 << m) - 1, []
    for a in s:
        r = sum(1 << p[i] for i in range(m) if a >> i & 1)
        out.append(full ^ r if r & 1 else r)
    return frozenset(out)


def cherries(s, m):
    full, r = (1 << m) - 1, set()
    for a in s:
        c = bin(a).count("1")
        if c == 2:
            r.add(a)
        if c == m - 2:
            r.add(full ^ a)
    return r


def cycle_types(n, mx=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, mx or n), 0, -1):
        for r in cycle_types(n - a, a):
            yield (a,) + r


def burnside(sp, index, che, m):
    total = 0
    for ct in cycle_types(m):
        p, i, size = [0] * m, 0, factorial(m)
        for c in ct:
            for j in range(c):
                p[i + j] = i + (j + 1) % c
            i += c
        for c in set(ct):
            size //= c ** ct.count(c) * factorial(ct.count(c))
        fix = [i for i, s in enumerate(sp) if index[act(s, p, m)] == i]
        f = che[fix]
        total += size * sum(int(((f & x) == 0).sum()) for x in f)
    assert total % factorial(m) == 0
    return total // factorial(m)


def parse(tokens, m):
    """postfix -> split set; also checks that the tree is binary with every leaf once"""
    st, out = [], set()
    full = (1 << m) - 1
    leaves = [t for t in tokens if t >= 0]
    assert sorted(leaves) == list(range(m)) and len(tokens) == 2 * m - 1
    for t in tokens:
        if t >= 0:
            st.append(1 << t)
        else:
            b, a = st.pop(), st.pop()
            st.append(a | b)
            r = a | b
            r = full ^ r if r & 1 else r
            if 2 <= bin(r).count("1") <= m - 2:
                out.add(r)
    assert len(st) == 1 and len(out) == m - 3
    return frozenset(out)


def edges_to_postfix(edges, m):
    nb = {}
    for a, b in edges:
        nb.setdefault(a, []).append(b)
        nb.setdefault(b, []).append(a)

    def f(v, p):
        if v < m:
            return [v]
        x, y = [w for w in nb[v] if w != p]
        return f(x, v) + f(y, v) + [-1]
    return [0] + f(nb[0][0], 0) + [-1]


def main():
    folder = sys.argv[1]
    for m in range(4, 9):
        tr = insertion_trees(m)
        sp = [splitset(t, m) for t in tr]
        index = {s: i for i, s in enumerate(sp)}
        N = len(sp)
        assert len(index) == N
        # every unordered pair of blocks gets one bit
        bit = {(1 << a) | (1 << b): 1 << i for i, (a, b) in enumerate((a, b) for a in range(m) for b in range(a))}
        che = np.array([sum(bit[c] for c in cherries(s, m)) for s in sp], dtype=np.int64)
        b = burnside(sp, index, che, m)
        if m == 8:
            print(f"m=8: {N} trees, {b} orbits by Burnside")
            continue
        gens = [[1, 0] + list(range(2, m)), list(range(1, m)) + [0]]
        perm = [np.array([index[act(s, g, m)] for s in sp]) for g in gens]
        T, S = np.nonzero((che[:, None] & che[None, :]) == 0)
        node = T * N + S
        lab = np.arange(N * N)
        while True:  # smallest label along the generators until nothing changes: then labels are constant on orbits
            old = lab[node]
            for g in perm:
                to = g[T] * N + g[S]
                low = np.minimum(lab[node], lab[to])
                lab[node] = low
                lab[to] = np.minimum(lab[to], low)
            if (old == lab[node]).all():
                break
        assert all((lab[node] == lab[g[T] * N + g[S]]).all() for g in perm)
        orbits = np.unique(lab[node])
        msg = f"m={m}: {N} trees, {len(node)} ordered pairs without common cherry, {len(orbits)} orbits by label spreading, {b} by Burnside"
        if m >= 5:
            hit = []
            for line in open(f"{folder}/pairs_{m}.txt"):
                l, r = line.split("|")
                i, j = index[parse([int(x) for x in l.split()], m)], index[parse([int(x) for x in r.split()], m)]
                assert che[i] & che[j] == 0
                hit.append(lab[i * N + j])
            ok = len(hit) == len(set(hit)) and set(hit) == set(orbits)
            msg += f"; file has {len(hit)} lines, exactly one per orbit: {ok}"
        print(msg, flush=True)
        if len(sys.argv) > 2:
            _, first = np.unique(lab[node], return_index=True)
            with open(f"{sys.argv[2]}/own_{m}.txt", "w") as f:
                for i in first:
                    print(*edges_to_postfix(tr[T[i]], m), "|", *edges_to_postfix(tr[S[i]], m), file=f)


if __name__ == "__main__":
    main()
