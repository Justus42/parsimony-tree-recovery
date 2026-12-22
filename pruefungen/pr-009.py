#!/usr/bin/env python3
"""Independent count for the review of pull request 9 (written without looking at nachrechnung/).

It reads the fields of the Lean structure `PhyloTree` literally and enumerates every graph and every leaf
map that satisfies them, for small vertex sets. Usage: python3 pr-009.py   (standard library only)
"""
from itertools import combinations, permutations, product
from math import comb, factorial


def is_tree(m, adj):
    """`SimpleGraph.IsTree`: nonempty, connected, no cycle. Cycle test by leaf stripping, not by counting edges."""
    if m == 0:
        return False
    seen, stack = {0}, [0]
    while stack:
        for w in adj[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    if len(seen) != m:
        return False
    rest = {v: set(adj[v]) for v in range(m)}
    while True:
        low = [v for v in rest if len(rest[v]) <= 1]
        if not low:
            return not rest
        for v in low:
            for w in rest.pop(v):
                rest[w].discard(v)


def adjacency(m, edges):
    adj = [set() for _ in range(m)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def models(n, m):
    """All (adj, leaf) on the vertex set Fin m with labels Fin n that satisfy all fields of `PhyloTree`."""
    pairs = list(combinations(range(m), 2))
    for mask in range(1 << len(pairs)):
        adj = adjacency(m, [e for i, e in enumerate(pairs) if mask >> i & 1])
        low = [v for v in range(m) if len(adj[v]) <= 1]
        # mem_range_leaf_iff and leaf_injective: leaf is a bijection onto the vertices of degree <= 1
        if len(low) != n or any(len(adj[v]) not in (0, 1, 3) for v in range(m)) or not is_tree(m, adj):
            continue
        for leaf in permutations(low):
            yield adj, leaf


def same(a, b):
    """`PhyloTree.Same`, literally: some bijection keeps adjacency both ways and every label."""
    (adj, leaf), (adj2, leaf2) = a, b
    m = len(adj)
    if m != len(adj2):
        return False
    inner = [v for v in range(m) if v not in leaf]
    inner2 = [v for v in range(m) if v not in leaf2]
    if len(inner) != len(inner2):
        return False
    for image in permutations(inner2):
        phi = dict(zip(leaf, leaf2)) | dict(zip(inner, image))
        if all({phi[w] for w in adj[v]} == adj2[phi[v]] for v in range(m)):
            return True
    return False


def splits(tree):
    """The label splits of all edges: a second, independent criterion for equality (Buneman)."""
    adj, leaf = tree
    label = {v: x for x, v in enumerate(leaf)}
    out = set()
    for u in range(len(adj)):
        for v in adj[u]:
            side, stack, seen = set(), [v], {u, v}
            while stack:
                w = stack.pop()
                if w in label:
                    side.add(label[w])
                for z in adj[w] - seen:
                    seen.add(z)
                    stack.append(z)
            out.add(frozenset(side))
    return frozenset(out)


def shapes(n):
    """All binary trees with leaves 0..n-1 by attaching leaf after leaf to every edge."""
    if n == 1:
        return [([set()], (0,))]
    trees = [[(0, 1)]]  # leaves as 0..n-1, inner vertices as n, n+1, ...
    for x in range(2, n):
        new = n + x - 2
        trees = [[f for f in t if f != e] + [(e[0], new), (e[1], new), (x, new)] for t in trees for e in t]
    return [(adjacency(max(2 * n - 2, 1), t), tuple(range(n))) for t in trees]


def scores_by_definition(tree):
    """`score` for all characters, literally: the minimum of `changes g` over ALL g : V -> Bool."""
    adj, leaf = tree
    m, n = len(adj), len(leaf)
    edges = [(u, v) for u in range(m) for v in adj[u] if u < v]
    best = [None] * (1 << n)
    for g in range(1 << m):
        ch = sum((g >> u ^ g >> v) & 1 for u, v in edges)
        f = sum((g >> v & 1) << x for x, v in enumerate(leaf))
        if best[f] is None or ch < best[f]:
            best[f] = ch
    return best


def fitch_planes(tree):
    """The same numbers by Fitch's algorithm, rooted at leaf 0, for all characters at once: bit f of
    planes[i] is binary digit i of the score of character f."""
    adj, leaf = tree
    n = len(leaf)
    size = 1 << n
    full = (1 << size) - 1
    where = {v: x for x, v in enumerate(leaf)}

    def column(x):  # bit f of the result is bit x of f
        block, width = ((1 << (1 << x)) - 1) << (1 << x), 2 << x
        while width < size:
            block |= block << width
            width *= 2
        return block

    unions = []

    def walk(v, parent):
        if v in where:
            c = column(where[v])
            return full ^ c, c
        (a0, a1), (b0, b1) = [walk(w, v) for w in adj[v] if w != parent]
        empty = full ^ (a0 & b0 | a1 & b1)
        unions.append(empty)
        return a0 & b0 | empty, a1 & b1 | empty

    if n == 1:
        return []
    (neighbour,) = adj[leaf[0]]
    s0, s1 = walk(neighbour, leaf[0])
    c = column(0)
    unions.append(full ^ (s0 & (full ^ c) | s1 & c))
    planes = []
    for carry in unions:
        for i in range(len(planes)):
            planes[i], carry = planes[i] ^ carry, planes[i] & carry
        if carry:
            planes.append(carry)
    return planes


def scores_by_fitch(tree):
    planes = fitch_planes(tree)
    return [sum((p >> f & 1) << i for i, p in enumerate(planes)) for f in range(1 << len(tree[1]))]


def shape_name(tree):
    """Name of the tree without its labels."""
    adj, leaf = tree

    def name(v, parent):
        return "(" + "".join(sorted(name(w, v) for w in adj[v] if w != parent)) + ")"

    return min(name(v, None) for v in leaf)


def double_factorial(n):
    out = 1
    for i in range(3, 2 * n - 4, 2):
        out *= i
    return out


def main():
    print("1. All models of the structure PhyloTree (Fin n) with vertex set Fin m")
    for n in range(0, 5):
        total, classes = {}, []
        for m in range(0, 7):
            for t in models(n, m):
                total[m] = total.get(m, 0) + 1
                if not any(same(t, c) for c in classes):
                    classes.append(t)
        by_splits = {splits(c) for c in classes}
        expected = 0 if n == 0 else double_factorial(n)
        assert len(classes) == len(by_splits) == expected
        assert set(total) <= {max(2 * n - 2, 1)}
        print(f"   n={n}: models by m {total}, classes under Same {len(classes)}, expected {expected}")

    print("2. n = 5, 6: every labelled tree with leaves 0..n-1 (all Pruefer sequences), modulo Same")
    for n in (5, 6):
        m = 2 * n - 2
        found = []
        for seq in product(range(n, m), repeat=m - 2):  # leaves do not occur in the sequence
            if any(seq.count(v) != 2 for v in range(n, m)):  # degree 3
                continue
            deg = [1 + seq.count(v) for v in range(m)]
            edges = []
            for v in seq:
                u = deg.index(1)
                edges.append((u, v))
                deg[u] -= 1
                deg[v] -= 1
            edges.append(tuple(v for v in range(m) if deg[v] == 1))
            found.append((adjacency(m, edges), tuple(range(n))))
        classes = []
        for t in found:
            if not any(same(t, c) for c in classes):
                classes.append(t)
        assert len(classes) == len({splits(t) for t in found}) == double_factorial(n)
        assert len(found) == len(classes) * factorial(n - 2)
        assert {splits(t) for t in shapes(n)} == {splits(t) for t in classes}
        print(f"   n={n}: {len(found)} labelled trees, {len(classes)} classes, expected {double_factorial(n)}")

    print("3. score: minimum over all extensions = Fitch, and |A_k| against the closed formula")
    for n in range(1, 8):
        trees = shapes(n)
        for t in trees if n < 7 else trees[::60]:
            s = scores_by_definition(t)
            assert s == scores_by_fitch(t)
            assert s.count(0) == 2
            for k in range(1, n):
                formula = 0 if n - k - 1 < k - 1 else (2 * n - 3 * k) * comb(n - k - 1, k - 1) * 2**k // k
                assert s.count(k) == formula, (n, k, s.count(k), formula)
        print(f"   n={n}: ok ({len(trees) if n < 7 else len(trees[::60])} trees)")

    print("4. Conclusion of the conjecture: min of l(A_k(T),T') - l(A_k(T),T) over all T' that are not T.")
    print("   T: one tree per shape, which is enough because relabelling T and T' together changes nothing.")
    for n in range(4, 10):
        trees = shapes(n)
        reps = {}
        for i in range(0, len(trees), 1 if n < 8 else 7):  # the next line checks that no shape is missed
            reps.setdefault(shape_name(trees[i]), i)
        assert len(reps) == {4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 6}[n]
        ks = range(0, 4) if n < 9 else range(1, 3)
        chars = {}
        for i in reps.values():
            s = scores_by_fitch(trees[i])
            for k in ks:
                chars[i, k] = sum(1 << f for f, v in enumerate(s) if v == k)
        worst = {}
        for j, t in enumerate(trees):
            planes = fitch_planes(t)
            for (i, k), a in chars.items():
                if i != j:
                    d = sum((p & a).bit_count() << e for e, p in enumerate(planes)) - k * a.bit_count()
                    worst[k] = min(d, worst.get(k, d))
        print(f"   n={n} ({len(reps)} shapes, {len(trees)} trees): " + ", ".join(
            f"k={k}: {d}{' [in range]' if 1 <= k and 3 * k + 3 <= n else ''}" for k, d in sorted(worst.items())))
        for k, d in worst.items():
            assert d > 0 or not (1 <= k and 3 * k + 3 <= n)
            assert k != 1 or d > 0          # k = 1 holds for every n
            assert k != 0 or d == 0         # k = 0 always fails
            assert (n, k) != (8, 2) or d < 0  # Fischer's Example 1

    print("5. Edge of the condition: k <= (n-3)/3 as a fraction, against 3k+3 <= n and against rounding")
    from fractions import Fraction
    for n in range(0, 40):
        for k in range(1, 15):
            exact = Fraction(k) <= Fraction(n - 3, 3)
            assert exact == (3 * k + 3 <= n)
            assert exact == (k <= (n - 3) // 3)
    print("   smallest n for k = 1..5:", [min(n for n in range(40) if 3 * k <= n - 3) for k in range(1, 6)])
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
