"""Unrooted binary trees as nested pairs, two-state characters as bit-sliced integers.

An unrooted tree is stored as a pair (left, right), i.e. rooted on an arbitrary
edge. The change number does not depend on that edge; equality of trees is
decided by their split sets, which do not depend on it either.
"""
from functools import lru_cache
from itertools import product


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def edges(t):
    """Yield every edge of the unrooted tree as (subtree on one side, other side)."""
    def walk(down, up):
        yield down, up
        if not isinstance(down, int):
            yield from walk(down[0], (down[1], up))
            yield from walk(down[1], (down[0], up))
    a, b = t
    yield a, b
    if not isinstance(a, int):
        yield from walk(a[0], (a[1], b))
        yield from walk(a[1], (a[0], b))
    if not isinstance(b, int):
        yield from walk(b[0], (b[1], a))
        yield from walk(b[1], (b[0], a))


def splits(t):
    """Nontrivial splits, each given by its side without leaf 0. Identifies the tree."""
    everything = frozenset(leaves(t))
    out = set()
    for a, _ in edges(t):
        s = frozenset(leaves(a))
        if 0 in s:
            s = everything - s
        if 1 < len(s) < len(everything) - 1:
            out.add(s)
    return frozenset(out)


def insertions(t, x):
    """All trees obtained by attaching leaf x to an edge of t."""
    for a, b in edges(t):
        yield ((a, x), b)


def all_trees(n):
    """All (2n-5)!! binary trees on leaves 0..n-1, each exactly once."""
    if n == 3:
        yield ((0, 1), 2)
        return
    for t in all_trees(n - 1):
        yield from insertions(t, n - 1)


def rooted_shape(t):
    if isinstance(t, int):
        return "o"
    a, b = sorted((rooted_shape(t[0]), rooted_shape(t[1])))
    return "(" + a + b + ")"


def shape(t):
    return min("".join(sorted((rooted_shape(a), rooted_shape(b)))) for a, b in edges(t))


@lru_cache(None)
def all_shapes(n):
    """One labelled representative per unlabelled tree shape."""
    if n == 3:
        return (((0, 1), 2),)
    seen = {}
    for t in all_shapes(n - 1):
        for u in insertions(t, n - 1):
            seen.setdefault(shape(u), u)
    return tuple(seen.values())


class Characters:
    """All 2^n maps X -> {0,1}. Bit f of a mask belongs to character number f,
    and leaf i has state (f >> i) & 1 under character f."""

    def __init__(self, n):
        self.n = n
        self.full = (1 << (1 << n)) - 1
        self.one = []
        for i in range(n):
            block = ((1 << (1 << i)) - 1) << (1 << i)
            width = 1 << (i + 1)
            while width < 1 << n:
                block |= block << width
                width *= 2
            self.one.append(block)

    def change_masks(self, t):
        """Fitch: one mask per inner node of the rooted version, marking changes."""
        masks = []

        def visit(u):
            if isinstance(u, int):
                return self.full ^ self.one[u], self.one[u]
            a0, a1 = visit(u[0])
            b0, b1 = visit(u[1])
            i0, i1 = a0 & b0, a1 & b1
            empty = self.full ^ (i0 | i1)
            masks.append(empty)
            return i0 | empty, i1 | empty

        visit(t)
        return masks

    def classes(self, t):
        """A[k] = mask of the characters with change number exactly k."""
        A = [self.full]
        for m in self.change_masks(t):
            A.append(0)
            for k in range(len(A) - 1, 0, -1):
                A[k] = (A[k] & ~m) | (A[k - 1] & m)
            A[0] &= ~m
        while not A[-1]:
            A.pop()
        return A

    def total(self, t, subset):
        """Sum of the change numbers on t over the characters in subset."""
        return sum((m & subset).bit_count() for m in self.change_masks(t))


# Two slow reference definitions, used only to test the Fitch code.

def _graph(t):
    """Edge list; leaves keep their numbers, inner nodes get larger ones."""
    n = len(leaves(t))
    counter = [n]
    E = []

    def visit(u):
        if isinstance(u, int):
            return u
        a, b = visit(u[0]), visit(u[1])
        v = counter[0]
        counter[0] += 1
        E.extend([(v, a), (v, b)])
        return v

    E.append((visit(t[0]), visit(t[1])))
    return n, counter[0], E


def changes_by_definition(t, f):
    """Minimum over all extensions to inner nodes of the number of changing edges."""
    n, size, E = _graph(t)
    best = len(E)
    for ext in product((0, 1), repeat=size - n):
        s = tuple(f) + ext
        best = min(best, sum(s[u] != s[v] for u, v in E))
    return best


def changes_by_menger(t, f):
    """Maximum number of edge-disjoint paths from 0-leaves to 1-leaves."""
    n, size, E = _graph(t)
    S, Z = size, size + 1
    cap = {}
    adj = [[] for _ in range(size + 2)]

    def add(u, v, c, back):
        cap[u, v] = c
        cap[v, u] = back
        adj[u].append(v)
        adj[v].append(u)

    for u, v in E:
        add(u, v, 1, 1)
    for i in range(n):
        if f[i]:
            add(i, Z, 1, 0)
        else:
            add(S, i, 1, 0)
    flow = 0
    while True:
        prev = {S: None}
        stack = [S]
        while stack and Z not in prev:
            u = stack.pop()
            for v in adj[u]:
                if v not in prev and cap[u, v] > 0:
                    prev[v] = u
                    stack.append(v)
        if Z not in prev:
            return flow
        v = Z
        while prev[v] is not None:
            u = prev[v]
            cap[u, v] -= 1
            cap[v, u] += 1
            v = u
        flow += 1
