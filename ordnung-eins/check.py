"""Checks every inequality of the proof in BEWEIS.md on concrete pairs of trees.

usage: check.py [seconds] [seed]     exits with an AssertionError if any step fails
"""
import os
import random
import sys
import time
from fractions import Fraction
from itertools import combinations

HALF = Fraction(1, 2)


class Tree:
    """Unrooted binary tree on leaves 0..n-1, stored as adjacency lists; edges as splits (bit masks without leaf 0)."""

    def __init__(self, n, adj):
        self.n, self.adj, self.full = n, adj, (1 << n) - 1
        self.edges = {}
        self.order = []
        stack = [(adj[0][0], 0)]
        while stack:
            v, p = stack.pop()
            self.order.append((v, p))
            stack += [(u, v) for u in adj[v] if u != p]
        below = {}
        for v, p in reversed(self.order):
            below[v] = 1 << v if v < n else sum(below[u] for u in adj[v] if u != p)
            self.edges[below[v]] = (v, p)
        self.at = {}
        for x, (v, p) in self.edges.items():
            self.at.setdefault(v, []).append(x)
            self.at.setdefault(p, []).append(x)
        self.leaf_edges = {self.norm(1 << y): y for y in range(n)}
        self.inner = [x for x in self.edges if x not in self.leaf_edges]

    def norm(self, x):
        return self.full & ~x if x & 1 else x

    def length(self, x):
        state, cost = {}, 0
        for v, p in reversed(self.order):
            if v < self.n:
                state[v] = 2 if x >> v & 1 else 1
            else:
                a, b = [state[u] for u in self.adj[v] if u != p]
                state[v] = a & b or a | b
                cost += not a & b
        return cost + (not state[self.order[0][0]] & (2 if x & 1 else 1))


def insert(n, adj, y, edge):
    a, b = edge
    w = max(max(adj), n - 1) + 1
    new = {v: list(u) for v, u in adj.items()}
    new[a][new[a].index(b)] = w
    new[b][new[b].index(a)] = w
    new[w] = [a, b, y]
    new[y] = [w]
    return new


def edge_list(adj):
    return [(a, b) for a in adj for b in adj[a] if a < b]


def all_trees(n):
    def rec(adj, y):
        if y == n:
            yield adj
            return
        for e in edge_list(adj):
            yield from rec(insert(n, adj, y, e), y + 1)
    yield from rec({0: [n], 1: [n], 2: [n], n: [0, 1, 2]}, 3)


def random_tree(n, rng):
    adj = {0: [n], 1: [n], 2: [n], n: [0, 1, 2]}
    for y in range(3, n):
        adj = insert(n, adj, y, rng.choice(edge_list(adj)))
    names = list(range(n))
    rng.shuffle(names)
    f = lambda v: names[v] if v < n else v
    return {f(v): [f(u) for u in us] for v, us in adj.items()}


def nni(n, adj, rng):
    """One random nearest neighbour interchange."""
    a, b = rng.choice([e for e in edge_list(adj) if e[0] >= n and e[1] >= n])
    c = rng.choice([u for u in adj[a] if u != b])
    d = rng.choice([u for u in adj[b] if u != a])
    new = {v: list(u) for v, u in adj.items()}
    new[a][new[a].index(c)], new[b][new[b].index(d)] = d, c
    new[c][new[c].index(a)], new[d][new[d].index(b)] = b, a
    return new


def check(T, S):
    """Returns (F_1, sum of Q, number of differing edges, F_0) and asserts every inequality of the proof."""
    n, norm, E = T.n, T.norm, T.edges
    s = {}

    def sl(x):
        if x not in s:
            s[x] = S.length(x)
        return s[x]

    two = set()
    for a, b in combinations(E, 2):
        x = norm(a ^ b)
        if x and x not in E:
            two.add(x)
    assert len(two) == 2 * (n - 3) ** 2
    lam = {e: sl(e) - 1 for e in E}
    F0 = sum(lam.values())
    F1 = sum(sl(x) - 2 for x in two) - (n - 9) * F0
    diff = [e for e in E if lam[e]]
    assert all(e in T.inner for e in diff)
    r = len(diff)
    assert r == sum(1 for e in S.edges if e not in E)

    owners = {}
    for e in diff:
        near = {f for v in E[e] for f in T.at[v]}
        for y in range(n):
            if norm(1 << y) not in near:
                owners.setdefault(norm(e ^ 1 << y), []).append(e)
    assert all(x in two for x in owners) and all(len(o) <= 2 for o in owners.values())
    rest = [x for x in two if x not in owners]
    assert sum(1 for x in rest if sl(x) == 1) <= r

    total = 0
    for e in diff:
        l, pen = sl(e), [1 - sl(norm(e ^ 1 << y)) + sl(e) for y in range(n)]
        assert all(p in (0, 1, 2) for p in pen)
        inside = e  # leaves below node v = E[e][0]
        sides = []
        for v, mask in zip(E[e], (inside, T.full & ~inside)):
            p = [pen[y] for y in range(n) if mask >> y & 1]
            M = sum(p)
            assert M <= 2 * l                                   # Lemma 1
            assert min(p) > 0 or M <= 2 * l - 1                 # Lemma 2
            others = [f for f in T.at[v] if f != e]
            cost = Fraction(0)
            for f in others:
                if f in T.leaf_edges:
                    cost -= 1
                    g = norm(e ^ f)
                    if lam[g]:
                        cost += lam[e]
            for y in range(n):                                   # shared characters at this end
                x = norm(e ^ 1 << y)
                if mask >> y & 1 and len(owners.get(x, ())) == 2 and e in owners[x]:
                    cost += HALF * max(0, sl(x) - 2)
            if lam[e] >= 2:                                      # table in section 4
                assert cost <= Fraction(3, 2) * lam[e] - 1
            else:
                assert M + cost <= 4
            sides.append(M + cost)
        Q = 9 * lam[e] - sum(sides)
        assert Q >= max(1, 2 * lam[e] - 2)
        total += Q
    assert F1 >= total - r >= 0
    return F1, total, r, F0


def splits_equal(T, S):
    return set(T.edges) == set(S.edges)


def nested(T):
    """Nested tuples for gemeinsame-kirsche/check.py."""
    def go(v, p):
        return v if v < T.n else tuple(go(u, v) for u in T.adj[v] if u != p)
    return (0, go(T.adj[0][0], 0))


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

    # 1. all pairs with 5, 6, 7 leaves (one T per multiset of cherry patterns, every S)
    for n in (5, 6, 7):
        trees = [Tree(n, a) for a in all_trees(n)]
        shapes = {}
        for t in trees:
            key = sorted(sorted(sum(f in t.leaf_edges for f in t.at[v]) for v in t.edges[e]) for e in t.inner)
            shapes.setdefault(str(key), t)
        low = min(check(T, S)[0] for T in shapes.values() for S in trees if not splits_equal(T, S))
        print(f"n = {n}: {len(shapes)} shapes of T, {len(trees)} trees S, smallest F_1 = {low}", flush=True)

    # 2. the formula for F_1 against the definition over all 2^n characters (program from gemeinsame-kirsche/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "gemeinsame-kirsche"))
    import importlib.util
    path = os.path.join(sys.path[0], "check.py")
    spec = importlib.util.spec_from_file_location("brute", path)
    brute = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(brute)
    done = 0
    while done < 30:
        n = rng.choice((6, 7, 8, 9))
        T, S = Tree(n, random_tree(n, rng)), Tree(n, random_tree(n, rng))
        if splits_equal(T, S):
            continue
        R, _ = brute.quotient(nested(T), nested(S))
        assert check(T, S)[0] == R[1] + (8 - n) * R[0]
        done += 1
    print(f"formula for F_1 agrees with the definition on {done} random pairs")

    # 3. equality for the excluded pair (2,2,2,2) with eight leaves
    pair = lambda t: Tree(8, from_nested(t))
    T = pair((((0, 1), (2, 3)), ((4, 5), (6, 7))))
    S = pair((((0, 1), (4, 5)), ((2, 3), (6, 7))))
    assert check(T, S)[0] == 0
    print("pair (2,2,2,2): F_1 = 0")

    # 4. random pairs, more than half of them close to each other
    start, count, low = time.time(), 0, {}
    while time.time() - start < seconds:
        n = rng.choice((8, 9, 10, 11, 12, 14, 17, 22, 30))
        a = random_tree(n, rng)
        b = random_tree(n, rng)
        if rng.random() < 0.6:
            b = a
            for _ in range(rng.randint(1, 6)):
                b = nni(n, b, rng)
        T, S = Tree(n, a), Tree(n, b)
        if splits_equal(T, S):
            continue
        f = check(T, S)[0]
        assert f > 0 or n == 8
        count += 1
        low[n] = min(low.get(n, f), f)
    print(f"{count} random pairs, every step holds; smallest F_1 by n: {sorted(low.items())}")


def from_nested(t):
    """Adjacency lists of an unrooted tree given as nested pairs."""
    n = str(t).count(",") + 1
    adj, count = {}, [n]

    def go(t):
        if isinstance(t, int):
            adj[t] = []
            return t
        v = count[0]
        count[0] += 1
        adj[v] = []
        for u in map(go, t):
            adj[v].append(u)
            adj[u].append(v)
        return v

    a, b = go(t[0]), go(t[1])
    adj[a].append(b)
    adj[b].append(a)
    return adj


if __name__ == "__main__":
    main()
