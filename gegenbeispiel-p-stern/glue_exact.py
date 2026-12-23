"""Exact second computation for large pairs: Delta by polynomial message passing with integers, for pairs that split into
common parts; every indecomposable rest with m parts is summed over all 3^m messages (min-plus costs, no Fitch rule for joins).

Usage: python3 glue_exact.py "T" "S"           nested tuples with the same leaf names, prints Delta, e, margins, P* check
       python3 glue_exact.py pairs FILE        lines 'PAIR n a k (T) (S)' of edge_beam
       python3 glue_exact.py selftest
"""
import sys
from fractions import Fraction
from itertools import product
import random
from exact import excess, leaves, pstar, value, delta


def add(p, q):
    if len(p) < len(q):
        p, q = q, p
    return [x + (q[i] if i < len(q) else 0) for i, x in enumerate(p)]


def mul(p, q):
    if not any(p) or not any(q):
        return [0]
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                r[i + j] += x * y
    return r


# A message is the pair (cost if the top is a, cost if the top is b) up to a constant: (0,1), (1,0) or (0,0).
MSG = [(0, 1), (1, 0), (0, 0)]


def step(u, v):
    c = [min(u[i], u[1 - i] + 1) + min(v[i], v[1 - i] + 1) for i in (0, 1)]
    m = min(c)
    return (c[0] - m, c[1] - m), m


def cluster_map(t, out):
    """All clusters of the rooted tree t: frozenset of leaves -> node."""
    if isinstance(t, int):
        s = frozenset([t])
    else:
        s = cluster_map(t[0], out) | cluster_map(t[1], out)
    out[s] = t
    return s


def state(T, S):
    """dict (message in T, message in S) -> (A, B), A = sum z^t, B = sum z^t (s - t), for rooted T, S on the same leaves."""
    if isinstance(T, int):
        return {((0, 1), (0, 1)): ([1], [0]), ((1, 0), (1, 0)): ([1], [0])}
    ct, cs = {}, {}
    full = cluster_map(T, ct)
    cluster_map(S, cs)
    common = [c for c in ct if c in cs and c != full]
    parts = [c for c in common if not any(c < d for d in common)]
    states = [state(ct[c], cs[c]) for c in parts]
    where = {c: i for i, c in enumerate(parts)}

    def run(t, msg):
        def rec(v):
            s = frozenset(leaves(v))
            if s in where:
                return msg[where[s]], 0
            (a, x), (b, y) = rec(v[0]), rec(v[1])
            m, c = step(a, b)
            return m, x + y + c
        return rec(t)
    # group the parts' states by messages; the product over parts is taken last
    out = {}
    for combo in product(*[list(s.items()) for s in states]):
        mt, c = run(T, [k[0] for k, _ in combo])
        ms, d = run(S, [k[1] for k, _ in combo])
        A, B = [1], [0]
        for _, (a, b) in combo:
            A, B = mul(A, a), add(mul(A, b), mul(B, a))
        B = add(B, [(d - c) * x for x in A])
        A, B = [0] * c + A, [0] * c + B
        o = out.get((mt, ms), ([0], [0]))
        out[(mt, ms)] = (add(o[0], A), add(o[1], B))
    return out


def reroot(t, leaf):
    """The same unrooted tree, written as (leaf, rest)."""
    def rec(v, up):
        # up: the tree on the other side of the edge above v (None at the root)
        if v == leaf:
            return up
        if isinstance(v, int):
            return None
        a, b = v
        return rec(a, b if up is None else (up, b)) or rec(b, a if up is None else (up, a))
    return (leaf, rec(t, None))


def delta_glued(T, S):
    x = max(leaves(T))
    T, S = reroot(T, x)[1], reroot(S, x)[1]
    n = len(leaves(T)) + 1
    d = [0] * (n // 2 + 1)
    for (mt, ms), (A, B) in state(T, S).items():
        for m in ((0, 1), (1, 0)):
            c, e = step(mt, m)[1], step(ms, m)[1]
            P = add(B, [(e - c) * y for y in A])
            for i, y in enumerate(P):
                if y:
                    d[i + c] += y
    return d


def margin(d, n, a, k):
    h = sum(sum(d[i] for i in range(j + 1)) * v for j, v in ((j, value([0] * j + [1], a, k - 1)) for j in range(min(k, len(d)))))
    return Fraction(2 * n + 6 * a, 27) * value(d, a, k) / h


def random_tree(xs, rng):
    xs = list(xs)
    while len(xs) > 1:
        rng.shuffle(xs)
        xs = [(xs[0], xs[1])] + xs[2:]
    return xs[0]


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        rng, same = random.Random(1), 0
        for i in range(60):
            n = rng.randint(5, 11)
            T = random_tree(range(n), rng)
            S = random_tree(range(n), rng)
            if i % 2:                                   # share large parts
                c = random_tree(range(4), rng)
                T, S = ((T, 98), 99), ((S, 99), 98)
                T, S = [eval(repr(t).replace("98", str(n)).replace("99", str(n + 1))) for t in (T, S)]
            assert delta(T, S) == delta_glued(T, S)
            same += 1
        print("Delta by counting all characters = Delta by gluing:", same, "random pairs")
    elif sys.argv[1] == "pairs":
        worst = 0
        for line in open(sys.argv[2]):
            if line.startswith("PAIR"):
                w = line.split()
                n, a, k = map(int, w[1:4])
                T, S = eval(w[4]), eval(w[5])
                assert sorted(leaves(T)) == sorted(leaves(S)) == list(range(n))
                d = delta_glued(T, S)
                m = excess(d, n) if a < 0 else margin(d, n, a, k)
                bad, proof = pstar(d, n, amax=60)
                k0 = (n - 3) // 3
                edge = f"margin at a=0,k={k0}: {float(margin(d, n, 0, k0)):.5f}" if a < 0 else ""
                print(n, "e" if a < 0 else f"a={a},k={k}", m, round(float(m), 6), "violations", bad, "all a, k settled" if proof else "NOT settled", edge)
    else:
        T, S = eval(sys.argv[1]), eval(sys.argv[2])
        n = len(leaves(T))
        d = delta_glued(T, S)
        print("n", n, "Delta", d, "\ne", excess(d, n), float(excess(d, n)), "violations, settled", pstar(d, n, amax=60))
