"""Independent recount (plain Fitch on all 2^12 colourings, own tree surgery) of the case where every regrafting step
that brings S closer to T raises E.  Shares no code with check_distance_rule.py."""
from itertools import count, product

SIZES = (2, 2, 2, 1, 2, 1, 2)
T = ((((((0, 2), 3), 4), 5), 6), 1)
S = (((3, 1), 6), (4, (2, (0, 5))))
K = 3


def adjacency(t):
    """unrooted tree as dict vertex -> set of neighbours; leaves are 0..6"""
    adj, new = {}, count(100)

    def link(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    def go(u):
        if isinstance(u, int):
            return u
        v = next(new)
        for c in u:
            link(v, go(c))
        return v
    r = go(t)
    a, b = adj.pop(r)  # suppress the root
    adj[a].discard(r)
    adj[b].discard(r)
    link(a, b)
    return adj


def key(adj):
    """set of splits, each given by the side without leaf 0"""
    out = set()
    for a in adj:
        for b in adj[a]:
            side, todo = {b}, [(b, a)]
            while todo:
                v, p = todo.pop()
                for c in adj[v] - {p}:
                    side.add(c)
                    todo.append((c, v))
            leaves = frozenset(x for x in side if x < 100)
            if 0 not in leaves:
                out.add(leaves)
    return frozenset(out)


def regrafts(adj):
    """all trees after cutting one edge and reattaching the cut-off part anywhere"""
    seen = {}
    for a in list(adj):
        for b in list(adj[a]):      # cut off the part containing b; a is its attachment vertex
            if a < 100:
                continue
            g = {v: set(s) for v, s in adj.items()}
            x, y = g.pop(a) - {b}
            g[x].discard(a), g[y].discard(a), g[b].discard(a)
            g[x].add(y), g[y].add(x)
            part, todo = {b}, [b]
            while todo:
                for c in g[todo.pop()]:
                    if c not in part:
                        part.add(c)
                        todo.append(c)
            for u in [v for v in g if v not in part]:
                for w in [v for v in g[u] if v > u]:
                    h = {v: set(s) for v, s in g.items()}
                    h[u].discard(w), h[w].discard(u)
                    h[a] = {u, w, b}
                    for v in (u, w, b):
                        h[v].add(a)
                    seen.setdefault(key(h), h)
    seen.pop(key(adj), None)
    return seen


def changes(adj, colours):
    """Fitch count; colours[i] is the tuple of leaf colours inside block i (a block of two is a cherry)"""
    total = 0

    def go(v, p):
        nonlocal total
        if v < 100:
            sets = [{c} for c in colours[v]]
        else:
            sets = [go(c, v) for c in adj[v] if c != p]
        s = sets[0]
        for o in sets[1:]:
            if s & o:
                s = s & o
            else:
                s, total = s | o, total + 1
        return s
    r = next(v for v in adj if v < 100)
    a, (b,) = go(r, None), adj[r]
    # join block r with the rest of the tree
    rest = go(b, r)
    return total + (0 if a & rest else 1)


def colourings():
    for c in product((0, 1), repeat=sum(SIZES)):
        out, i = [], 0
        for s in SIZES:
            out.append(c[i:i + s])
            i += s
        yield out


t, s = adjacency(T), adjacency(S)
A = [c for c in colourings() if changes(t, c) == K]


def E(g):
    return sum(changes(g, c) for c in A) - K * len(A)


near_t, near_s = regrafts(t), regrafts(s)
assert key(s) not in near_t
common = [near_s[x] for x in near_s if x in near_t]
print(f"|A_3(T)| = {len(A)}, trees one step from S: {len(near_s)}, of these one step from T: {len(common)}")
print("E(S) =", E(s))
print("E of the trees one step from both S and T:", sorted(E(g) for g in common))
print("smallest E one step from S:", min(E(g) for g in near_s.values()))
