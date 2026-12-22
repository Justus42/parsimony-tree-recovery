"""Unrooted trees: nested pair <-> adjacency sets (leaves are ints, inner nodes strings)."""


def adj(t):
    """Unrooted adjacency: leaves are ints, inner nodes strings."""
    e, c = {}, [0]

    def go(u):
        if isinstance(u, int):
            e.setdefault(u, set())
            return u
        a, b = go(u[0]), go(u[1])
        c[0] += 1
        v = f"v{c[0]}"
        e[v] = {a, b}
        e[a].add(v)
        e[b].add(v)
        return v
    a, b = go(t[0]), go(t[1])
    e[a].add(b)
    e[b].add(a)
    return e


def nested(e):
    def go(v, p):
        if isinstance(v, int):
            return v
        a, b = sorted((x for x in e[v] if x != p), key=str)
        return (go(a, v), go(b, v))
    (p,) = e[0]
    return (0, go(p, 0))
