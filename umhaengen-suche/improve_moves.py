"""All regraftings of an unrooted tree given as nested pair, with the size of the moved side and the distance."""
from improve_adj import adj, nested


def regraftings(t, m):
    """Yields (new tree, blocks on the smaller side of the cut edge, edges passed on the way)."""
    e = adj(t)

    def side(v, p):
        return 1 if isinstance(v, int) else sum(side(x, v) for x in e[v] if x != p)
    for p in [v for v in e if not isinstance(v, int)]:
        for v in list(e[p]):
            a, b = e[p] - {v}
            f = {x: set(y) for x, y in e.items()}
            f[a].discard(p); f[b].discard(p); f[a].add(b); f[b].add(a); f[p] = {v}
            c = side(v, p)
            c = min(c, m - c)
            todo = [(a, b, 0), (b, a, 0)]
            while todo:
                x, back, d = todo.pop()
                for y in f[x]:
                    if y == back:
                        continue
                    g = {q: set(r) for q, r in f.items()}
                    g[x].discard(y); g[y].discard(x); g[x].add(p); g[y].add(p); g[p] |= {x, y}
                    yield nested(g), c, d + 1
                    todo.append((y, x, d + 1))
