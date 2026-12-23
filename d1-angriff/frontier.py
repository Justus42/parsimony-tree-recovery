"""Exact count for many blocks and large k (whole numbers, no 2^n enumeration).

The blocks are added one after the other. Kept are, for T and S, the Fitch messages on all edges that separate added
from missing blocks (the frontier), and for each such state two polynomials in z: sum z^t and sum s z^t over the
characters so far, stored as one big integer each (Kronecker substitution z = 2^B). States are identified under
swapping the two colours. Fast when T and S share long chains.

frontier.py every < pairs             best gain over ALL places of one block and over ALL regraftings of S (claim D)
frontier.py check [RADIUS] < pairs    "k sizes T S" per line: gains of all moves of one block to a split common to S - B
                                      and T - B at distance <= RADIUS (default 1) from its true place, exact"""
import sys
from functools import lru_cache
from multiprocessing import Pool

A, B, U = 1, 2, 3                                         # messages a, b, *
SWAP = (0, 2, 1, 3)


class Tree:
    """unrooted binary tree: adj[v] = neighbours, leaves are 0..m-1"""

    def __init__(self, adj):
        self.adj = adj

    @staticmethod
    def parse(nested, m):
        adj, nxt = {}, [m]

        def link(a, b):
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)

        def go(u):
            if isinstance(u, int):
                return u
            a, b = go(u[0]), go(u[1])
            v = nxt[0]
            nxt[0] += 1
            link(v, a)
            link(v, b)
            return v
        link(go(nested[0]), go(nested[1]))
        return Tree(adj)

    def nested(self, m):
        def go(v, p):
            return v if v < m else tuple(go(w, v) for w in self.adj[v] if w != p)
        return (0, go(self.adj[0][0], 0))

    def move(self, i, x, y, p=None):
        """leaf i (or the part behind i seen from p) to the edge x-y"""
        adj = {v: list(w) for v, w in self.adj.items()}
        p = adj[i][0] if p is None else p
        a, b = [w for w in adj[p] if w != i]
        adj[a][adj[a].index(p)] = b
        adj[b][adj[b].index(p)] = a
        adj[x][adj[x].index(y)] = p
        adj[y][adj[y].index(x)] = p
        adj[p] = [i, x, y]
        return Tree(adj)

    def side(self, v, p, m, without=-1):
        """leaf set behind v seen from p"""
        out, todo = 0, [(v, p)]
        while todo:
            v, p = todo.pop()
            if v < m:
                out |= 0 if v == without else 1 << v
            else:
                todo += [(w, v) for w in self.adj[v] if w != p]
        return out


@lru_cache(None)
def block(d, k, bits):
    """(X, Y): characters on a rooted block of d leaves with message a resp. *, by number of changes"""
    x, y = [1] + [0] * k, [0] * (k + 1)
    for _ in range(d - 1):
        x, y = [a + b for a, b in zip(x, y)], [0] + [2 * a for a in x[:-1]]
    pack = lambda p: sum(c << bits * j for j, c in enumerate(p))
    return pack(x), pack(y)


def order_of(T, S, m):
    """greedy: next leaf keeps the frontier small"""
    have, out = 0, []
    masks = [{t.side(v, p, m) for v in t.adj for p in t.adj[v]} for t in (T, S)]

    def width(h):
        w = 0
        for ms in masks:                                  # number of maximal sides inside h
            ins = sorted((x for x in ms if x & ~h == 0), key=lambda x: -bin(x).count("1"))
            seen = 0
            for x in ins:
                if not x & seen:
                    seen |= x
                    w += 1
        return w
    while len(out) < m:
        i = min((i for i in range(m) if not have >> i & 1), key=lambda i: (width(have | 1 << i), i))
        out.append(i)
        have |= 1 << i
    return out


def count(T, S, sizes, k, order):
    """|A_k(T)| and the sum over A_k(T) of l(x,S) minus the changes inside blocks (the same for every S)"""
    n, m = sum(sizes), len(sizes)
    bits = n + 12
    cap = (1 << bits * (k + 1)) - 1
    steps, trees = [], (T, S)
    done = set()
    opened = [dict(), dict()]                             # directed edge (v, to) -> slot
    slots = 0
    # compile: for each block the list of joins (tree, slot x, slot y, new slot)
    for i in order:
        done.add(i)
        joins = []
        new = [slots, slots]                              # the block's own message, shared by T and S
        slots += 1
        alive = []
        for h in (0, 1):
            t = trees[h]
            v, to, cur = i, t.adj[i][0], new[h]
            while True:
                hit = None
                if to < m:
                    if (to, v) in opened[h]:              # last edge: close the tree
                        joins.append((h, cur, opened[h].pop((to, v)), None))
                        cur = None
                    elif len(done) == m:
                        raise AssertionError
                    break
                others = [w for w in t.adj[to] if w != v]
                for w in others:
                    if (w, to) in opened[h]:
                        hit = w
                if hit is None:
                    if (to, v) in opened[h]:
                        joins.append((h, cur, opened[h].pop((to, v)), None))
                        cur = None
                    break
                joins.append((h, cur, opened[h].pop((hit, to)), slots))
                cur = slots
                slots += 1
                rest = [w for w in others if w != hit][0]
                v, to = to, rest
            if cur is not None:
                if (to, v) in opened[h]:
                    joins.append((h, cur, opened[h].pop((to, v)), None))
                else:
                    opened[h][(v, to)] = cur
        alive = sorted(set(opened[0].values()) | set(opened[1].values()))
        steps.append((i, new[0], joins, alive))
    table, names = {(): (1, 0)}, []
    for i, own, joins, alive in steps:
        x, y = block(sizes[i], k, bits)
        out = {}
        for state, (p, q) in table.items():
            reg0 = dict(zip(names, state))
            for s, w in ((A, x), (B, x), (U, y)):
                if not w:
                    continue
                reg, ct, cs = dict(reg0), 0, 0
                reg[own] = s
                for h, a, b, c in joins:
                    r = reg[a] & reg[b]
                    if not r:
                        r = U
                        if h:
                            cs += 1
                        else:
                            ct += 1
                    if c is not None:
                        reg[c] = r
                key = tuple(reg[a] for a in alive)
                alt = tuple(SWAP[a] for a in key)
                key = min(key, alt)
                P, Q = (p * w & cap), (q * w & cap)
                if cs:
                    Q += cs * P
                P, Q = P << bits * ct & cap, Q << bits * ct & cap
                if key in out:
                    P, Q = P + out[key][0], Q + out[key][1]
                out[key] = (P, Q)
        table, names = out, alive
    (p, q), = table.values()
    return p >> bits * k, q >> bits * k


def moves(T, S, m, radius):
    """(block, x, y, distance) for all allowed moves; the present place of the block is left out"""
    full = (1 << m) - 1
    for i in range(m):
        rest = full & ~(1 << i)
        norm = lambda a: min(a, rest & ~a)
        p = T.adj[i][0]
        dist = {}
        front = []
        o = [w for w in T.adj[p] if w != i]
        dist[norm(T.side(o[0], p, m))] = 0
        front = [(w, p) for w in o]
        for d in range(1, radius + 1):
            front = [(w, v) for v, q in front if v >= m for w in T.adj[v] if w != q]
            for w, v in front:
                dist.setdefault(norm(T.side(w, v, m, i)), d)
        p = S.adj[i][0]
        here = norm(S.side([w for w in S.adj[p] if w != i][0], p, m))
        for v in S.adj:
            for w in S.adj[v]:
                if v < w and p not in (v, w) and i not in (v, w):
                    s = norm(S.side(w, v, m, i))
                    if s in dist and s != here:
                        yield i, v, w, dist[s]


def all_moves(S, m, parts):
    """(v, x, y, p): every regrafting of one block, or with parts=True of any subtree of S"""
    for v in S.adj:
        for p in S.adj[v]:
            if p < m or (v >= m and not parts):
                continue
            todo = [(w, u) for u in S.adj[p] if u != v and u >= m for w in S.adj[u] if w != p]
            while todo:
                w, u = todo.pop()
                yield v, u, w, p
                if w >= m:
                    todo += [(q, w) for q in S.adj[w] if q != u]


def job(a):
    T, S, sizes, k, order = a
    return count(T, S, sizes, k, order)


def check(k, sizes, T, S, radius=1, pool=None):
    m = len(sizes)
    T, S = Tree.parse(T, m), Tree.parse(S, m)
    mv = list(moves(T, S, m, radius))
    todo = [S] + [S.move(i, x, y) for i, x, y, d in mv] + [T]
    res = (pool.map if pool else map)(job, [(T, s, sizes, k, order_of(T, s, m)) for s in todo])
    res = list(res)
    size, base = res[0]
    by = {}
    for (i, x, y, d), (_, v) in zip(mv, res[1:-1]):
        if d not in by or base - v > by[d][0]:
            by[d] = (base - v, i)
    return size, base - res[-1][1], by


if __name__ == "__main__":
    radius = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with Pool(4) as pool:
        for line in sys.stdin:
            w = line.split()
            if len(w) < 4:
                continue
            k, sizes = int(w[0]), [int(v) for v in w[1].split(",")]
            if sys.argv[1] != "every":
                size, E, by = check(k, sizes, eval(w[2]), eval(w[3]), radius, pool)
            n = sum(sizes)
            if sys.argv[1] == "every":
                m = len(sizes)
                T, S = Tree.parse(eval(w[2]), m), Tree.parse(eval(w[3]), m)
                mv = list(all_moves(S, m, True))
                res = pool.map(job, [(T, s, sizes, k, order_of(T, s, m)) for s in [S, T] + [S.move(*q) for q in mv]], chunksize=8)
                g = [(res[0][1] - r[1], S.move(*q).nested(m), q[0] < m) for q, r in zip(mv, res[2:])]
                one, top = max((x for x in g if x[2]), key=lambda x: x[0]), max(g, key=lambda x: x[0])
                print(f"k={k} n={n} |A_k|={res[0][0]} E(S)={res[0][1] - res[1][1]} best gain: one block anywhere {one[0]} (normalised {one[0] * n / res[0][0]:.5f}), "
                      f"any of {len(mv)} regraftings {top[0]} (normalised {top[0] * n / res[0][0]:.5f}) -> {str(top[1]).replace(' ', '')}  {w[1]} {w[2]} {w[3]}", flush=True)
                continue
            print(f"k={k} n={n} |A_k|={size} E(S)={E} best gain by distance (block): "
                  + " ".join(f"{d}:{g}({i})" for d, (g, i) in sorted(by.items()))
                  + f" | normalised {max(g for g, i in by.values()) * n / size:.5f}  {w[1]} {w[2]} {w[3]}", flush=True)
