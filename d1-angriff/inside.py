"""inside.py < pairs    places INSIDE another block at distance 1 from the true place of B (completes `frontier.py check 1`)

They exist only if B forms a cherry of T with a block C of size d >= 2: the two edges below the root of C. C is
replaced by two blocks of sizes a and d - a that form a common cherry; the count depends on the shape of a block only
through its size, so all a = 1..d-1 cover every shape of C. Exact."""
import sys
from multiprocessing import Pool
from frontier import Tree, job, order_of


def split(nested, c, new):
    return ((c, new) if nested == c else nested) if isinstance(nested, int) else tuple(split(u, c, new) for u in nested)


def cost(T, S, m, order):
    """sum over the steps of 3^(open messages): work of frontier.count for this order"""
    masks = [{t.side(v, p, m) for v in t.adj for p in t.adj[v]} for t in (T, S)]
    masks = [sorted(x, key=lambda a: -bin(a).count("1")) for x in masks]
    have = total = 0
    for i in order:
        have |= 1 << i
        parts = set()
        for h in (0, 1):
            seen = 0
            for x in masks[h]:
                if x & ~have == 0 and not x & seen:
                    seen |= x
                    parts.add(x if x & (x - 1) == 0 else (h, x))
        total += 3 ** len(parts)
    return total


def good_order(T, S, base, m):
    return min((order_of(*q, m) for q in ((T, S), (T, base), (T, T), (S, S))), key=lambda o: cost(T, S, m, o))


if __name__ == "__main__":
    with Pool(4) as pool:
        for line in sys.stdin:
            w = line.split()
            k, sizes, t, s = int(w[0]), [int(v) for v in w[1].split(",")], eval(w[2]), eval(w[3])
            m, todo = len(sizes), []
            T = Tree.parse(t, m)
            for b in range(m):
                for c in range(m):
                    if b != c and T.adj[b][0] == T.adj[c][0] and sizes[c] > 1:
                        for a in range(1, sizes[c]):
                            z = sizes[:c] + [a] + sizes[c + 1:] + [sizes[c] - a]
                            T2, S2 = Tree.parse(split(t, c, m), m + 1), Tree.parse(split(s, c, m), m + 1)
                            p = S2.adj[c][0]
                            for q in (S2, S2.move(b, c, p)):
                                todo.append((T2, q, z, k, good_order(T2, q, S2, m + 1)))
            r = pool.map(job, todo)
            g = [r[i][1] - r[i + 1][1] for i in range(0, len(r), 2)]
            print(f"k={k} m={m}: {len(g)} places inside blocks, best gain {max(g) if g else None}", flush=True)
