"""grow_chain.py K_TO TRIES SEED OUT [RADIUS] < pair     lengthen a counterexample to D1 step by step, k -> k+1 (n -> n+3), exact counts

Candidates: three more leaves, as new blocks of size 1..3 (put on an edge next to the same block in T and in S) and/or as
growth of old blocks, sometimes with one extra random move in S or T. The candidate with the smallest value
max gain * n / |A_k| is kept (RADIUS 100: one block to any place, 101: any regrafting); the best three are lengthened further. Every line of OUT is a pair for frontier.py check."""
import random
import sys
import time
from multiprocessing import Pool
from frontier import Tree, all_moves, count, moves, order_of


def value(a):
    k, sizes, t, s, radius = a
    m, n = len(sizes), sum(sizes)
    T, S = Tree.parse(t, m), Tree.parse(s, m)
    for i in range(m):                                    # common cherry: blocks not maximal
        for j in range(i):
            if T.adj[i][0] == T.adj[j][0] and S.adj[i][0] == S.adj[j][0]:
                return 9e9, a
    size, base = count(T, S, sizes, k, order_of(T, S, m))
    top = -9e9
    if radius < 100:
        mv = [(i, x, y) for i, x, y, d in moves(T, S, m, radius)]
    else:
        mv = list(all_moves(S, m, radius > 100))
    random.Random(m).shuffle(mv)                          # a good move is usually met early
    for q in mv:
        s2 = S.move(*q)
        top = max(top, (base - count(T, s2, sizes, k, order_of(T, s2, m))[1]) * n / size)
        if top > 0.03:
            break
    return top, a


def insert(t, new, x, y):
    adj = {v: list(w) for v, w in t.adj.items()}
    c = max(adj) + 1
    adj[x][adj[x].index(y)] = c
    adj[y][adj[y].index(x)] = c
    adj[c] = [x, y, new]
    adj[new] = [c]
    return Tree(adj)


def relabel(nested, m):
    return str(nested).replace(" ", "")


def candidate(a, rng):
    k, sizes, t, s, radius = a
    sizes, m = list(sizes), len(sizes)
    left = 3
    t, s = eval(t) if isinstance(t, str) else t, eval(s) if isinstance(s, str) else s
    while left:
        z = rng.randint(1, left)
        if rng.random() < 0.6:
            shift = lambda u: u if isinstance(u, int) else (shift(u[0]), shift(u[1]))
            T, S = Tree.parse(t, m), Tree.parse(s, m)
            b = rng.randrange(m)
            pick = lambda A: (b, A.adj[b][0]) if rng.random() < 0.3 else (A.adj[b][0], rng.choice([w for w in A.adj[A.adj[b][0]] if w != b]))
            big = {v: v if v < m else v + 1000 for v in T.adj}
            up = lambda A: Tree({big[v]: [big[w] for w in ws] for v, ws in A.adj.items()})
            e, f = pick(T), pick(S)
            T, S = insert(up(T), m, big[e[0]], big[e[1]]), insert(up(S), m, big[f[0]], big[f[1]])
            m += 1
            t, s = T.nested(m), S.nested(m)
            sizes.append(z)
        else:
            sizes[rng.randrange(m)] += z
        left -= z
    if rng.random() < 0.3:
        S = Tree.parse(s, m)
        i = rng.randrange(m)
        p = S.adj[i][0]
        x = rng.choice([v for v in S.adj if v not in (i, p)])
        y = rng.choice(S.adj[x])
        if y not in (p, i):
            s = S.move(i, x, y).nested(m)
    return k + 1, tuple(sizes), t, s, radius


if __name__ == "__main__":
    K, tries, rng, out = int(sys.argv[1]), int(sys.argv[2]), random.Random(int(sys.argv[3])), open(sys.argv[4], "a")
    radius = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    cur = []
    for l in sys.stdin:
        w = l.split()
        cur.append((int(w[0]), tuple(int(v) for v in w[1].split(",")), eval(w[2]), eval(w[3]), radius))
    with Pool(4) as pool:
        while cur[0][0] < K:
            t0 = time.time()
            res = pool.map(value, [candidate(rng.choice(cur), rng) for _ in range(tries)], chunksize=4)
            res.sort(key=lambda x: x[0])
            cur = [a for _, a in res[:3]]
            v, (k, z, t, s, _) = res[0]
            print(f"{k} {','.join(map(str, z))} {str(t).replace(' ', '')} {str(s).replace(' ', '')}  value {v:.6f} m={len(z)}", file=out, flush=True)
            print(f"k={k} m={len(z)} value {v:.6f}  second {res[1][0]:.6f}  {time.time() - t0:.0f} s", flush=True)
            if v > 0.01:
                break
