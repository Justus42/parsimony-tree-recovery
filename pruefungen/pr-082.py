"""Reviewer's count for pull request 82, independent of the Lean code and of the programs in the repo.
Run: python3 -I pr-082.py (needs numpy, about 15 seconds). Only a hint, no proof.
Part 1: the definition of common rooted subtrees taken literally, on all pairs of trees with up to 8 leaves.
Part 2: every plan of 4, 5, 6 subtrees filled with real rooted trees, all characters counted; the weighted form agrees.
Part 3: P* itself for all sizes 1, 2, 3 and all (a, k) with slack 0 to 3 and a <= 40 (6 and 7 subtrees: a <= 16)."""
import itertools, random, sys
from functools import lru_cache
from math import comb
import numpy as np
sys.setrecursionlimit(10000)
rnd = random.Random(82)

# ---------- trees: dict vertex -> set of neighbours, leaves 0..n-1, inner vertices >= 100
def add_leaf(adj, l, u, v):
    a = {x: set(s) for x, s in adj.items()}; c = max(max(a), 99) + 1
    a[u].remove(v); a[v].remove(u); a[c] = {u, v, l}; a[u].add(c); a[v].add(c); a[l] = {c}
    return a
def edges(a): return [(u, v) for u in a for v in a[u] if u < v]
@lru_cache(None)
def all_trees(n):
    ts = [{0: {1}, 1: {0}}]
    for l in range(2, n): ts = [add_leaf(t, l, u, v) for t in ts for u, v in edges(t)]
    return ts
def rooted(adj, p, v):
    """the part behind the edge p-v seen from v: (leaf set, tree as nested frozensets)"""
    if v < 100: return 1 << v, v
    r = [rooted(adj, v, w) for w in adj[v] if w != p]
    return sum(x[0] for x in r), frozenset(x[1] for x in r)
def parts(adj): return {rooted(adj, u, v) for u in adj for v in adj[u]}
def shape(adj):
    def can(p, v): return '(' + ''.join(sorted(can(v, w) for w in adj[v] if w != p)) + ')'
    return min(can(None, v) for v in adj)
def shapes(n):
    d = {}
    for t in all_trees(n): d.setdefault(shape(t), t)
    return list(d.values())
def scores(adj, n):
    """min-plus over both states, not Fitch, all characters at once"""
    F = np.arange(1 << n)
    def cost(p, v):
        if v < 100:
            one = (F >> v & 1).astype(np.int8); t = [99 * one, 99 * (1 - one)]
        else: t = [np.zeros(1 << n, np.int8)] * 2
        for w in adj[v]:
            if w != p:
                s = cost(v, w); t = [t[0] + np.minimum(s[0], s[1] + 1), t[1] + np.minimum(s[1], s[0] + 1)]
        return t
    return np.minimum(*cost(None, max(adj))).astype(np.int64)
def diff(T, S, n):
    t, s = scores(T, n), scores(S, n)
    return np.bincount(t, weights=s - t, minlength=n + 1).astype(np.int64)
def fewest(sets, full):
    """fewest disjoint leaf sets from the list that cover everything"""
    @lru_cache(None)
    def go(rest):
        if not rest: return 0
        low = rest & -rest
        return 1 + min(go(rest ^ b) for b in sets if b & low and b & rest == b)
    return go(full)

print("Part 1: all pairs, common subtrees by the literal definition")
for n in range(4, 9):
    best = {}; pairs = 0
    pS = [(S, parts(S)) for S in all_trees(n)]
    sc = [scores(S, n) for S, _ in pS]
    for T in shapes(n):
        pT, t = parts(T), scores(T, n)
        for (S, q), s in zip(pS, sc):
            m = fewest([b for b, _ in pT & q], (1 << n) - 1)
            assert (m <= 3) == (pT == q)            # at most three subtrees: exactly the equal trees
            if pT == q: continue
            pairs += 1
            d = np.bincount(t, weights=s - t, minlength=n)
            for k in range(1, n):
                key = (m, k, n >= 3 * k + 3); best[key] = min(best.get(key, 10**9), int(d[k]))
    assert all(v > 0 for (m, k, r), v in best.items() if r)
    print(f" n={n} pairs={pairs} fewest subtrees: {sorted({m for m, _, _ in best})}; smallest difference in range, by (subtrees, k):",
          {(m, k): v for (m, k, r), v in sorted(best.items()) if r},
          "one leaf short, n = 3k + 2:", {(m, k): v for (m, k, r), v in sorted(best.items()) if n == 3 * k + 2}, flush=True)

# ---------- plans: pairs of different trees on m leaves without a common cherry, one per orbit
def cherries(adj): return {b for b, x in parts(adj) if bin(b).count('1') == 2}
def splits(adj, m): return frozenset(b if b & 1 else (1 << m) - 1 - b for b, _ in parts(adj))
def plans(m, dedupe=True):
    perms = list(itertools.permutations(range(m))) if dedupe else []
    tab = [[sum(1 << p[i] for i in range(m) if b >> i & 1) for b in range(1 << m)] for p in perms]
    full = (1 << m) - 1; seen = set(); out = []
    for T in shapes(m):
        cT, sT = cherries(T), splits(T, m)
        for S in all_trees(m):
            sS = splits(S, m)
            if sS == sT or cT & cherries(S): continue
            if dedupe:
                if (sT, sS) in seen: continue
                for t in tab:
                    f = lambda s: frozenset(t[b] if t[b] & 1 else full - t[b] for b in s)
                    seen.add((f(sT), f(sS)))
            out.append((T, S))
    return out
def random_rooted(leaves):
    if len(leaves) == 1: return leaves[0]
    i = rnd.randrange(1, len(leaves)); return (random_rooted(leaves[:i]), random_rooted(leaves[i:]))
def fill(adj, blocks):
    """replace the leaf i by the rooted tree blocks[i]"""
    a = {}; new = itertools.count(1000)
    def link(u, v): a.setdefault(u, set()).add(v); a.setdefault(v, set()).add(u)
    def hang(r, above):
        if isinstance(r, tuple):
            v = next(new); link(above, v); hang(r[0], v); hang(r[1], v)
        else: link(above, r)
    for u, v in edges(adj):
        if u >= 100: link(u, v)
        else: hang(blocks[u], v)
    return a
# weights of a block with d leaves: characters by (number of changes, message), counted on a real rooted tree
@lru_cache(None)
def block_weights(d):
    r = random_rooted(list(range(d))); w = {m: [0] * (d + 1) for m in (0, 1, None)}
    for f in range(1 << d):
        def c(r):
            if not isinstance(r, tuple): return (0, 99) if f >> r & 1 == 0 else (99, 0)
            x, y = c(r[0]), c(r[1])
            return tuple(min(x[s], x[1 - s] + 1) + min(y[s], y[1 - s] + 1) for s in (0, 1))
        z, o = c(r); w[None if z == o else 0 if z < o else 1][min(z, o)] += 1
    return w
def partial(adj, m):
    """score of every partial character (0, 1, None)^m"""
    out = {}
    for s in itertools.product((0, 1, None), repeat=m):
        def c(p, v):
            t = [0, 0]
            if v < 100: t = [0, 0] if s[v] is None else [99 * (s[v] != q) for q in (0, 1)]
            for w in adj[v]:
                if w != p:
                    x = c(v, w); t = [t[q] + min(x[q], x[1 - q] + 1) for q in (0, 1)]
            return t
        out[s] = min(c(None, max(adj)))
    return out
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
def weighted(T, S, m, choices):
    """excess for all sizes in the list, by summing out one block after the other"""
    pt, ps = partial(T, m), partial(S, m)
    base = {}
    for s in pt:
        base[s] = np.zeros(m + 1, object); base[s][pt[s]] = ps[s] - pt[s]
    L = m + 1 + 3 * m
    def go(tab, i, sizes):
        if i == m: yield sizes, tab[()]; return
        for d in sorted({c[i] for c in choices if c[:i] == sizes}):
            w = block_weights(d); new = {}
            for s, p in tab.items():
                q = np.array(mul(list(p), w[s[0]]), object)
                new[s[1:]] = new[s[1:]] + q if s[1:] in new else q
            yield from go(new, i + 1, sizes + (d,))
    return dict(go(base, 0, ()))

print("Part 2: plans filled with real rooted trees")
P = {m: plans(m) for m in (4, 5, 6)}
print(" plans:", {m: len(p) for m, p in P.items()}); assert [len(P[m]) for m in P] == [1, 2, 18]
for n, k in ((9, 2), (12, 3)):
    low = 10**9; below = 10**9; cnt = 0
    for m in P:
        comps = [c for c in itertools.product(range(1, n), repeat=m) if sum(c) == n] if m < 6 or n < 12 else \
                rnd.sample([c for c in itertools.product(range(1, n - 4), repeat=m) if sum(c) == n], 25)
        for T, S in P[m]:
            W = weighted(T, S, m, comps)
            for c in comps if len(comps) <= 60 else rnd.sample(comps, 60):
                o = list(range(n)); rnd.shuffle(o); it = iter(o)
                bl = [random_rooted([next(it) for _ in range(d)]) for d in c]
                d = diff(fill(T, bl), fill(S, bl), n); cnt += 1
                w = [int(x) for x in W[c]] + [0] * n
                assert [int(x) for x in d] == w[:n + 1] and not any(w[n + 1:]), (c, d, w)
                low = min(low, int(d[k])); below = min(below, int(d[k + 1]))
    assert low > 0
    print(f" n={n}, k={k}: {cnt} pairs, smallest difference {low}; for k={k+1} (outside) {below}; weighted form = real count", flush=True)

print("Part 3: P* for all sizes 1, 2, 3")
def smallest(poly, n, extra=0, amax=40):
    """list of violations of P*, slack n + 2a - 3k - 3 from -extra to 3"""
    bad = []
    for a in range(amax + 1):
        for k in {(n + 2 * a - 3 - s) // 3 for s in range(-extra, 4) if (n + 2 * a - 3 - s) % 3 == 0}:
            if k >= 1 and sum(comb(a, k - i) * 2 ** (k - i) * int(c) for i, c in enumerate(poly) if i <= k) <= 0: bad.append((a, k))
    return bad
for m in P:
    ch = list(itertools.product((1, 2, 3), repeat=m)); fails = []; cases = 0; control = 0
    for j, (T, S) in enumerate(P[m]):
        for c, p in weighted(T, S, m, ch).items():
            cases += 1; b = smallest(p, sum(c), amax=40 if m < 6 else 16)
            if b: fails.append((c, b[:3]))
            if cases % 10 == 0: control += bool(smallest(p, sum(c), 1, 10))
    print(f" m={m}: {cases} cases, violated: {fails}; control with the wrong range n + 2a >= 3k + 2, every tenth case: {control} violated", flush=True)
    assert [c for c, _ in fails] == ([(2, 2, 2, 2)] if m == 4 else [])
sample = rnd.sample(plans(7, False), 12); bad = 0; cases = 0
for T, S in sample:
    ch = [tuple(rnd.choice((1, 2, 3)) for _ in range(7)) for _ in range(20)]
    for c, p in weighted(T, S, 7, ch).items(): cases += 1; bad += bool(smallest(p, sum(c), amax=16))
print(f" m=7, sample: {cases} cases, violated: {bad}")
