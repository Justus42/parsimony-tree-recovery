"""Exact small-case checks of the steps in BEWEIS.md (standard library only, about 2 minutes).

Every check is an assertion on exact integers or fractions.  This is a test of the statements, not a proof.
Usage: python3 check_steps.py
"""
import itertools, math, random
from collections import defaultdict
from fractions import Fraction as F

OPP = {'a': 'b', 'b': 'a', '*': None}
ZS = [F(1, 28), F(1, 3), F(1)]


def join(p, q):
    if p == '*': return q
    if q == '*' or p == q: return p
    return '*'


def cost(p, q): return int(OPP[p] == q)


# ---------- trees: adjacency lists, leaves 0..n-1, inner nodes >= 100 ----------
def random_tree(leaves, rng):
    adj, new = {}, 100
    a, b = leaves[0], leaves[1]
    adj[a], adj[b] = [b], [a]
    for l in leaves[2:]:
        x = rng.choice(sorted(adj)); y = rng.choice(adj[x])
        adj[x].remove(y); adj[y].remove(x)
        adj[new] = [x, y, l]; adj[x].append(new); adj[y].append(new); adj[l] = [new]; new += 1
    return adj


def message(adj, x, v, parent, dead=()):
    """(message, cost) of the subtree at v seen from parent; edges in dead send '*' and cost 0"""
    if frozenset((v, parent)) in dead: return '*', 0
    if v < 100: return x[v], 0
    m, c = '*', 0
    for w in adj[v]:
        if w != parent:
            r, d = message(adj, x, w, v, dead)
            c += d + cost(m, r); m = join(m, r)
    return m, c


def score(adj, x):
    l = min(adj); m, c = message(adj, x, adj[l][0], l)
    return c + cost(x[l], m)


def status(adj, x, i, dead=()):
    r = message(adj, x, adj[i][0], i, dead)[0]
    return 'z' if r == '*' else 'u' if r == x[i] else 'd'


def leaves_below(adj, v, parent):
    if v < 100: return frozenset([v])
    return frozenset().union(*(leaves_below(adj, w, v) for w in adj[v] if w != parent))


def path(adj, i, j):
    def go(v, p):
        if v == j: return [v]
        for w in adj[v]:
            if w != p:
                q = go(w, v)
                if q: return [v] + q
    return go(i, None)


def colourings(leaves):
    for w in itertools.product('ab', repeat=len(leaves)): yield dict(zip(leaves, w))


# ---------- section 2: counting ----------
def XY(m, z):
    X, Y = F(1), F(0)
    for _ in range(m - 1): X, Y = X + Y, 2 * z * X
    return X, Y


def layer(n, v):                                     # |A_v| for n leaves
    if v == 0: return 2
    return 2 ** v * (math.comb(n - 1 - v, v) + math.comb(n - v, v))


def check_counting(rng):
    for n in range(4, 11):
        for _ in range(3):
            T = random_tree(list(range(n)), rng)
            h = defaultdict(int); st = defaultdict(int)
            for x in colourings(range(n)):
                t = score(T, x); h[t] += 1; st[t, status(T, x, 0)] += 1
            assert all(h[v] == layer(n, v) for v in range(n // 2 + 1))
            for z in ZS:
                X, Y = XY(n, z); Z = sum(c * z ** v for v, c in h.items())
                assert Z == 2 * X + Y
                X, Y = XY(n - 1, z)
                assert sum(c * z ** v for (v, s), c in st.items() if s == 'u') == 2 * X
                assert sum(c * z ** v for (v, s), c in st.items() if s == 'd') == 2 * z * X
    for n in range(6, 400):
        R = [F(layer(n, v + 1), layer(n, v)) for v in range(n // 2)]
        for v, r in enumerate(R):
            assert r == F(2 * (2 * n - 3 * v - 3) * (n - 2 * v) * (n - 2 * v - 1), (2 * n - 3 * v) * (v + 1) * (n - v - 1))
            assert v == 0 or r <= R[v - 1]
            if v >= 1 and r: assert 1 / r >= F(v + 1, 2 * n)
    # finite size: |g(n) - g| <= 8 * 2^-n, checked through the positive root y of y^2 + y = 2z
    for z in ZS:
        y = (math.sqrt(1 + 8 * z) - 1) / 2
        for n in range(2, 40):
            X, Y = XY(n - 1, z)
            assert abs(float(X / ((1 + z) * X + Y)) - 1 / (1 + float(z) + y)) <= 8 * 2.0 ** -n + 1e-12
    print('counting, layer formula, log-concavity, single-leaf status: ok')


# ---------- section 3: equal pairs and decoupling ----------
def check_decoupling(rng):
    for n in (7, 8, 9, 10):
        for _ in range(8):
            T = random_tree(list(range(n)), rng)
            i, j = rng.sample(range(n), 2)
            p = path(T, i, j); inner = p[1:-1]
            hang = [next(w for w in T[v] if w not in p) for v in inner]
            pairs = [(q, q + 1) for q in range(0, len(inner) - 1, 2)]
            both, one, rest = defaultdict(F), defaultdict(F), {}
            for x in colourings(range(n)):
                r = [message(T, x, w, v)[0] for w, v in zip(hang, inner)]
                for a, b in pairs:
                    if r[a] == r[b] != '*':
                        t = score(T, x); si, sj = status(T, x, i), status(T, x, j)
                        for z in ZS[1:]:
                            one[z, a, r[a], si] += z ** t; both[z, a, r[a], si, sj] += z ** t
                        break
            for (z, a, c, si, sj), w in both.items():
                # tree with everything up to the pair replaced by one leaf
                m = n - 1 - sum(len(leaves_below(T, h, v)) for h, v in list(zip(hang, inner))[:a + 2]) + 1
                X, Y = XY(m - 1, z); g = X / ((1 + z) * X + Y)
                if sj == 'u': assert w == one[z, a, c, si] * g
                if sj == 'd': assert w == one[z, a, c, si] * z * g
    # probability of an equal pair, given everything else, is at least z^2/8: worst case over path surroundings
    for z in ZS:
        for m1, m2 in itertools.product(range(1, 9), repeat=2):
            w = {(r, q): (XY(m1, z)[1] if r == '*' else XY(m1, z)[0]) * (XY(m2, z)[1] if q == '*' else XY(m2, z)[0])
                 for r in 'ab*' for q in 'ab*'}
            for l, e in itertools.product('ab*', repeat=2):
                tot = {k: v * z ** (cost(l, k[0]) + cost(join(l, k[0]), k[1]) + cost(join(join(l, k[0]), k[1]), e)) for k, v in w.items()}
                assert (tot['a', 'a'] + tot['b', 'b']) / sum(tot.values()) >= z * z / 8
    print('decoupling at the first equal pair, pair probability: ok')


# ---------- section 4: cutting ----------
def cut_tree(adj, W):
    """greedy cuts from a root; returns list of cut edges and components (sets of leaves, number of cuts)"""
    cuts, comps = [], []
    def go(v, p):                                    # value, leaves, cuts of the open component below v
        if v < 100: w, L, q = 1, {v}, 0
        else:
            w, L, q = 0, set(), 0
            for c in adj[v]:
                if c != p:
                    a, b, d = go(c, v); w += a; L |= b; q += d
        if p is not None and w >= W:
            assert w < 2 * W
            cuts.append(frozenset((v, p))); comps.append((L, q + 1)); return F(W, 2), set(), 1
        return w, L, q
    r = min(adj)
    w, L, q = go(adj[r][0], r)                       # root leaf joins the last component
    comps.append((L | {r}, q))
    return cuts, comps


def check_cutting(rng):
    for n in (30, 60, 200):
        for W in (4, 6, 10, 16):
            for _ in range(10):
                T = random_tree(list(range(0, min(n, 100))), rng); N = min(n, 100)
                cuts, comps = cut_tree(T, W)
                assert len(cuts) <= 2 * N / W and all(len(L) <= 2 * W and q <= 4 for L, q in comps)
                assert sorted(l for L, _ in comps for l in L) == list(range(N))
                dead = set(cuts)
                for _ in range(3):
                    x = {i: rng.choice('ab') for i in range(N)}
                    s = 0
                    for L, _ in comps:               # score of the component: cut edges are silent
                        if L:
                            l = min(L); m, c = message(T, x, T[l][0], l, dead); s += c + cost(x[l], m)
                    assert s <= score(T, x) <= s + len(cuts)
                    for i in range(N):               # screened from all cuts -> same status
                        if screened(T, x, i, dead): assert status(T, x, i) == status(T, x, i, dead)
    print('cutting, additivity up to the number of cuts, screening: ok')


def screened(T, x, i, dead):
    ok = True
    def has_cut(v, p):
        return frozenset((v, p)) in dead or (v >= 100 and any(has_cut(w, v) for w in T[v] if w != p))
    def go(v, p, hang):                              # hang: messages of cut-free hanging subtrees, None otherwise
        nonlocal ok
        if frozenset((v, p)) in dead:
            if not any(hang[q] == hang[q + 1] and hang[q] in ('a', 'b') for q in range(0, len(hang) - 1, 2)): ok = False
            return
        if v < 100: return
        ch = [w for w in T[v] if w != p]
        for w, o in (ch, ch[::-1]): go(w, v, hang + [None if has_cut(o, v) else message(T, x, o, v)[0]])
    go(T[i][0], i, [])
    return ok


# ---------- section 8: the four recoloured characters ----------
def blocks(T, S, n):
    """merge common cherries; returns two blocks forming a cherry in T but not in S"""
    def clade(adj):                                  # all rooted subtrees as (leaf set, edge)
        return {leaves_below(adj, v, p): (v, p) for p in adj for v in adj[p]}
    CT, CS = clade(T), clade(S)
    B = {frozenset([i]) for i in range(n)}
    while True:
        ch = lambda C: {frozenset((a, b)) for a, b in itertools.combinations(B, 2) if a | b in C}
        t, s = ch(CT), ch(CS)
        if t & s:
            a, b = sorted(t & s, key=lambda q: sorted(map(sorted, q)))[0]
            B = B - {a, b} | {a | b}; continue
        return sorted(t, key=lambda q: sorted(map(sorted, q)))[0], CT, CS


def colour_root(shape, x):
    """make the message of a rooted subtree (nested pairs of leaves) coloured by complementing one child clade"""
    def go(s):                                       # returns message, cost
        if isinstance(s, int): return x[s], 0
        (p, c), (q, d) = go(s[0]), go(s[1])
        return join(p, q), c + d + cost(p, q)
    def lv(s): return [s] if isinstance(s, int) else lv(s[0]) + lv(s[1])
    m, c = go(shape)
    if m != '*': return dict(x), 0
    s = shape
    while go(s[0])[0] == '*': s = s[0]               # both children send '*': continue on the left
    y = {i: OPP[v] if i in lv(s[1]) else v for i, v in x.items()}
    x, old = y, c
    m, c = go(shape)
    assert m != '*' and c == old - 1
    return y, 1


def check_colouring_map(rng):
    def rnd(l):
        if len(l) == 1: return l[0]
        c = rng.randrange(1, len(l)); return (rnd(l[:c]), rnd(l[c:]))
    for m in range(2, 11):
        for _ in range(6):
            sh, pre = rnd(list(range(m))), defaultdict(int)
            for x in colourings(range(m)):
                y, _ = colour_root(sh, x); pre[tuple(y.values())] += 1
            assert max(pre.values()) <= m            # unchanged, or changed at one of m - 1 inner nodes


def check_missing_split(rng):
    found = 0
    for n in (5, 6, 7, 8, 9, 10):
        for _ in range(25):
            T, S = random_tree(list(range(n)), rng), random_tree(list(range(n)), rng)
            full = lambda adj: {leaves_below(adj, v, p) for p in adj for v in adj[p]}
            if full(T) == full(S): continue
            (b1, b2), CT, CS = blocks(T, S, n)
            p = path(S, *(CS[b][0] for b in (b1, b2)))
            hang = [(next(w for w in S[v] if w not in p), v) for v in p[1:-1]]
            assert len(hang) >= 2
            for x in colourings(range(n)):
                r1, r2 = (message(S, x, *CS[b])[0] for b in (b1, b2))
                assert (r1, r2) == tuple(message(T, x, *CT[b])[0] for b in (b1, b2))
                h = [message(S, x, *w)[0] for w in hang]
                if '*' in (r1, r2) or (h[0], h[1], h[-1]) != ('a', 'b', 'b'): continue
                orbit = [{i: OPP[c] if (i in b1 and e1) or (i in b2 and e2) else c for i, c in x.items()} for e1 in (0, 1) for e2 in (0, 1)]
                assert any(score(T, y) != score(S, y) for y in orbit); found += 1
    check_colouring_map(rng)
    # abstract version with arbitrary middle part of the path
    for p in range(2, 10):
        for mid in itertools.product('ab*', repeat=max(0, p - 3)):
            cs = ('a', 'b') + (mid + ('b',) if p > 2 else ())
            s = {}
            for q in itertools.product('ab', repeat=2):
                m, c = q[0], 0
                for r in cs: c += cost(m, r); m = join(m, r)
                s[q] = c + cost(m, q[1])
            for r in 'ab*': assert len({s[q] - cost(*q) - cost(join(*q), r) for q in s}) > 1
    print('missing cherry forces s != t in every orbit:', found, 'characters ok')


# ---------- section 6: flow weights ----------
def check_weights():
    for den in (2, 3, 5, 10, 40):
        q = 1 - F(1, den); de = (1 / q - 1) / 2; D = 1 + de
        if de > 1: continue
        A = (D + 2 * q * de) / (1 - q); E = math.ceil(A / de) + 1
        al = lambda e: min(A, de * max(e - 1, 0))
        be = [D + q * al(1) - al(0)]
        for e in range(1, E + 20): be.append(max(F(0), D + q * al(e + 1) + q * be[e - 1] - al(e)))
        for e in range(E + 20):
            assert al(e) + be[e] <= min(A, D + e) and (e <= E or be[e] == 0)
            assert al(e) + be[e] >= D + q * al(e + 1) + q * (be[e - 1] if e else 0)
            if e: assert q * (al(e + 1) + be[e - 1]) <= e
    print('flow weights: ok')


if __name__ == '__main__':
    rng = random.Random(1)
    check_counting(rng); check_decoupling(rng); check_cutting(rng); check_missing_split(rng); check_weights()
