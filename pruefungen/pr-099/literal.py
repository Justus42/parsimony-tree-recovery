"""python3 literal.py SEED COUNT : random pairs of unrooted trees with 9 to 12 leaves. Membership in the class is decided
from the wording of section 1 (all ways to cut at common inner edges), e from all 2^n characters (hunt.brute).
Then every pair of the class must have e >= 1/100."""
import itertools, random, sys
import numpy as np
from hunt import brute


def rnd_tree(leaves, rng):
    t = [leaves[0]]
    adj = {}
    # as a rooted tree on leaves[1:], rooted at leaves[0]
    def ins(t, x):
        nodes = []
        def walk(s, path):
            nodes.append(path)
            if isinstance(s, tuple):
                walk(s[0], path + (0,)); walk(s[1], path + (1,))
        walk(t, ())
        p = rng.choice(nodes)
        def put(s, p):
            if not p:
                return (s, x)
            return (put(s[0], p[1:]), s[1]) if p[0] == 0 else (s[0], put(s[1], p[1:]))
        return put(t, p)
    t = leaves[1]
    for x in leaves[2:]:
        t = ins(t, x)
    return t


def clades(t, out):
    if not isinstance(t, tuple):
        c = frozenset([t])
    else:
        c = clades(t[0], out) | clades(t[1], out)
    out.add(c)
    return c


def prune_regraft(t, rng, local):
    """move a random clade to a random (or near) other edge"""
    nodes = []
    def walk(s, p):
        nodes.append(p)
        if isinstance(s, tuple):
            walk(s[0], p + (0,)); walk(s[1], p + (1,))
    walk(t, ())
    p = rng.choice([q for q in nodes if q])
    def get(s, p):
        return s if not p else get(s[p[0]], p[1:])
    def cut(s, p):
        if len(p) == 1:
            return s[1 - p[0]]
        return (cut(s[0], p[1:]), s[1]) if p[0] == 0 else (s[0], cut(s[1], p[1:]))
    x, r = get(t, p), cut(t, p)
    nodes.clear()
    walk(r, ())
    if local:
        base = p[:-1]
        nodes.sort(key=lambda q: abs(len(q) - len(base)) + 2 * (q[:len(base)] != base[:len(q)]) + rng.random() * 2)
        q = nodes[min(rng.randrange(4), len(nodes) - 1)]
    else:
        q = rng.choice(nodes)
    def put(s, q):
        if not q:
            return (s, x)
        return (put(s[0], q[1:]), s[1]) if q[0] == 0 else (s[0], put(s[1], q[1:]))
    return put(r, q)


def in_class(T, S, n):
    """T, S rooted at leaf 0. Clades = edges. Try every set of common inner edges as cuts."""
    cT, cS = set(), set()
    clades(T, cT); clades(S, cS)
    top = frozenset(range(1, n))
    inner = [c for c in cT & cS if 1 < len(c) < n - 1]
    diffT, diffS = cT - cS, cS - cT
    for r in range(len(inner), -1, -1):
        for cut in itertools.combinations(inner, r):
            ok, groups, edges = True, [], []
            cs = [top] + list(cut)
            par = {}
            for c in cut:
                par[c] = min((d for d in cs if c < d), key=len)
            arms = {}
            for c in cs:
                kids = [d for d in cut if par[d] == c]
                arms[c] = 1 + len(kids) + len(c - frozenset().union(*kids))
                here = lambda D: any(x < c and not any(x <= k for k in kids) for x in D)
                diff = here(diffT) or here(diffS)
                if diff:
                    groups.append(c)
                    ok &= arms[c] <= 6
                else:
                    ok &= arms[c] == 3
                if not ok:
                    break
            if not ok:
                continue
            # groups on a path of pieces: in the tree of pieces no piece has three directions with groups
            nb = {c: [d for d in cut if par[d] == c] + ([par[c]] if c in par else []) for c in cs}
            def has(c, frm):
                return c in groups or any(has(d, c) for d in nb[c] if d != frm)
            if all(sum(has(d, c) for d in nb[c]) <= 2 for c in cs):
                return len(groups)
    return 0


if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]))
    stat, low, outside = {}, {}, (9, 0)
    for _ in range(int(sys.argv[2])):
        n = rng.choice((9, 9, 10, 10, 11, 12))
        T = rnd_tree(list(range(n)), rng)
        S = T
        for _ in range(rng.choice((1, 1, 2, 2, 3, 4))):
            S = prune_regraft(S, rng, rng.random() < 0.8)
        cT, cS = set(), set()
        clades(T, cT); clades(S, cS)
        if cT == cS:
            continue
        g = in_class(T, S, n)
        e, h = brute((0, T), (0, S), n)
        stat[g] = stat.get(g, 0) + 1
        if g:
            assert e >= 0.01, (T, S, e)
            if g not in low or e < low[g][0]:
                low[g] = (e, n, T, S)
        else:
            outside = min(outside, (e, n))
    print("pairs by number of groups (0 = not in the class):", dict(sorted(stat.items())))
    for g, v in sorted(low.items()):
        print("  %d groups: smallest e = %.4f, n = %d" % (g, v[0], v[1]))
    print("  outside: smallest e = %.4f, n = %d" % outside)
