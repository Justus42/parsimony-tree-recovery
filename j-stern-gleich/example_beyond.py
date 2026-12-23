"""Is the theorem really wider than 'one regraft' and 'at most six common blocks'?  One explicit pair, checked by brute force.
R: three arms with a leaves each hanging off a centre.  T = R + cherry {i,j} at the end of arm 3, S = R + i at the end of arm 1 + j at the
end of arm 2.  Checked: S is not among the trees obtained from T by moving a single subtree, and T, S have no common rooted subtree with
more than one leaf, so the number of common blocks is n."""
import sys

def caterpillar_arm(names):
    t = names[0]
    for x in names[1:]:
        t = (t, x)
    return t

def splits(t, X):
    out = set()
    def rec(v):
        s = frozenset().union(*map(rec, v)) if isinstance(v, tuple) else frozenset([v])
        if 1 < len(s) < len(X) - 1:
            out.add(min(s, X - s, key=lambda a: (len(a), sorted(a))))
        return s
    rec(t)
    return frozenset(out)

def adjacency(t):
    adj = {}
    def rec(v):
        me = v if not isinstance(v, tuple) else ('v', len(adj))
        adj[me] = []
        if isinstance(v, tuple):
            for w in v:
                c = rec(w); adj[me].append(c); adj[c].append(me)
        return me
    rec(t)
    return adj

def adj_splits(adj, X):
    out = set()
    for u in adj:
        for v in adj[u]:
            st, side = [(v, u)], set()
            while st:
                a, p = st.pop()
                if a in X: side.add(a)
                st += [(b, a) for b in adj[a] if b != p]
            if 1 < len(side) < len(X) - 1:
                s = frozenset(side); out.add(min(s, X - s, key=lambda a: (len(a), sorted(a))))
    return frozenset(out)

def regrafts(adj, X):
    """all trees obtained by cutting one edge u-v and attaching the part of v anywhere in the rest"""
    res = set()
    for u in list(adj):
        for v in adj[u]:
            if u in X: continue
            a, b = [w for w in adj[u] if w != v]
            t = {k: list(x) for k, x in adj.items() if k != u}
            t[a] = [b if x == u else x for x in t[a]]; t[b] = [a if x == u else x for x in t[b]]
            t[v] = [x for x in t[v] if x != u]
            comp, st = {a}, [a]
            while st:
                for y in t[st.pop()]:
                    if y not in comp: comp.add(y); st.append(y)
            for c in comp:
                for d in t[c]:
                    if str(c) < str(d):
                        s = {k: list(x) for k, x in t.items()}
                        s[c] = [u if x == d else x for x in s[c]]; s[d] = [u if x == c else x for x in s[d]]
                        s[u] = [c, d, v]; s[v] = s[v] + [u]
                        res.add(adj_splits(s, X))
    return res

def pair(a):
    L = [[f'{c}{r}' for r in range(a)] for c in 'xyw']
    cat = [caterpillar_arm(l) for l in L]
    T = (cat[0], cat[1], caterpillar_arm([('i', 'j')] + L[2]))
    S = (caterpillar_arm(['i'] + L[0]), caterpillar_arm(['j'] + L[1]), cat[2])
    return T, S, frozenset(sum(L, []) + ['i', 'j'])

for a in (2, 3, 4):
    T, S, X = pair(a)
    aT, aS = adjacency(T), adjacency(S)
    sT, sS = adj_splits(aT, X), adj_splits(aS, X)
    assert sT == splits(T, X) and sS == splits(S, X)
    nb = regrafts(aT, X)
    assert sT != sS and len(nb) > len(X)
    cherries = [set(map(tuple, map(sorted, (s for s in x if len(s) == 2)))) for x in (sT, sS)]
    print(f'n = {len(X)}: one regraft of T gives {len(nb)} trees, S among them: {sS in nb}; common cherries: {len(cherries[0] & cherries[1])}; '
          f'common inner edges: {len(sT & sS)}')
