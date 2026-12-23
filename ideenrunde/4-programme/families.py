"""Pairs built from the families that broke V, N and K, at n = 3k+3 and (control) n = 3k+2. Prints 'n k T S' lines."""
import random, sys, itertools
def cat(xs):
    t = xs[0]
    for x in xs[1:]: t = (t, x)
    return t
def bal(xs):
    if len(xs) == 1: return xs[0]
    h = len(xs)//2
    return (bal(xs[:h]), bal(xs[h:]))
def s(t): return str(t).replace(' ', '')
def root0(t):
    """reroot the unrooted tree at leaf 0"""
    adj = {}; c = [1000]
    def go(t):
        if isinstance(t, int): adj.setdefault(t, []); return t
        c[0] += 1; v = c[0]; adj[v] = []
        for x in t: w = go(x); adj[v].append(w); adj[w].append(v)
        return v
    r = go(t); a, b = adj.pop(r); adj[a][adj[a].index(r)] = b; adj[b][adj[b].index(r)] = a
    def out(v, p): return v if v < 1000 else tuple(out(w, v) for w in adj[v] if w != p)
    return s((0, out(adj[0][0], 0)))
def units(ids, pat):
    o, i = [], 0
    while i < len(ids):
        q = pat[len(o) % len(pat)]; o.append(cat(ids[i:i+q])); i += q
    return o
def pairs(n):
    L = list(range(n))
    for pat in ([1], [2], [1, 2], [2, 2, 1], [3], [2, 3], [4], [2, 4]):
        u = units(L, pat); m = len(u)
        # V: unit(s) wander along the caterpillar, one or both ends, also several at once
        for i, j in itertools.permutations(range(m), 2):
            v = u[:i]+u[i+1:]; v.insert(j, u[i]); yield 'V1', cat(u), cat(v)
            if i < j:
                v = u[:]; v[i], v[j] = v[j], v[i]; yield 'V2', cat(u), cat(v)
                yield 'V3', cat(u), cat(u[:i]+u[i:j+1][::-1]+u[j+1:])
        for d in range(1, m): yield 'V4', cat(u), cat(u[d:]+u[:d])
        yield 'V5', cat(u), cat(u[::2]+u[1::2])
        # N: two bushy halves b, d with two small units a, c between them, pushed together; plus the same inside the halves
        for shape in (bal, cat):
            for i, j in itertools.combinations(range(m), 2):
                rest = [x for q, x in enumerate(u) if q not in (i, j)]
                for h in range(1, len(rest)):
                    b, d = rest[:h], rest[h:]; T = ((u[i], shape(b)), (u[j], shape(d)))
                    yield 'N1', T, ((u[i], u[j]), (shape(b), shape(d)))
                    if h > 2 and len(d) > 2:
                        b2 = [b[1], b[0]]+b[2:]; b3 = b[1:]+b[:1]; d3 = d[1:]+d[:1]
                        yield 'N2', T, ((u[i], u[j]), (shape(b3), shape(d3)))
                        yield 'N3', T, ((u[i], shape(b3)), (u[j], shape(d3)))
                        yield 'N4', T, ((u[i], shape(d)), (u[j], shape(b2)))
        # K: chain of cherries, neighbour swaps at several places at once
        for r in (1, 2, 3, 4):
            for pos in itertools.combinations(range(m-1), r):
                if any(q-p < 2 for p, q in zip(pos, pos[1:])): continue
                v = u[:]
                for p in pos: v[p], v[p+1] = v[p+1], v[p]
                yield 'K%d' % r, cat(u), cat(v)
if __name__ == '__main__':
    n, k = int(sys.argv[1]), int(sys.argv[2]); seen = set(); cnt = {}
    for name, T, S in pairs(n):
        for a, b in ((T, S), (S, T)):   # both directions
            l = f'{n} {k} {root0(a)} {root0(b)}'
            if l not in seen: seen.add(l); cnt[name] = cnt.get(name, 0)+1; print(name, l)
    print(cnt, len(seen), file=sys.stderr)
