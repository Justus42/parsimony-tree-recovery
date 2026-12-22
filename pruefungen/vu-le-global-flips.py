"""Independent check of the steps of Vu-Le's leaf-flip proof on small trees.
Written from the statements only; no code taken from the checked repository
(github.com/vltanh/phylogenetics-open-questions, commit a657f5f).

Usage: python3 vu-le-global-flips.py small        all pairs up to n=9, random pairs n=12,14,17
       python3 vu-le-global-flips.py large SEED   k=3, n=26 by full enumeration (SEED 0: caterpillar)
Trees: adjacency lists, leaves 0..n-1. Characters: all 2^n maps (both complements)."""
import itertools, random, sys, time
import numpy as np

def star():                       # tree on 3 leaves as edge list
    return [(0, -1), (1, -1), (2, -1)]

def all_trees(n):
    """all labelled unrooted binary trees by leaf insertion"""
    level = [star()]
    for leaf in range(3, n):
        level = [insert(t, i, leaf) for t in level for i in range(len(t))]
    return level

def insert(t, i, leaf):
    u, v = t[i]; w = -(leaf - 1)          # new inner node: -2, -3, ...
    return t[:i] + t[i+1:] + [(u, w), (w, v), (leaf, w)]

def random_tree(n, rng):
    t = star()
    for leaf in range(3, n): t = insert(t, rng.randrange(len(t)), leaf)
    return t

def adj(t):
    a = {}
    for u, v in t: a.setdefault(u, []).append(v); a.setdefault(v, []).append(u)
    return a

def splits(t, n):
    a = adj(t); out = set()
    for u, v in t:
        seen = {u, v}; st = [u]; side = 0
        while st:
            x = st.pop()
            if x >= 0: side |= 1 << x
            for y in a[x]:
                if y not in seen: seen.add(y); st.append(y)
        out.add(min(side, (1 << n) - 1 - side))
    return frozenset(out)

def shape(t):
    a = adj(t)
    def rec(x, p): return '(' + ''.join(sorted(rec(y, x) for y in a[x] if y != p)) + ')'
    return min(rec(v, None) for v in a)

def bits(n):
    x = np.arange(1 << n, dtype=np.int64)
    return [((x >> i) & 1).astype(np.uint8) for i in range(n)]

def fitch(t, n, B):
    """score of all characters; sets coded 1={0}, 2={1}, 3={0,1}; rooted at leaf 0"""
    a = adj(t); score = np.zeros(1 << n, np.uint8)
    def rec(x, p):
        if x >= 0: return (B[x] + 1).astype(np.uint8)
        l, r = (rec(y, x) for y in a[x] if y != p)
        i = l & r; e = i == 0
        np.add(score, e, out=score)
        return np.where(e, l | r, i)
    top = rec(a[0][0], 0)
    return score + ((top & (B[0] + 1)) == 0)

def sankoff(t, n, B):
    """second method: min-cost recursion, rooted at an inner node"""
    a = adj(t)
    def rec(x, p):
        if x >= 0:
            b = B[x].astype(np.int16); return b * 99, (1 - b) * 99
        c0 = c1 = 0
        for y in a[x]:
            if y != p:
                d0, d1 = rec(y, x)
                c0 = c0 + np.minimum(d0, d1 + 1); c1 = c1 + np.minimum(d1, d0 + 1)
        return c0, c1
    return np.minimum(*rec(-1, None)).astype(np.uint8)

def brute(t, n):
    """third method: enumerate every extension (definition, tiny n)"""
    inner = sorted({v for e in t for v in e if v < 0}); res = []
    for x in range(1 << n):
        best = 99
        for c in itertools.product((0, 1), repeat=len(inner)):
            g = dict(zip(inner, c)); g.update({i: x >> i & 1 for i in range(n)})
            best = min(best, sum(g[u] != g[v] for u, v in t))
        res.append(best)
    return np.array(res, np.uint8)

def lemma1(t, n, B, v):
    """all identities in the proof of Lemma 1, for every character"""
    a = adj(t); N = 1 << n; msg = {}
    def join(p, q): i = p & q; return np.where(i == 0, 3, i).astype(np.uint8)
    def m(u, w):                              # message u -> w
        if (u, w) not in msg:
            if u >= 0: msg[u, w] = (B[u] + 1).astype(np.uint8)
            else:
                p, q = (m(y, u) for y in a[u] if y != w); msg[u, w] = join(p, q)
        return msg[u, w]
    for u, w in t: m(u, w); m(w, u)
    Z = lambda: np.zeros(N, np.int32)
    cB, cC, cE, D, h = [Z(), Z()], [Z(), Z()], [Z(), Z()], Z(), Z()
    for x in a:
        if x < 0:
            tr = [msg[y, x] for y in a[x]]
            f = {c: sum((q == c).astype(np.int32) for q in tr) for c in (1, 2, 3)}
            for c in (0, 1):
                cB[c] += (f[c+1] == 2) & (f[3] == 1)
                cC[c] += (f[c+1] == 2) & (f[2-c] == 1)
                cE[c] += (f[c+1] == 1) & (f[3] == 2)
            D += (f[1] == 1) & (f[2] == 1)
    for u, w in t:
        if u < 0 and w < 0: h += (msg[u, w] & msg[w, u]) == 0
    idx = np.arange(N); V = v.astype(np.int32)
    U, Dn, Zr = [Z(), Z()], [Z(), Z()], [Z(), Z()]
    for i in range(n):
        d = V[idx ^ (1 << i)] - V
        assert abs(d).max() <= 1
        r = msg[a[i][0], i]                   # received message predicts the flip
        pred = np.where(r == 3, 0, np.where(r == B[i] + 1, 1, -1))
        assert (pred == d).all()
        for c in (0, 1):
            on = B[i] == c
            U[c] += on & (d == 1); Dn[c] += on & (d == -1); Zr[c] += on & (d == 0)
    pos = V > 0
    for c in (0, 1):
        assert (Zr[c] + cB[c] + 2*cE[c] == 2*cC[c] + cE[c])[pos].all()
        assert (cC[c] + D == h + Dn[1-c])[pos].all()
        assert (cC[c] == V - Dn[c])[pos].all()
        assert (2*V - Zr[c] - 2*Dn[c] == cB[c] + cE[c])[pos].all()
        assert ((U[c] == 0) | (cB[c] > 0))[pos].all()
    assert (V + h == cC[0] + cC[1] + D)[pos].all()
    u, d = U[0] + U[1], Dn[0] + Dn[1]
    assert (d <= 2*V).all() and (u - d >= n - 4*V).all()
    assert (u - d > n - 4*V)[(n > 4*V) & pos].all()

def pair(tv, sv, n, detail=False):
    """equal distribution, inequality (loss), Lemma 2 for all j. returns gaps G_k"""
    K = n // 2 + 2
    T, S = tv.astype(np.int64), sv.astype(np.int64)
    assert (np.bincount(T, minlength=K) == np.bincount(S, minlength=K)).all()
    P = np.bincount(T, weights=np.maximum(S - T, 0), minlength=K).astype(np.int64)
    G = np.bincount(T, weights=S - T, minlength=K).astype(np.int64)
    assert P[0] == 0 and P[1] > 0
    for k in range(1, K): assert G[k] >= P[k] - P[:k].sum()
    for j in range(1, K - 1):
        assert 3*(n-4*j-4)*P[j] <= 6*(j+1)*P[j+1] + 2*(j+2)*P[j-1]
    if detail:                                # pointwise bounds inside Lemma 2
        idx = np.arange(1 << n)
        for j in range(1, K - 1):
            on = (T == j) & (S > j); g = S - j; tot = np.zeros(1 << n, np.int64)
            inc = np.zeros(1 << n, np.int64); dec = np.zeros(1 << n, np.int64)
            for i in range(n):
                y = idx ^ (1 << i); dt, ds = T[y] - T, S[y] - S
                q = np.where(on, ds + (g - 1) * (dt == 1), 0); tot += q
                same = (T == j) & (dt == 0)
                assert (q <= np.maximum(S[y]-j, 0) - np.maximum(S-j, 0))[same].all()
                assert (q <= np.maximum(S[y]-j-1, 0))[on & (dt == 1)].all()
                inc += np.where((dt == 1), q, 0)[y] * (dt == -1)
                b = np.maximum(np.where(dt == -1, q, 0), 0); dec += b[y]
            assert (tot >= (n-4*j-4)*g)[on].all()
            assert (inc <= 2*(j+1)*np.maximum(S-T, 0))[T == j+1].all()
            assert (3*dec <= 2*(j+2)*np.maximum(S-T, 0))[T == j-1].all()
    return G

def nni(t, rng):
    a = adj(t); inner = [e for e in t if e[0] < 0 and e[1] < 0]
    u, v = rng.choice(inner)
    x = rng.choice([y for y in a[u] if y != v]); y = rng.choice([z for z in a[v] if z != u])
    r = []
    for e in t:
        s = set(e)
        if s == {u, x}: r.append((v, x))
        elif s == {v, y}: r.append((u, y))
        else: r.append(e)
    return r

def small():
    t0 = time.time(); rng = random.Random(1)
    for n in range(4, 7):
        B = bits(n)
        for t in all_trees(n):
            f = fitch(t, n, B)
            assert (f == sankoff(t, n, B)).all() and (f == brute(t, n)).all()
    print('three scoring methods agree on all trees, n=4..6', flush=True)
    for n in range(4, 10):
        B = bits(n); tr = all_trees(n); reps = {}
        for t in tr: reps.setdefault(shape(t), t)
        V = [fitch(t, n, B) for t in tr]
        for t in (tr if n <= 7 else reps.values()): lemma1(t, n, B, fitch(t, n, B))
        assert len({splits(t, n) for t in tr}) == len(tr)
        mn = {}; cnt = 0
        for t in reps.values():
            st = splits(t, n); tv = fitch(t, n, B)
            for s, sv in zip(tr, V):
                if splits(s, n) == st if n <= 7 else (sv == tv).all(): continue
                G = pair(tv, sv, n, detail=(n <= 7)); cnt += 1
                for k in range(1, n//2 + 1): mn[k] = min(mn.get(k, 10**9), int(G[k]))
        print(f'n={n}: {len(tr)} trees, {len(reps)} shapes, {cnt} pairs, min G_k = {mn}, {time.time()-t0:.0f}s', flush=True)
    for n, rep in ((12, 60), (14, 30), (17, 12)):
        B = bits(n); mn = {}
        for _ in range(rep):
            t = random_tree(n, rng); tv = fitch(t, n, B)
            assert (tv == sankoff(t, n, B)).all()
            lemma1(t, n, B, tv)
            for s in (nni(t, rng), random_tree(n, rng)):
                if splits(s, n) == splits(t, n): continue
                G = pair(tv, fitch(s, n, B), n, detail=n <= 14)
                for k in range(1, n//2 + 1): mn[k] = min(mn.get(k, 10**18), int(G[k]))
        print(f'n={n}: random+NNI pairs ok, min G_k = {mn}, {time.time()-t0:.0f}s', flush=True)

def caterpillar(n):
    t = star()
    for leaf in range(3, n): t = insert(t, len(t) - 1, leaf)
    return t

def fitch_block(t, n, lo, size):
    """scores of the characters lo..lo+size-1, last leaf fixed to state 0"""
    a = adj(t); x = np.arange(lo, lo + size, dtype=np.int32); score = np.zeros(size, np.uint8)
    leaf = [np.where((x >> i) & 1, 2, 1).astype(np.uint8) for i in range(n - 1)]
    leaf.append(np.ones(size, np.uint8))
    def rec(v, p):
        if v >= 0: return leaf[v]
        l, r = (rec(y, v) for y in a[v] if y != p)
        i = l & r; e = i == 0
        np.add(score, e, out=score)
        return i | ((l | r) * e)
    top = rec(a[0][0], 0)
    return (score + ((top & leaf[0]) == 0)).astype(np.int64)

def large(seed, n=26, size=1 << 20, L=16):
    """k=3, n=26 lies inside the claimed range 3n >= 25k+1; exact sums over all characters"""
    rng = random.Random(seed)
    t = caterpillar(n) if seed == 0 else random_tree(n, rng)
    comp = [('nni', nni(t, rng)), ('nni', nni(t, rng)), ('random', random_tree(n, rng))]
    G, P, cS = (np.zeros((3, L)) for _ in range(3)); cT = np.zeros(L)
    for lo in range(0, 1 << (n - 1), size):
        T = fitch_block(t, n, lo, size); cT += np.bincount(T, minlength=L)
        for q, (_, s) in enumerate(comp):
            S = fitch_block(s, n, lo, size); cS[q] += np.bincount(S, minlength=L)
            G[q] += np.bincount(T, weights=S - T, minlength=L)
            P[q] += np.bincount(T, weights=np.maximum(S - T, 0), minlength=L)
    G *= 2; P *= 2                            # both complementary characters
    for q, (name, s) in enumerate(comp):
        assert splits(s, n) != splits(t, n) and (cS[q] == cT).all()
        for j in range(1, L - 2):
            assert 3*(n-4*j-4)*P[q][j] <= 6*(j+1)*P[q][j+1] + 2*(j+2)*P[q][j-1]
        for j in (1, 2, 3):
            assert 2*P[q][j-1] <= P[q][j] and P[q][:j].sum() < P[q][j]
            assert G[q][j] >= P[q][j] - P[q][:j].sum() > 0
        print(f'n={n} seed={seed} {name}: G_1..G_3 =', G[q][1:4].astype(int).tolist())

if __name__ == '__main__':
    if sys.argv[1:2] == ['large']: large(int(sys.argv[2]))
    else: small()
