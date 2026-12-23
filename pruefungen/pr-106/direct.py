"""Independent review of pull request 106: checks on real pairs of labelled trees, own code, exact arithmetic (Python integers).

direct.py scores             the scores of trees.hpp's method are not used here; this file has its own score (all inner colourings for n <= 8,
                             Fitch otherwise), and compares the two
direct.py identity N TABLE   random pairs (T, S) of labelled trees with n leaves: E = eps*c + P + R, equal score distributions, c >= 1
direct.py attack N K SHAPES  every shape T against EVERY tree one regraft away (subtree prune and regraft): least E
"""
import random, sys, itertools
import numpy as np

def tree_from(s):
    return eval(s)

def edges(t):
    """adjacency of a nested pair; the outermost pair is an edge"""
    adj, cnt = {}, [100]
    def go(u):
        if isinstance(u, int): adj.setdefault(u, []); return u
        v = cnt[0]; cnt[0] += 1; adj[v] = []
        for c in u:
            w = go(c); adj[v].append(w); adj[w].append(v)
        return v
    a, b = go(t[0]), go(t[1]); adj[a].append(b); adj[b].append(a); return adj

def scores(adj, n):
    """Fitch, rooted at leaf 0, for all characters with leaf n-1 coloured 0 (index = bit mask)"""
    H = 1 << (n - 1); x = np.arange(H, dtype=np.uint32); score = np.zeros(H, dtype=np.int64)
    def go(v, p):
        nonlocal score
        if v < n: return (1 + ((x >> v) & 1)).astype(np.uint8)
        a, b = [go(u, v) for u in adj[v] if u != p]
        i = a & b; e = i == 0; score = score + e; return np.where(e, a | b, i)
    r = go(adj[0][0], 0); l = (1 + (x & 1)).astype(np.uint8)
    return score + ((r & l) == 0)

def brute(adj, n):
    inner = [v for v in adj if v >= n]; pos = {v: i for i, v in enumerate(inner)}; es = [(a, b) for a in adj for b in adj[a] if a < b]; out = []
    for x in range(1 << (n - 1)):
        out.append(min(sum((c[pos[a]] if a >= n else x >> a & 1) != (c[pos[b]] if b >= n else x >> b & 1) for a, b in es) for c in itertools.product((0, 1), repeat=len(inner))))
    return np.array(out)

def random_tree(n, rng):
    adj = {0: [100], 1: [100], 2: [100], 100: [0, 1, 2]}
    for l in range(3, n):
        a, b = rng.choice([(a, b) for a in adj for b in adj[a] if a < b]); insert(adj, a, b, 98 + l, [l]); adj[l] = [98 + l]
    return adj

def insert(adj, a, b, v, extra):
    adj[a].remove(b); adj[b].remove(a); adj[a].append(v); adj[b].append(v); adj[v] = [a, b] + extra

def regrafts(adj):
    """all trees obtained by cutting an edge u-v (v keeps the moving part) and attaching the part elsewhere"""
    for u in adj:
        if u < 100: continue
        for v in adj[u]:
            base = {a: list(b) for a, b in adj.items()}; p, q = [w for w in base[u] if w != v]
            base[p].remove(u); base[q].remove(u); base[p].append(q); base[q].append(p); base[u] = [v]
            part, st = {u, v}, [v]
            while st:
                for w in base[st.pop()]:
                    if w not in part: part.add(w); st.append(w)
            for a in base:
                if a in part: continue
                for b in base[a]:
                    if a < b and {a, b} != {p, q}:
                        S = {c: list(d) for c, d in base.items()}; S[a].remove(b); S[b].remove(a); S[a].append(u); S[b].append(u); S[u] = [v, a, b]; yield S

def splits(adj, n):
    r = set()
    def go(v, p):
        m = 1 << v if v < n else 0
        for u in adj[v]:
            if u != p: m |= go(u, v)
        r.add(min(m, (1 << n) - 1 - m)); return m
    go(0, -1); return frozenset(r)

def E(t, s, k): return int((s[t == k] - k).sum())

def load(file):
    d = dict(p={}, q={}, r={})
    for i, ln in enumerate(open(file)):
        a = ln.split()
        if i == 0: d['h'] = list(map(int, a))
        elif a[0] == 'g': d['g'] = [0] + list(map(int, a[1:]))
        elif a[0] in 'pqr': d[a[0]][tuple(map(int, a[1:-1]))] = int(a[-1])
    return d

def identity(n, file, pairs, rng):
    d = load(file); N, k, Q, eps = d['h']; assert N == n; H = 1 << (n - 1); x = np.arange(H); full = 2 * H - 1
    pc = np.array([bin(i).count('1') for i in range(H)]); w = np.minimum(pc, n - pc); X = x[1:]; L = n // 2
    red = lambda y: np.where(y >= H, full ^ y, y)
    phi = np.zeros((L + 1,) * 3, dtype=np.int64); th = np.zeros((L + 1, L + 1, L + 1, 5), dtype=np.int64); et = th.copy()
    for (a, b, c), v in d['p'].items(): phi[a, b, c] = v
    for (a, b, c, e), v in d['q'].items(): th[a, b, c, e + 2] = v
    for (a, b, c, e), v in d['r'].items(): et[a, b, c, e + 2] = v
    g = np.array(d['g'])
    for num in range(pairs):
        A = random_tree(n, rng)
        while True:
            B = random_tree(n, rng) if num % 2 else rng.choice(list(regrafts(A)))
            if splits(A, n) != splits(B, n): break
        t, s = scores(A, n), scores(B, n); assert (np.bincount(t, minlength=20) == np.bincount(s, minlength=20)).all()
        T, S, W = t[X], s[X], w[X]; assert (T <= W).all() and (S <= W).all() and T.min() >= 1
        c = int(((T < k) & (S >= k)).sum()); pp = int(phi[T, S, W].sum()); rr = int((np.where(T == k, S - k, 0) * Q + g[T] - g[S] - eps * ((T < k) & (S >= k)) - phi[T, S, W]).sum())
        for flips, tab in ((1, th), (2, et)):
            if not tab.any(): continue
            for f in itertools.combinations(range(n), flips):
                y = red(X ^ sum(1 << i for i in f)); ok = y > 0; a, y = X[ok], y[ok]
                if flips == 1: assert abs(s[y] - s[a]).max() <= 1
                pp += int(tab[t[a], s[y], w[a], w[y] - w[a] + 2].sum())
                rr -= int(tab[t[a], s[y], w[a], w[y] - w[a] + 2].sum())
        e = E(t, s, k); print(f"E = {e}, c = {c}, P/Q = {pp / Q:.3f}, R/Q = {rr / Q:.3f}", "ok" if e * Q == eps * c + pp + rr and c >= 1 else "MISMATCH")

if __name__ == "__main__":
    rng = random.Random(106)
    if sys.argv[1] == "scores":
        for n in (4, 5, 6, 7, 8):
            for _ in range(3): A = random_tree(n, rng); assert (brute(A, n) == scores(A, n)).all()
        print("Fitch = minimum over all inner colourings, n = 4..8, 15 random trees")
    elif sys.argv[1] == "identity": identity(int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), rng)
    elif sys.argv[1] == "attack":
        n, k = int(sys.argv[2]), int(sys.argv[3]); part, parts = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1); low = []
        for i, ln in enumerate(open(sys.argv[4])):
            if i % parts != part: continue
            A = edges(tree_from(ln)); t = scores(A, n); own = splits(A, n); seen = {own}; best = None
            for B in regrafts(A):
                z = splits(B, n)
                if z in seen: continue
                seen.add(z); e = E(t, scores(B, n), k); best = e if best is None else min(best, e)
            low.append((best, i, len(seen) - 1))
        print(f"n = {n}, k = {k}: {len(low)} shapes, {sum(a[2] for a in low)} pairs; five smallest (E up to colour swap, shape): {[a[:2] for a in sorted(low)[:5]]}; shapes with E <= 0: {[a[1] for a in low if a[0] <= 0]}")
