"""Numerical checks of the steps in BEWEIS.md (exact integers, standard library only). About one minute.
A pass is a hint, not a proof.   python3 check_steps.py [seed]"""
import random, sys
from math import comb, exp
from itertools import combinations

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def join(a, b): return b if not a else a if not b else a if a == b else 0          # 0 = *, 1 = a, 2 = b

# ---------- trees: dict node -> set of neighbours, leaves are 0..n-1, inner nodes are larger ----------
def random_tree(leaves, kind="rnd"):
    leaves = list(leaves); rng.shuffle(leaves); c = 10**6; t = {c: set(leaves[:3])}
    for l in leaves[:3]: t[l] = {c}
    last = leaves[2]
    for l in leaves[3:]:
        c += 1
        if kind == "cat": u, v = last, next(iter(t[last]))
        else: u = rng.choice(list(t)); v = rng.choice(list(t[u]))
        t[u].remove(v); t[v].remove(u); t[c] = {u, v, l}; t[u].add(c); t[v].add(c); t[l] = {c}; last = l
    return t
def remove_leaf(t, l):
    (p,) = t.pop(l); u, v = t.pop(p) - {l}; t[u].remove(p); t[v].remove(p); t[u].add(v); t[v].add(u)
def copy(t): return {u: set(s) for u, s in t.items()}
def spr(t):                                                    # prune a random subtree and regraft it elsewhere
    t = copy(t)
    while True:
        u = rng.choice([x for x in t if len(t[x]) == 3]); w = rng.choice(list(t[u])); a, b = t[u] - {w}
        comp = {w}; st = [w]
        while st:
            x = st.pop()
            for y in t[x]:
                if y != u and y not in comp: comp.add(y); st.append(y)
        rest = [x for x in t if x not in comp and x != u]
        if len(rest) < 4: continue
        t[a].remove(u); t[b].remove(u); t[a].add(b); t[b].add(a); t[u] = {w}
        x = rng.choice(rest); y = rng.choice(list(t[x])); t[x].remove(y); t[y].remove(x); t[u] |= {x, y}; t[x].add(u); t[y].add(u)
        return t
def order(t, root):                                            # (node, child, child) bottom up for the tree below leaf root
    out = []; st = [(next(iter(t[root])), root)]
    while st:
        x, p = st.pop()
        if len(t[x]) == 3: a, b = t[x] - {p}; out.append((x, a, b)); st += [(a, x), (b, x)]
    return out[::-1], next(iter(t[root]))
def score(o, top, root, col):                                  # col: leaf -> 0, 1, 2 (block messages); * leaves cost nothing
    m = dict(col); s = 0
    for x, a, b in o:
        p, q = m[a], m[b]; m[x] = join(p, q); s += p != q and p and q and 1 or 0
    return s + (1 if m[top] and m[root] and m[top] != m[root] else 0)
def message(t, u, v, col):                                     # message arriving at u through the edge from v
    st = [(v, u, 0)]; m = {}
    while st:
        x, p, d = st.pop()
        if len(t[x]) < 3: m[x] = col[x]; continue
        a, b = t[x] - {p}
        if d: m[x] = join(m[a], m[b])
        else: st += [(x, p, 1), (a, x, 0), (b, x, 0)]
    return m[v]
def splits(t, n):
    res = set(); full = (1 << n) - 1
    def f(x, p):
        m = 1 << x if x < n else 0
        for y in t[x]:
            if y != p: m |= f(y, x)
        res.add(m if not m & 1 else full ^ m); return m
    f(next(iter(t[0])), 0); return res

# ---------- polynomials ----------
def add(p, q): return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    return r
X, Y = [None, [1]], [None, [0]]
for m in range(1, 61): X.append(add(X[m], Y[m])); Y.append([0] + [2 * c for c in X[m]])
def Z(n): return add(add(X[n], X[n]), Y[n])
def at(p, i): return p[i] if 0 <= i < len(p) else 0
def A(n, k): return 2**k * (comb(n - 1 - k, k) + comb(n - k, k)) if 0 <= k <= n // 2 else 0
def leq(p, q): return all(at(p, i) <= at(q, i) for i in range(len(p)))

def check_polynomials():
    for n in range(3, 61): assert all(at(Z(n), k) == A(n, k) for k in range(n))
    for n in range(4, 61):
        for a in range(1, n):
            assert leq(mul(X[a], X[n - a]), X[n])                                  # used in Theorem 4
            for k in range(1, n // 2 + 1):                                         # p_e <= pi
                p = 2 * at(mul(X[a], X[n - a]), k - 1)
                assert p * (n - 2 * k + 1) * (2 * n - 3 * k) <= k * (n - k) * A(n, k)
    for n in range(10, 401):                                                       # bounds on pi and z_{k-1} in Theorem 4
        for k in range(1, n // 10 + 1):
            assert k * (n - 2*k + 1) * (2*n - 3*k) <= 2 * n * k * (n - k) and 1000 * k * (n - k) <= 67 * (n - 2*k + 1) * (2*n - 3*k)
            assert n * A(n, k - 1) <= k * A(n, k)
    for _ in range(3000):                                                          # block inequality of Lemma 9
        g = rng.randint(1, 4); m = [rng.randint(1, 10) for _ in range(g)]; rest = rng.randint(max(0, 3 - g), 10)
        n = sum(m) + rest; q = Z(rest + g)
        for x in m: q = mul(mul(q, X[x]), [1, 2])
        assert leq(Z(n), q)
    print("polynomials: |A_k| formula, p_e bound, block inequality ok (n <= 60)")

def check_small(n):                                            # Theorem 4 (pairs) and the flow inequalities, all characters
    t = random_tree(range(n)); s = spr(spr(t)) if rng.random() < .5 else random_tree(range(n))
    ot, tt = order(t, 0); os, ts = order(s, 0); inner = [(u, v) for u in t for v in t[u] if u < v and u >= n and v >= n]
    forced = {}; pair = {}; g = {}; low = {}
    for x in range(2**(n - 1)):
        col = {i + 1: 1 + (x >> i & 1) for i in range(n - 1)}; col[0] = 1; a = score(ot, tt, 0, col); b = score(os, ts, 0, col)
        g[a] = g.get(a, 0) + (b > a); low[a, b] = low.get((a, b), 0) + 1
        K = []
        for u, v in inner:
            p, q = [message(t, u, w, col) for w in t[u] - {v}]; r, z = [message(t, v, w, col) for w in t[v] - {u}]
            if p and p == q and r and r == z and p != r: K.append((u, v))
        for e in K: forced[a, e] = forced.get((a, e), 0) + 1
        for e in combinations(K, 2): pair[a, e] = pair.get((a, e), 0) + 1
        assert len(K) <= a
    for (k, e), c in forced.items(): assert 2 * c * (n - 2 * k + 1) * (2 * n - 3 * k) <= k * (n - k) * A(n, k)
    for (k, e), c in pair.items(): assert 2 * c <= A(n, k - 2)
    for j in g:
        if j >= 1 and j + 1 in g: assert (2 * j + 2) * g[j + 1] >= (n - 8 * j - 4) * g[j]

def check_theorem2(n, k, S):                                   # k = 2: all of A_2(T); ratios promised in the proof of Theorem 2
    t = random_tree(range(n), S[0]); s = t
    for _ in range(S[1]): s = spr(s)
    if S[1] == 0: s = random_tree(range(n))
    sp, sq = splits(t, n), splits(s, n); r = len(sp - sq)
    if not r: return None
    ot, tt = order(t, 0); os, ts = order(s, 0); seen = set(); hist = {}
    for a, b in combinations(sorted(sp), 2):
        x = a ^ b
        if x in seen: continue
        seen.add(x); col = {i: 1 + (x >> i & 1) for i in range(n)}
        if score(ot, tt, 0, col) == 2: w = score(os, ts, 0, col) - 2; hist[w] = hist.get(w, 0) + 1
    tot = sum(hist.values()); assert 2 * tot == A(n, 2)
    g = sum(c for w, c in hist.items() if w > 0); N = -sum(w * c for w, c in hist.items() if w < 0)
    assert 4 * N <= g and 4 * 4**(k - 1) * (2 * n - 3) * g >= 3 * r * tot
    E = sum(c * exp(-min(w, 1) / k) for w, c in hist.items()) / tot; assert E <= 1 - g / tot / (4 * k)
    return r, round(g / tot, 4), N

# ---------- blocks, chains, test places (Section 5) ----------
def cherries(t): return [tuple(sorted(x for x in t[u] if len(t[x]) == 1)) for u in t if len(t[u]) == 3 and sum(len(t[x]) == 1 for x in t[u]) >= 2]
def reduce(t, s):
    t, s = copy(t), copy(s)
    while len(t) > 4:
        common = [c for c in cherries(t) if len(c) == 2 and s[c[0]] == s[c[1]]]
        if not common: break
        for i, j in common:
            if j in t and i in t and s[i] == s[j] and t[i] == t[j] and len(t) > 4: remove_leaf(t, j); remove_leaf(s, j)
    return t, s
def leaves(t): return [x for x in t if len(t[x]) == 1]
def pend(t, a): return [x for x in t[a] if len(t[x]) == 1]
def window(t, i, r):                                           # chain positions around i, or None if i is not r-deep
    (a,) = t[i]
    if len(pend(t, a)) != 1: return None
    out = []
    for v in sorted(t[a] - {i}):
        p, side = a, []
        for _ in range(r):
            if len(t[v]) == 1 or len(pend(t, v)) != 1: return None
            l = pend(t, v)[0]; side.append(l); (w,) = t[v] - {l, p}; p, v = v, w
        out.append(side)
    return out
def F(t, v, p):                                                # leaves of the subtree at v seen from p that force its message
    if len(t[v]) == 1: return [v]
    a, b = t[v] - {p}
    if len(t[b]) == 1: a, b = b, a
    if len(t[a]) == 1 and len(t[b]) == 3:
        c, d = t[b] - {v}
        if len(t[d]) == 1: c, d = d, c
        if len(t[c]) == 1: return [a, c]
        return [a] + F(t, b, v)
    return F(t, a, v) + F(t, b, v)
def ncherry(t, v, p):
    if len(t[v]) == 1: return 0
    a, b = t[v] - {p}
    return 1 if len(t[a]) == len(t[b]) == 1 else ncherry(t, a, v) + ncherry(t, b, v)
def under(t, v, p):
    if len(t[v]) == 1: return {v}
    return set().union(*(under(t, w, v) for w in t[v] - {p}))

def check_places(n, moves, kind):
    t = random_tree(range(n), kind); s = t
    for _ in range(moves): s = spr(s)
    if splits(t, n) == splits(s, n): return 0, 0
    # cost range |s - t| <= 2b
    bt, bs = reduce(t, s); L = leaves(bt); m = len(L); assert m >= 4 and set(L) == set(leaves(bs))
    reg = [i for i in L if (w := window(bt, i, 4)) and (v := window(bs, i, 4)) and {w[0][0], w[1][0]} == {v[0][0], v[1][0]}]
    b = m - len(reg); root = L[0]; ot, tt = order(bt, root); os, ts = order(bs, root); found = 0
    for _ in range(30):
        flip = rng.random(); col = {i: rng.choice([0, 1, 2]) if flip < .5 else 1 + (rng.random() < .2) for i in L}
        assert abs(score(os, ts, root, col) - score(ot, tt, root, col)) <= 2 * b
    def verify(fixed, i, want):                                # flipping block i changes t and s by want, whatever is outside
        for _ in range(12):
            col = {x: rng.choice([0, 1, 2]) for x in L}; col.update(fixed); d = []
            for o, top in ((ot, tt), (os, ts)):
                col[i] = 1; p = score(o, top, root, col); col[i] = 2; d.append(score(o, top, root, col) - p)
            assert tuple(d) == want, (d, want)
    for A_, B_, sw in ((bt, bs, 0), (bs, bt, 1)):              # cherry places: {i, j} cherry of A_, not of B_
        for i, j in cherries(A_):
            (c,) = A_[i]; (d,) = A_[c] - {i, j}; assert A_[i] == A_[j] and B_[i] != B_[j]
            N = set(F(A_, d, c)); assert len(N) <= max(1, 3 * ncherry(A_, d, c) - 1)
            (a,) = B_[j]; u, v = B_[a] - {j}
            if i in under(B_, v, a): u, v = v, u
            e, f = B_[u] - {a}
            if i in under(B_, f, u): e, f = f, e
            N |= set(F(B_, v, a)) | set(F(B_, f, u)); assert i not in N and j not in N
            fixed = {x: 1 for x in N}; fixed[i] = 2; verify(fixed, j, (1, 0) if sw else (0, 1)); found += 1
    return b, found

if __name__ == "__main__":
    check_polynomials()
    for n in (6, 7, 8, 9, 10, 11): [check_small(n) for _ in range(3)]
    check_small(13); print("forced edges, pairs of edges, flow inequality ok (n = 6..11, 13, all characters)")
    for q in (("rnd", 1), ("cat", 1), ("rnd", 3), ("cat", 3), ("rnd", 0), ("cat", 0)): print("Theorem 2, n=80 k=2,", q, "(r, g/|A_k|, N) =", check_theorem2(80, 2, q))
    res = [check_places(rng.choice([8, 12, 20, 40, 80]), rng.choice([1, 2, 3, 6, 15]), rng.choice(["rnd", "cat"])) for _ in range(400)]
    print("test places: pairs", len(res), " cherry places verified", sum(f for _, f in res), " largest b", max(b for b, _ in res))
