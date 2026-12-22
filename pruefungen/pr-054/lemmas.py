"""Tests of the lemmas of schranke-3-5k on small trees, straight from the definitions (reviewer's program).

Usage: python3 lemmas.py path/to/certificates.json [seed]
A tree is a list of adjacency lists, leaves 0..n-1. l(f, B) is the minimum number of changes over ALL colourings of the
inner vertices, computed by a cost table (Sankoff) for all 2^n characters at once. u and d come from really flipping
each leaf. Messages (a, b, *) are only used where the text itself speaks of messages.
"""
import json, sys, random, itertools
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
data = json.load(open(sys.argv[1])); rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

# ---------- trees ----------
def from_edges(n, E):
    adj = [[] for _ in range(2 * n - 2)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    return adj
def grow(E, n, e):                      # put leaf n (0-based) on edge e, leaves 0..n-1 present, inner ids negative
    a, b = E[e]; v = -(n - 1)
    return E[:e] + E[e + 1:] + [(a, v), (v, b), (v, n)]
def finish(E, n):
    return from_edges(n, [tuple(x if x >= 0 else n - 1 - x for x in e) for e in E])
START = [(0, -1), (1, -1), (2, -1)]
def canon(adj, n):                      # unrooted shape, leaves unlabelled
    def h(v, p): return "()" if v < n else "(" + "".join(sorted(h(w, v) for w in adj[v] if w != p)) + ")"
    return min("".join(sorted((h(a, b), h(b, a)))) for a in range(len(adj)) for b in adj[a] if a < b)
def shapes(nmax):
    cur = {"": START}; yield 3, finish(START, 3)
    for n in range(3, nmax):
        nxt = {}
        for E in cur.values():
            for e in range(len(E)):
                F = grow(E, n, e); nxt.setdefault(canon(finish(F, n + 1), n + 1), F)
        cur = nxt
        for E in cur.values(): yield n + 1, finish(E, n + 1)
def rand_tree(n):
    E = START
    for m in range(3, n): E = grow(E, m, rng.randrange(len(E)))
    return finish(E, n)
def caterpillar(n):
    E = START
    for m in range(3, n): E = grow(E, m, [i for i, e in enumerate(E) if m - 1 in e][0])
    return finish(E, n)
def balanced(n):
    adj = [[] for _ in range(2 * n - 2)]; nxt = [n]
    def build(L):
        if len(L) == 1: return L[0]
        v = nxt[0]; nxt[0] += 1
        for part in (L[:len(L)//2], L[len(L)//2:]):
            w = build(part); adj[v].append(w); adj[w].append(v)
        return v
    a, b = build(list(range(n // 2))), build(list(range(n // 2, n)))
    adj[a].append(b); adj[b].append(a); return adj
def splits(adj, n):
    out = set()
    def leaves(v, p): return {v} if v < n else set().union(*(leaves(w, v) for w in adj[v] if w != p))
    for a in range(len(adj)):
        for b in adj[a]:
            s = leaves(a, b)
            if 0 in s: out.add(frozenset(s))
    return out

# ---------- scores of all characters ----------
def score(adj, n):
    X = np.arange(1 << n, dtype=np.int64)
    def cost(v, p):
        if v < n:
            b = ((X >> v) & 1).astype(np.int8); return 99 * b, 99 * (1 - b)      # cost of colour 0, colour 1
        c0 = c1 = 0
        for w in adj[v]:
            if w != p:
                a, b = cost(w, v); c0 = c0 + np.minimum(a, b + 1); c1 = c1 + np.minimum(b, a + 1)
        return np.minimum(c0, 99).astype(np.int8), np.minimum(c1, 99).astype(np.int8)
    a, b = cost(adj[0][0], 0); c = (X & 1).astype(bool)
    return np.where(c, np.minimum(b, a + 1), np.minimum(a, b + 1)).astype(np.int64)
def ud(t, n):
    X = np.arange(1 << n); u = np.zeros_like(X); d = np.zeros_like(X)
    for i in range(n):
        s = t[X ^ (1 << i)] - t; assert abs(s).max() <= 1
        u += s == 1; d += s == -1
    return u, d

# ---------- 1. counting lemma and formulas on every shape ----------
from math import comb
MSG = "ab*"
join = lambda p, r: r if p == "*" else p if r == "*" or p == r else "*"
cert = []
for C in data["growth"]:
    z, w = float(Fr(C["z"])), float(Fr(C["w"])); wu, wd = (w, 1) if C["kind"] == "u" else (1, w)
    G = C["G"][0] / C["G"][1]; K = 2 * max(wu * p[0] + z * wd * p[1] + p[2] for p in C["points"]) / C["den"]
    cert.append((C["kind"], z, w, G, K))
def lemma_ratio(t, m, n, c):
    kind, z, w, G, K = c
    cnt = Counter(zip(t.tolist(), m.tolist())) if isinstance(t, np.ndarray) else m
    return sum(v * z ** a * w ** b for (a, b), v in cnt.items()) / (K * G ** (n - 1))
NS = 13; best = {}; num = 0
for n, adj in shapes(NS):
    t = score(adj, n); u, d = ud(t, n); num += 1
    c = np.bincount(t, minlength=n)
    for v in range(n):
        want = 2 ** v * ((comb(n - 1 - v, v) if n - 1 - v >= 0 else 0) + (comb(n - v, v) if n - v >= 0 else 0))
        assert c[v] == want, ("|A_v|", n, v)
    cu, cd = Counter(zip(t.tolist(), u.tolist())), Counter(zip(t.tolist(), d.tolist()))
    for i, ce in enumerate(cert):
        r = lemma_ratio(None, cu if ce[0] == "u" else cd, n, ce)
        assert r <= 1, ("counting lemma", n, i, r); best[n] = max(best.get(n, 0), r)
print(f"counting lemma, |A_v| formula, equal distribution: all {num} shapes n=3..{NS}, all characters, 21 certificates")
print("  largest quotient by n:", {n: round(r, 4) for n, r in best.items()})

# ---------- 2. flow lemma with loss, arbitrary f ----------
tests = 0; nontriv = 0; tightest = 9
for _ in range(400):
    n = rng.randrange(6, 13)
    adj = rng.choice((rand_tree, caterpillar, balanced))(n)
    t = score(adj, n); u, d = ud(t, n); X = np.arange(1 << n)
    A = rng.choice((.2, .3, .355, .4, .5)); q = rng.choice((.5, .75, .9)); U = int(np.ceil(A * n - 1e-12)); D = int(np.floor(q * U + 1e-9))
    top = rng.randrange(1, n // 2 + 1); M = 1.0
    f = np.array([rng.random() ** rng.choice((0, 1, 5)) for _ in range(1 << n)]); f[t > top] = 0
    if rng.random() < .3: f = (f > .5) * 1.0
    rec = np.zeros(1 << n); F = np.zeros(1 << n); good = u >= U
    for i in range(n):
        y = X ^ (1 << i); src = (t[y] == t - 1)                 # x' = y sends to X
        rec += np.where(src & good[y], f[y] / np.maximum(u[y], 1), 0); F = np.maximum(F, np.where(src, f[y], 0))
    assert abs(rec.sum() - f[good].sum()) < 1e-6 * (1 + f.sum())
    lam = (u[t <= top] < U).sum() + (d[t <= top + 1] > D).sum() / A
    assert f.sum() <= q * F.sum() + M * lam + 1e-6; tests += 1; nontriv += q * F.sum() > lam
    assert (rec <= np.where(d <= D, q * F, F / A) + 1e-9).all()
print(f"flow lemma (F): {tests} random cases, arbitrary f, every receiver checked, {nontriv} with received flow above the loss term")

# ---------- 3. balance (Lemma 1), Step 1 of Lemma 2 ----------
class Tab:
    def __init__(s, T):
        s.q = float(Fr(T["q"])); s.R = T["R"]; s.L = T["L"]; s.eps = T["eps"] / T["Q"]
        s.b = {(c[0], c[1]): [v / T["Q"] for v in (c[2:] + [0, 0])[:4]] for c in T["cells"]}
    def val(s, i, j):
        f, h, a, b = s.b.get((min(max(i, -s.L), s.R), min(max(j, -s.L), s.R)), (0, 0, 0, 0)); m = max(0, -s.L - j)
        return f + m * a, h + m * b
TB = [Tab(T) for T in data["tables"]]
def nni_pair(n):
    while True:
        a, b = rand_tree(n), rand_tree(n)
        if splits(a, n) != splits(b, n): return a, b
cases = 0; minimal = 9e9
for _ in range(60):
    n = rng.randrange(6, 12); Ta, Sa = nni_pair(n)
    t, s = score(Ta, n), score(Sa, n); X = np.arange(1 << n)
    ut, dt = ud(t, n); us, ds = ud(s, n)
    for tab in TB:
        for k in range(1, n // 2 + 1):
            V = {(i, j): tab.val(i, j) for i in range(-k, n) for j in range(-k, n)}
            f = np.array([V[a, b][0] for a, b in zip((t - k).tolist(), (s - k).tolist())])
            h = np.array([V[a, b][1] for a, b in zip((t - k).tolist(), (s - k).tolist())])
            F = np.zeros(1 << n); H = np.zeros(1 << n)
            for i in range(n):
                y = X ^ (1 << i)
                F = np.maximum(F, np.where(t[y] == t - 1, f[y], 0)); H = np.maximum(H, np.where(s[y] == s - 1, h[y], 0))
            ck = int(((t < k) & (s >= k)).sum()); assert ck == int(((t >= k) & (s < k)).sum())
            gain = int((s - k)[t == k].sum())
            assert gain - tab.eps * ck >= (tab.q * F + tab.q * H - f - h).sum() - 1e-6
            A = rng.choice((.355, .4)); U = int(np.ceil(A * n)); D = int(np.floor(tab.q * U)); M = max(f.max(), h.max())
            lam = max((ut[t <= k + tab.R - 1] < U).sum(), (us[s <= k + tab.R - 1] < U).sum()) + max((dt[t <= k + tab.R] > D).sum(), (ds[s <= k + tab.R] > D).sum()) / A
            assert gain >= tab.eps * ck - 2 * M * lam - 1e-6; cases += 1
        for j in range(1, n // 2 + 1):                          # Step 1 with small cut-offs R so that every case occurs
            for R in (0, 1, 2, tab.R):
                k = j + 1; k = rng.randrange(j + 1, j + 3); q = tab.q
                X1 = (t < j) & (s >= j); f = np.where(X1 & (s <= k + R - 1), q ** (s - j).astype(float), 0)
                got = np.zeros(1 << n); U = int(np.ceil(.4 * n)); D = int(np.floor(q * U)); good = us >= U
                for i in range(n):
                    y = X ^ (1 << i); got += np.where((s[y] == s - 1) & good[y], f[y] / np.maximum(us[y], 1), 0)
                Y = (t <= j) & (s > j); assert got[~Y].sum() == 0
                lam = (us[s <= k + R - 1] < U).sum() + (ds[s <= k + R] > D).sum() / .4
                assert X1.sum() <= (1 + q ** (R + 1)) * Y.sum() + lam + 1e-6
                # sharp form with the true losses only
                lossS = f[~good].sum() + np.maximum(got - np.where(Y, q ** (s - j).astype(float), 0), 0).sum()
                assert X1.sum() <= (1 + q ** (R + 1)) * Y.sum() + lossS + 1e-6
print(f"balance: {cases} cases (tree pair, table, k), also in the sharp form; Step 1 of Lemma 2 in the sharp form")

# ---------- 4. Step 2 of Lemma 2: the map x -> x' -> x'' built explicitly ----------
def side(adj, n, v, p):                                         # leaves behind v seen from p
    return [v] if v < n else [z for w in adj[v] if w != p for z in side(adj, n, w, v)]
def rooted(adj, n, v, p): return v if v < n else tuple(rooted(adj, n, w, v) for w in adj[v] if w != p)
def shape_key(adj, n, v, p): return v if v < n else frozenset(shape_key(adj, n, w, v) for w in adj[v] if w != p)
def msg_cost(tree, bits):
    if isinstance(tree, int): return "ab"[bits >> tree & 1], 0
    (p, c), (r, d) = (msg_cost(x, bits) for x in tree); return join(p, r), c + d + ({p, r} == {"a", "b"})
def leaves(tr): return [tr] if isinstance(tr, int) else leaves(tr[0]) + leaves(tr[1])
def psi_map(tree):
    """injection: colourings with message * and cost c+1 -> coloured message and cost c (greedy, exists by counting)"""
    L = leaves(tree); by = {}; table = {}
    for m in range(1 << len(L)):
        bits = sum((m >> i & 1) << l for i, l in enumerate(L)); r, c = msg_cost(tree, bits); by.setdefault((r == "*", c), []).append(bits)
        table[bits] = (r, c)
    psi = {}
    for (star, c), xs in by.items():
        if star:
            tgt = by.get((False, c - 1), []); assert len(xs) <= len(tgt), "psi does not exist"
            tgt = tgt[:]; rng.shuffle(tgt); psi.update(zip(xs, tgt))
    return table, psi
done = 0; mult1 = mult2 = 0; rngs = [9, -9]; ps = Counter()
while done < 60:
    n = rng.randrange(5, 12); Ta, Sa = nni_pair(n)
    # common rooted subtrees (clusters with equal rooted shape) -> maximal blocks, then a cherry of T that is none in S
    def subs(adj): return {shape_key(adj, n, a, b): (a, b) for a in range(len(adj)) for b in adj[a]}
    sT, sS = subs(Ta), subs(Sa)
    common = {k for k in sT if k in sS and len(side(Ta, n, *sT[k])) <= n - 2}
    pairs = [(x, y) for x in common for y in common if x != y and frozenset((x, y)) in sT and frozenset((x, y)) not in sS]
    if not pairs: raise SystemExit("no cherry found, contradicts Step 1")
    b1, b2 = rng.choice(pairs); (v1, p1), (v2, p2) = sS[b1], sS[b2]
    # path in S from p1 to p2
    prev = {p1: v1}; st = [p1]
    for v in st:
        for w in Sa[v]:
            if w not in prev and w != v1: prev[w] = v; st.append(w)
    path = [p2]
    while path[-1] != p1: path.append(prev[path[-1]])
    path.reverse(); p = len(path); assert p >= 2; ps[p] += 1
    full = [v1] + path + [v2]
    hang = [rooted(Sa, n, w, path[i]) for i in range(p) for w in Sa[path[i]] if w not in (full[i], full[i + 2])]
    B1, B2 = rooted(Sa, n, v1, p1), rooted(Sa, n, v2, p2)
    parts = [B1, B2, hang[0], hang[1]] + ([hang[-1]] if p > 2 else [])
    allL = [l for x in parts for l in leaves(x)]; assert len(allL) == len(set(allL))
    masks = [sum(1 << l for l in leaves(x)) for x in parts]; maps = [psi_map(x) for x in parts]
    t, s = score(Ta, n), score(Sa, n); hit1, hit2 = Counter(), Counter()
    for x in range(1 << n):
        y = x
        for i, (tab_, psi) in enumerate(maps):
            sub = y & masks[i]
            if tab_[sub][0] == "*": y = y & ~masks[i] | psi[sub]
            if i == 2: c1 = tab_[y & masks[2]][0]
            if i >= 3 and tab_[y & masks[i]][0] == c1: y ^= masks[i]
        m = [maps[i][0][y & masks[i]][0] for i in range(len(parts))]
        assert "*" not in m and all(c != m[2] for c in m[3:])
        dlt = int(s[y] - s[x]); rngs = [min(rngs[0], dlt), max(rngs[1], dlt)]; assert -5 <= dlt <= 2
        four = [y, y ^ masks[0], y ^ masks[1], y ^ masks[0] ^ masks[1]]; ok = [w for w in four if t[w] != s[w]]
        assert ok, "all four have t = s"
        w = rng.choice(ok); assert -7 <= int(s[w] - s[x]) <= 4; hit1[y] += 1; hit2[w] += 1
    mult1 = max(mult1, max(hit1.values())); mult2 = max(mult2, max(hit2.values())); assert mult1 <= 128 and mult2 <= 512
    for i in range(1, n):                                       # Step 3
        assert ((t != s) & (s == i)).sum() <= ((t <= i - 1) & (s > i - 1)).sum() + ((s <= i) & (t > i)).sum()
    done += 1
print(f"Step 2 of Lemma 2: {done} tree pairs, all characters; s(x')-s(x) in {rngs}, most preimages {mult1} (<=128) and {mult2} (<=512), p = {dict(ps)}")

# ---------- 5. positive control: outside the range T can lose (n = 8, k = 2), all S for every shape of T ----------
def all_trees(n):
    cur = [START]
    for m in range(3, n): cur = [grow(E, m, e) for E in cur for e in range(len(E))]
    return cur
L8 = all_trees(8); Sc = np.array([score(finish(E, 8), 8) for E in L8]); seen = set(); low = []
for i, E in enumerate(L8):
    c = canon(finish(E, 8), 8)
    if c in seen: continue
    seen.add(c); m = Sc[i] == 2; g = Sc[:, m].sum(1) - 2 * m.sum(); g[i] = 9999; low.append((int(g.min()), int((g < 0).sum())))
assert min(low)[0] == -2
print("positive control n=8, k=2: (smallest gap, number of S that beat T) for the 4 shapes of T:", low)
