"""Referee check for pull request 21 (schranke-3k-eps/BEWEIS.md).  Independent code: Fitch sets as bit masks
(1 = a, 2 = b, 3 = *) on whole vectors of characters; nothing is imported from the package under review.

Exact integer checks unless a line says "float".  Finite tests of the individual steps, not a proof.
Usage: python3 -I pr-021.py          (needs numpy, 4 processes, one to two minutes)
"""
import itertools, math, random, sys, time
from collections import defaultdict
from fractions import Fraction as Fr
import numpy as np

rng = random.Random(20261222)
def say(*a): print(*a, flush=True)

# ---- rooted trees as nested pairs; an unrooted tree on 0..n-1 is (leaf r, rooted rest) ----
def leaves(t): return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])
def cat(ls):
    t = ls[0]
    for l in ls[1:]: t = (t, l)
    return t
def bal(ls):
    return ls[0] if len(ls) == 1 else (bal(ls[:len(ls)//2]), bal(ls[len(ls)//2:]))
def rnd(ls):
    if len(ls) == 1: return ls[0]
    i = rng.randrange(1, len(ls)); return (rnd(ls[:i]), rnd(ls[i:]))
def shapes(n):
    ls = list(range(1, n)); out = [cat(ls), bal(ls)]
    for _ in range(4):
        p = ls[:]; rng.shuffle(p); out.append(rnd(p))
    return out

class Tree:
    """adjacency form; nodes 0..n-1 leaves"""
    def __init__(s, rest, n):
        s.n, s.adj, s.new = n, defaultdict(list), n
        r = s._b(rest); s.adj[0].append(r); s.adj[r].append(0)
    def _b(s, t):
        if isinstance(t, int): return t
        l, r = s._b(t[0]), s._b(t[1]); v = s.new; s.new += 1
        s.adj[v] += [l, r]; s.adj[l].append(v); s.adj[r].append(v); return v
    def edges(s): return [(v, w) for v in s.adj for w in s.adj[v] if v < w]
    def below(s, v, p): return [v] if v < s.n else [l for w in s.adj[v] if w != p for l in s.below(w, v)]
    def path(s, i, j):
        st = [(i, None, [i])]
        while st:
            v, p, q = st.pop()
            if v == j: return q
            st += [(w, v, q + [w]) for w in s.adj[v] if w != p]

def all_x(n): return [((np.arange(2 ** n) >> i) & 1).astype(np.int8) + 1 for i in range(n)]
def join(p, q):
    i = p & q; c = i == 0
    return np.where(c, p | q, i), c
def msg(T, x, v, p, dead=frozenset()):
    """message and cost of the part at v seen from p"""
    if frozenset((v, p)) in dead: return np.full(len(x[0]), 3, np.int8), np.zeros(len(x[0]), np.int16)
    if v < T.n: return x[v], np.zeros(len(x[0]), np.int16)
    a, b = [w for w in T.adj[v] if w != p]
    (m, c), (m2, c2) = msg(T, x, a, v, dead), msg(T, x, b, v, dead)
    m, e = join(m, m2); return m, c + c2 + e
def score(T, x, leaf=0):
    m, c = msg(T, x, T.adj[leaf][0], leaf); return c + ((m & x[leaf]) == 0)
def status(T, x, i, dead=frozenset()):           # +1 u, -1 d, 0 z
    m = msg(T, x, T.adj[i][0], i, dead)[0]
    return np.where(m == 3, 0, np.where(m == x[i], 1, -1))

# ---- polynomials in z as integer lists ----
def XY(m):
    X, Y = [1], [0]
    for _ in range(m - 1):
        L = max(len(X), len(Y)); nX = [(X[i] if i < len(X) else 0) + (Y[i] if i < len(Y) else 0) for i in range(L)]
        X, Y = nX, [0] + [2 * c for c in X]
    return X, Y
def strip(p):
    p = list(map(int, p))
    while p and p[-1] == 0: p.pop()
    return p
def layer(n, v): return 2 if v == 0 else 2 ** v * (math.comb(n-1-v, v) + (math.comb(n-v, v))) if 2 * v <= n else 0

# ================= section 2 =================
def sec2():
    for n in range(4, 14):
        x = all_x(n); X, Y = XY(n - 1)
        for sh in shapes(n):
            T = Tree(sh, n); t = score(T, x); h = np.bincount(t)
            assert strip(h) == [layer(n, v) for v in range(n // 2 + 1)][:len(strip(h))]
            assert np.array_equal(t, score(T, x, n - 1))
            for i in (0, 1, n // 2, n - 1):
                st = status(T, x, i)
                assert strip(np.bincount(t[st == 1])) == strip([2 * c for c in X])
                assert strip(np.bincount(t[st == -1])) == strip([0] + [2 * c for c in X])
                xi = list(x); xi[i] = 3 - x[i]
                assert np.array_equal(score(T, xi) - t, st)
    for n in range(6, 700):
        A = [layer(n, v) for v in range(n // 2 + 1)]; Z = None
        for v in range(n // 2):
            assert A[v+1] * (2*n-3*v) * (v+1) * (n-v-1) == A[v] * 2 * (2*n-3*v-3) * (n-2*v) * (n-2*v-1)
            if v + 2 <= n // 2: assert A[v+1] ** 2 >= A[v] * A[v+2]
            assert 2 * n * A[v] >= (v + 1) * A[v+1]
    for n in (6, 7, 20, 61, 150):                  # (4)
        A = [layer(n, v) for v in range(n // 2 + 1)]
        for v in range(n // 2):
            z = Fr(A[v], A[v+1]); Z = sum(a * z ** j for j, a in enumerate(A))
            assert A[v] * z ** v == A[v+1] * z ** (v+1) >= Z / n
    for z in [i / 280 for i in range(10, 281)]:      # (2), float
        y = (math.sqrt(1 + 8*z) - 1) / 2; X, Y = 1.0, 0.0
        for n in range(2, 60):
            assert abs(X / ((1+z)*X + Y) - 1/(1+z+y)) <= 8 * 2.0**-n + 1e-14
            X, Y = X + Y, 2*z*X
    say('2: layers, R_v, (2), (3), (4), one-leaf status ......... ok')

# ================= section 3 =================
def sec3():
    cnt = 0
    for n in range(7, 13):
        x = all_x(n)
        for sh in shapes(n):
            T = Tree(sh, n); t = score(T, x)
            for i, j in rng.sample(list(itertools.combinations(range(n), 2)), 8):
                for i, j in ((i, j), (j, i)):
                    p = T.path(i, j); inner = p[1:-1]
                    hang = [next((w, v) for w in T.adj[v] if w not in p) for v in inner]
                    si, sj = status(T, x, i), status(T, x, j)
                    free = np.ones(2 ** n, bool)            # no equal pair so far
                    for q in range(len(inner) // 2):        # all pairs, more than the proof uses
                        r1, r2 = (msg(T, x, *hang[2*q+e])[0] for e in (0, 1))
                        eq = (r1 == r2) & (r1 != 3); F = free & eq; free &= ~eq
                        tau = [i] + [l for w in hang[:2*q+2] for l in T.below(*w)]
                        rest = [l for l in range(n) if l not in tau]
                        m, c = msg(T, x, inner[2*q+1], p[2*q+3]); assert (m[F] == r1[F]).all()
                        key = sum((x[l].astype(np.int64) - 1) << a for a, l in enumerate(tau))
                        X, _ = XY(len(rest))                # n' - 1 leaves besides the merged one
                        for k in np.unique(key[F])[:6]:
                            s = F & (key == k)
                            assert s.sum() == 2 ** len(rest) and len(set(si[s])) == 1 and len(set(c[s])) == 1
                            c0 = int(c[s][0])
                            assert strip(np.bincount(t[s & (sj == 1)])) == strip([0] * c0 + X)
                            assert strip(np.bincount(t[s & (sj == -1)])) == strip([0] * (c0+1) + X)
                            cnt += 1
                        # (b): outside colours fixed, pair equal with probability >= z^2/8
                        H = [l for w in hang[2*q:2*q+2] for l in T.below(*w)]
                        ko = sum((x[l].astype(np.int64) - 1) << a for a, l in enumerate(o for o in range(n) if o not in H))
                        for z in (1/28, .2, 1.0):
                            w = z ** t.astype(float)
                            assert (np.bincount(ko, w * eq) >= z*z/8 * np.bincount(ko, w) * (1 - 1e-12)).all()
    say(f'3: factorisation at the first equal pair ({cnt} conditionings), (b) ok')

# ================= section 4 =================
def cut(T, W):
    """Lemma 3, rooted at leaf 0; iterative"""
    order, st = [], [(T.adj[0][0], 0)]
    while st:
        v, p = st.pop(); order.append((v, p))
        if v >= T.n: st += [(w, v) for w in T.adj[v] if w != p]
    val, C = {}, []
    for v, p in reversed(order):
        w = Fr(1) if v < T.n else sum(val[c] for c in T.adj[v] if c != p)
        assert w < 2 * W
        if w >= W: C.append((v, p)); w = Fr(W, 2)
        val[v] = w
    return C
def pieces(T, C):
    dead = {frozenset(e) for e in C}; seen = {}; out = []
    for s in list(T.adj):
        if s in seen: continue
        comp, st = [], [s]; seen[s] = 1
        while st:
            v = st.pop(); comp.append(v)
            for w in T.adj[v]:
                if w not in seen and frozenset((v, w)) not in dead: seen[w] = 1; st.append(w)
        out.append(comp)
    return out, dead
def sec4():
    sys.setrecursionlimit(10000)
    for n in (2, 3, 5, 17, 100, 1000, 3000):
        for sh in (shapes(n) if n > 2 else [1]):
            T = Tree(sh, n)
            for W in (2, 3, 7, 16, 50):
                C = cut(T, W); P, dead = pieces(T, C)
                assert len(C) * W <= 2 * n and len(P) == len(C) + 1
                for comp in P:
                    assert sum(v < n for v in comp) <= 2 * W
                    assert sum(frozenset((v, w)) in dead for v in comp for w in T.adj[v]) <= 4
    say('4: Lemma 3 up to n = 3000 (caterpillars included) ...... ok')
    closed = 0
    for n in (8, 10, 12):
        x = all_x(n)
        for sh in shapes(n) + [cat(list(range(1, n)))] * 3:
            T = Tree(sh, n); t = score(T, x)
            for _ in range(3):
                C = rng.sample(T.edges(), rng.choice((1, 1, 2, 3))); P, dead = pieces(T, C); tot = 0
                for comp in P:                              # cost of each piece, dead edges send *
                    v = next((v for v in comp if v < n), None)
                    if v is None: continue
                    w = T.adj[v][0]
                    if frozenset((v, w)) in dead: continue
                    m, c = msg(T, x, w, v, dead); tot = tot + c + ((m & x[v]) == 0)
                assert (tot <= t).all() and (t <= tot + len(C)).all()                       # (5)
                for comp in P:                              # (c)
                    bd = [(v, w) for v in comp for w in T.adj[v] if frozenset((v, w)) in dead]
                    for i in (v for v in comp if v < n):
                        op = np.zeros(2 ** n, bool)
                        for v, w in bd:
                            p = T.path(i, w); inner = p[1:-1]; ok = np.zeros(2 ** n, bool)
                            hang = [next((h, u) for h in T.adj[u] if h not in p) for u in inner]
                            def clean(h, u):
                                if frozenset((h, u)) in dead: return False
                                return all(clean(g, h) for g in T.adj[h] if g != u)
                            for q in range(len(inner) // 2):
                                if clean(*hang[2*q]) and clean(*hang[2*q+1]):
                                    r1, r2 = msg(T, x, *hang[2*q])[0], msg(T, x, *hang[2*q+1])[0]
                                    ok |= (r1 == r2) & (r1 != 3)
                            op |= ~ok
                        same = status(T, x, i) == status(T, x, i, dead)
                        assert (same | op).all(); closed += int((~op).sum()) if bd else 0
    say(f'4: (5) and screening (c), {closed} non-open (leaf, character) pairs ... ok')

# ================= section 5: exact law of u and d under mu_z for large n (float) =================
def law(sh, z, kind):
    """F[m][r][j]: weight of colourings of the subtree with incoming m, outgoing r, j leaves of the given status"""
    J = {}
    for p in (1, 2, 3):
        for q in (1, 2, 3): J[p, q] = (p & q, 1.0) if p & q else (3, z)
    want = (lambda m, r: m == r) if kind == 'u' else (lambda m, r: m == 3 - r)
    def rec(t):
        if isinstance(t, int):
            return {(m, r): (np.array([0., 1.]) if want(m, r) else np.array([1., 0.])) if r < 3 else np.zeros(2)
                    for m in (1, 2, 3) for r in (1, 2, 3)}, 0.0
        (A, la), (B, lb) = rec(t[0]), rec(t[1]); out = {}
        for m in (1, 2, 3):
            for r in (1, 2, 3): out[m, r] = 0
            for r1 in (1, 2, 3):
                for r2 in (1, 2, 3):
                    r, w = J[r1, r2]
                    out[m, r] = out[m, r] + w * np.convolve(A[J[m, r2][0], r1], B[J[m, r1][0], r2])
        s = max(v.max() for v in out.values()); return {k: v / s for k, v in out.items()}, 0.0
    G, _ = rec(sh); n1 = len(G[1, 1])
    f = np.zeros(n1 + 1)                                       # root leaf coloured a, factor 2 dropped
    for r in (1, 2, 3):
        hit = want(r, 1); w = z if r == 2 else 1.0
        f[int(hit):n1 + int(hit)] += w * G[1, r]
    return f / f.sum()
def sec5():
    for n in (9, 12):                                          # control against enumeration
        x = all_x(n)
        for sh in shapes(n):
            T = Tree(sh, n); t = score(T, x); S = sum((status(T, x, i) == 1).astype(int) for i in range(n))
            D = sum((status(T, x, i) == -1).astype(int) for i in range(n))
            for z in (1/28, .5, 1.):
                w = z ** t.astype(float); w /= w.sum()
                assert np.allclose(np.bincount(S, w, n + 1), law(sh, z, 'u')[:n+1], atol=1e-13)
                assert np.allclose(np.bincount(D, w, n + 1), law(sh, z, 'd')[:n+1], atol=1e-13)
    say('5: law of u and d by dynamic programming agrees with enumeration')
    say('   -ln P(|u - v n| >= 0.06 n)/n and the same for d; variance/n in brackets (float)')
    def lop(n):                                               # caterpillar carrying subtrees of very unequal sizes
        ls = list(range(1, n)); bl = []
        while ls:
            k = min(len(ls), rng.choice((1, 1, 1, 2, 3, 40))); bl.append(bal(ls[:k])); ls = ls[k:]
        return cat(bl)
    def comb2(n):                                             # caterpillar of cherries
        ls = list(range(1, n)); return cat([bal(ls[i:i+2]) for i in range(0, len(ls), 2)])
    for name, mk in (('caterpillar', lambda n: cat(list(range(1, n)))), ('cherries on a path', comb2),
                     ('balanced', lambda n: bal(list(range(1, n)))), ('unequal', lop)):
        for z in (1/28, .3, .97):
            y = (math.sqrt(1 + 8*z) - 1) / 2; g = 1 / (1 + z + y); row = []
            for n in (150, 300, 600):
                sh = mk(n)
                for kind, c in (('u', g), ('d', z * g)):
                    f = law(sh, z, kind); j = np.arange(len(f)); mean = (f * j).sum()
                    assert abs(mean - c * n) < 8                # sum of the finite-size errors in (2)
                    P = f[np.abs(j - c * n) >= .06 * n].sum(); V = (f * (j - c*n) ** 2).sum() / n
                    row.append(f'{-math.log(P) / n if P > 0 else float("inf"):.4f}[{V:.2f}]')
            say(f'   {name:19s} z={z:.3f}  u: ' + ' '.join(row[0::2]) + '   d: ' + ' '.join(row[1::2]))

# ================= constants in 5 and 6 =================
def sec6():
    for eps in (Fr(1, 100), Fr(1, 10), Fr(1, 2), Fr(1), Fr(2)):
        sg, th = eps / 2, eps / 8; d0 = sg / (4 * (1 + sg)); q = 1 - d0; eta = d0 / 3
        assert (3 + eps) / (1 + th) >= 3 + sg and d0 <= Fr(1, 8)
        assert (2 + sg) / (2 * (1 + sg) ** 2) <= 1 - 4 * d0
        zmax = 1 - 3 * d0
        for ups in (Fr(1, 3), Fr(1, 2), Fr(9, 10)): assert (zmax * ups + eta) / (ups - eta) <= q
        assert 1 / (Fr(1, 3) - eta) <= 5
        # from which k on does (7) hold, tested at both ends of the range of n and v
        def ok(k, n):
            z = lambda v: Fr((2*n-3*v) * (v+1) * (n-v-1), 2 * (2*n-3*v-3) * (n-2*v) * (n-2*v-1))
            lo, hi = -(-k // 2), math.floor((1 + th) * k); return z(lo) >= Fr(1, 28) and z(hi) <= zmax
        k0 = next(k for k in (2 ** i for i in range(3, 20)) if all(ok(kk, n) for kk in (k, k+1, 2*k, 9*k)
                  for n in (math.ceil((3 + eps) * kk), 5*kk + 2, 7*kk)))
        de = (1 / q - 1) / 2; D = 1 + de; A = (D + 2*q*de) / (1 - q); E = math.ceil(A / de)
        assert q * (D + de) == 1 and 1 - q == 2*q*de
        top = min(E + 5, 3000)                                  # rational growth: use floats with slack beyond 60
        num = (lambda v: v) if top <= 60 else float
        q_, de_, D_, A_ = map(num, (q, de, D, A)); tol = 0 if top <= 60 else 1e-9
        al = lambda e: min(A_, de_ * max(e - 1, 0)); be = {-1: 0}
        for e in range(top): be[e] = max(0, D_ + q_*al(e+1) + q_*be[e-1] - al(e))
        for e in range(top):
            assert al(e) + be[e] <= A_ + tol and al(e) + be[e] <= D_ + e + tol
            assert e <= E or be[e] <= tol
            if e >= 1: assert q_ * (al(e+1) + be[e-1]) <= e + tol
            assert D_ + q_*al(e+1) + q_*be[e-1] <= al(e) + be[e] + tol
        # packing in (L)
        for k in (5, 40, 400):
            qq = float(q); L, J = [0.0], 0
            while L[-1] < k - 2: J += 1; L.append(L[-1] + qq ** -J)
            for r in range(1, k - 1):
                ov = [max(0, min(r, L[j]) - max(r - 1, L[j-1])) for j in range(1, J + 1)]
                assert abs(sum(ov) - 1) < 1e-9 and all(o < 1e-9 for j, o in enumerate(ov, 1) if j > r)
        say(f'5-7: eps={str(eps):5s} constants, (i)-(iii), balance, packing ok;  1+delta={float(D):.4f}  E={E}  (7) holds from k ~ {k0}')

# ================= section 8 =================
def insert_all(t, l):
    yield (t, l)
    if not isinstance(t, int):
        for a in insert_all(t[0], l): yield (a, t[1])
        for b in insert_all(t[1], l): yield (t[0], b)
def every(n):
    L = [1]
    for l in range(2, n): L = [s for t in L for s in insert_all(t, l)]
    return L
def clusters(T): return {frozenset(T.below(v, p)) for v in T.adj for p in T.adj[v]}
def edge_of(T, S): return next((v, p) for v in T.adj for p in T.adj[v] if frozenset(T.below(v, p)) == S)
def missing_cherry(T, S):
    """step 1: merge common cherries of blocks, then a cherry of T that S lacks"""
    cT, cS = clusters(T), clusters(S); B = [frozenset([i]) for i in range(T.n)]
    while True:
        m = next(((a, b) for a, b in itertools.combinations(B, 2) if a | b in cT and a | b in cS), None)
        if m is None or len(B) <= 3: break
        B = [b for b in B if b not in m] + [m[0] | m[1]]
    return B, next((a, b) for a, b in itertools.combinations(B, 2) if a | b in cT and a | b not in cS)
def df_sum(tx, sx, k): return (sx - tx)[tx == k].sum()
def sec8():
    npairs = used = bad = 0; control = 0
    for n in (5, 6, 7, 8):
        x = all_x(n); reps = {}
        for t in every(n):                                       # one T per shape
            T = Tree(t, n); key = tuple(sorted(tuple(sorted(len(T.path(i, j)) for j in range(n))) for i in range(n)))
            reps.setdefault(key, t)
        full = 2 ** n - 1; ind = np.arange(2 ** n)
        for tt in reps.values():
            T = Tree(tt, n); tx = score(T, x); cT = clusters(T)
            for ss in every(n):
                S = Tree(ss, n)
                if clusters(S) == cT: continue
                npairs += 1; sx = score(S, x); B, (b1, b2) = missing_cherry(T, S); assert len(B) >= 4
                (v1, p1), (v2, p2) = edge_of(S, b1), edge_of(S, b2)
                pth = S.path(v1, v2); inner = pth[1:-1]; assert len(inner) >= 2 and p1 == inner[0] and p2 == inner[-1]
                hang = [next((w, v) for w in S.adj[v] if w not in pth) for v in inner]
                ok = msg(S, x, *hang[0])[0] == 1
                for h in (hang[1], hang[-1]): ok &= msg(S, x, *h)[0] == 2
                for v, p in ((v1, p1), (v2, p2)): ok &= msg(S, x, v, p)[0] != 3
                M1, M2 = (sum(1 << l for l in b) for b in (b1, b2)); df = tx != sx
                hit = df | df[ind ^ M1] | df[ind ^ M2] | df[ind ^ M1 ^ M2]
                assert hit[ok].all(); used += int(ok.sum()); bad += int((~hit).sum())
                if n == 8: control = min(control, int(df_sum(tx, sx, 2)))
    assert bad > 0 and control == -2                             # the hypotheses matter; known loss at n = 8, k = 2
    say(f'8: steps 1 and 2 on all {npairs} pairs n = 5..8 (T up to renaming), {used} characters ok')
    say(f'   controls: {bad} characters outside the hypotheses have t = s four times; worst margin at n = 8, k = 2 is {control}')
    worst = {}
    for n, ks in ((9, (2,)), (12, (2, 3)), (14, (2, 3)), (15, (3, 4))):
        x = all_x(n)
        for a in range(60):
            p = list(range(1, n)); T = rnd(rng.sample(p, n - 1)); q = p[:]
            i, j = rng.sample(range(n - 1), 2); q[i], q[j] = q[j], q[i]
            S = rnd(rng.sample(p, n - 1))
            if a % 2:                                            # near pair: swap two leaf names of T
                sw = lambda t: (sw(t[0]), sw(t[1])) if not isinstance(t, int) else q[t - 1]
                S = sw(T)
            T, S = Tree(T, n), Tree(S, n)
            if clusters(T) == clusters(S): continue
            tx, sx = score(T, x), score(S, x)
            for k in ks:
                c = int(((tx < k) & (sx >= k)).sum()); assert c == int(((tx >= k) & (sx < k)).sum()) > 0
                P = int(np.maximum(sx - k, 0)[tx == k].sum()); N = int(np.maximum(k - sx, 0)[tx == k].sum()); assert P > N
                o = worst.get((n, k), (9., 9., 0.)); worst[n, k] = (min(o[0], c / layer(n, k)), min(o[1], P / c), max(o[2], N / c))
    say('8: sampled pairs, (n,k): min c/|A_k|, min P/c, max N/c: ' + '; '.join(f'{a}: {u:.4f}, {v:.3f}, {w:.3f}' for a, (u, v, w) in worst.items()))
    # step 3 on large random trees: score change at most 12, exact inverse from the side information
    def fit(t, c):
        if isinstance(t, int): return c[t], 0
        (a, u), (b, v) = fit(t[0], c), fit(t[1], c); return (a & b, u+v) if a & b else (3, u+v+1)
    def flip(t, c):
        for l in leaves(t): c[l] ^= 3
    def repair(t, c, want):
        info, node, path_ = None, t, ''
        if fit(t, c)[0] == 3:
            while fit(node[0], c)[0] == 3: node = node[0]; path_ += '0'
            before = fit(t, c)[1]; assert fit(node[1], c)[0] == 3 - fit(node[0], c)[0]
            flip(node[1], c); info = path_; assert fit(t, c)[0] != 3 and fit(t, c)[1] == before - 1
        f = want is not None and fit(t, c)[0] != want
        if f: flip(t, c)
        return info, f
    big = 0
    for _ in range(4000):
        n = rng.choice((12, 30, 80)); ls = list(range(n)); rng.shuffle(ls)
        cuts = sorted(rng.sample(range(1, n), 7)); blk = [rnd(ls[a:b]) for a, b in zip([0] + cuts, cuts + [n])]
        b1, c1, c2, mid, cp, b2, r1, r2 = blk; S = cat([b1, c1, c2, mid, cp, b2]) if rng.random() < .5 else cat([b1, (c1, r1), (c2, r2), mid, cp, b2])
        c = [rng.choice((1, 2)) for _ in range(n)]; c0 = c[:]; s0 = fit(S, c)[1]; todo = [(b1, None), (b2, None), (c1, 1), (c2, 2), (cp, 2)]
        inf = [repair(t, c, w) for t, w in todo]
        for t in (b1, b2):
            if rng.random() < .5: flip(t, c); inf.append((t,))
        d = abs(fit(S, c)[1] - s0); assert d <= 12; big = max(big, d)
        for (t,) in inf[5:]: flip(t, c)
        for (t, _), (info, f) in zip(todo, inf):
            if f: flip(t, c)
            if info is not None:
                for _ in info: t = t[0]
                flip(t[1], c)
        assert c == c0
    say(f'8: step 3 reversible, largest score change seen {big} <= 12')

# ================= (U), (L), Lemma 6 for large k: exact joint counts on block trees =================
def large(eps, top=False):
    def fits(t, m):
        if isinstance(t, int): return m[t], 0
        (a, u), (b, v) = fits(t[0], m), fits(t[1], m); return (a & b, u+v) if a & b else (3, u+v+1)
    def run(sizes, T, S, k):
        b, n = len(sizes), sum(sizes); bits = 2 * n + 8       # Kronecker substitution: polynomials in one integer
        pk = lambda p: sum(c << (bits * i) for i, c in enumerate(p[:k + 2])); mask = (1 << bits) - 1
        lim = (1 << (bits * (k + 2))) - 1
        W = {(m, r): pk(p) for m in set(sizes) for r, p in zip((1, 3), XY(m))}
        tab = defaultdict(lambda: defaultdict(int))
        for m in itertools.product((1, 2, 3), repeat=b):
            tab[tuple(3 if r == 3 else 1 for r in m)][fits(T, m)[1], fits(S, m)[1]] += 1
        P = N = c = 0; tot = 0
        for pat, h in tab.items():
            w = 1
            for m, r in zip(sizes, pat): w = (w * W[m, r]) & lim
            lowk = max(0, k - 2 * b); top = w >> (bits * lowk)
            cs = [(top >> (bits * i)) & mask for i in range(k + 2 - lowk)]
            co = lambda i: cs[i - lowk] if 0 <= i <= k + 1 else 0       # i >= k - 2b always
            for (dt, ds), mult in h.items():
                e = ds - dt; A = mult * co(k - dt); tot += A
                P += max(e, 0) * A; N += max(-e, 0) * A
                c += mult * sum(co(j - dt) for j in range(k - e, k)) if e > 0 else 0   # t = j <= k-1, s = j+e >= k
        assert tot == layer(n, k)
        return float(Fr(P, c)), float(Fr(N, c)), float(Fr(c, tot))
    # control: the same routine against enumeration
    for _ in range(12):
        sizes = [rng.choice((1, 2, 3)) for _ in range(5)]; n = sum(sizes)
        if n > 13: continue
        o = list(range(5)); T, S = rnd(rng.sample(o, 5)), rnd(rng.sample(o, 5)); pos, blk = 0, {}
        for i, m in enumerate(sizes): blk[i] = bal(list(range(pos, pos + m))); pos += m
        sub = lambda t: blk[t] if isinstance(t, int) else (sub(t[0]), sub(t[1]))
        x = all_x(n)
        def rs(t):
            if isinstance(t, int): return x[t], 0
            (a, u), (b, v) = rs(t[0]), rs(t[1]); m, e = join(a, b); return m, u + v + e.astype(int)
        t, s = rs(sub(T))[1], rs(sub(S))[1]
        for k in (2, 3):
            c = int(((t < k) & (s >= k)).sum())
            if c == 0 or 2 * k > n: continue
            r = run(sizes, T, S, k); A = t == k
            assert abs(r[0] - np.maximum(s - t, 0)[A].sum() / c) < 1e-12 and abs(r[1] - np.maximum(t - s, 0)[A].sum() / c) < 1e-12
    if eps == Fr(1, 10):                                         # numbers reported in the package
        nb = ((0, 1), (2, 3)), ((0, 2), (1, 3))
        for n, k in ((93, 30), (310, 100), (975, 300)):
            say(f'   n={n} k={k} NNI 2,2,2,n-6: P/c={run((2, 2, 2, n - 6), *nb, k)[0]:.4f}  c/|A_k|={run((2, 2, 2, n - 6), *nb, k)[2]:.2e}')
    sg = eps / 2; de = (1 / (1 - sg / (4 * (1 + sg))) - 1) / 2
    for k in (40, 200, 800):
        lo = [9, '', 0]; hi = [0, '']; cm = 9
        for n in [5 * k + 2 if top else math.ceil((3 + eps) * k)]:
            jobs = [((1, 1, 1, n-3), ((0, 1), (2, 3)), ((0, 2), (1, 3)), 'NNI 1,1,1,n-3'),
                    ((1, 1, n//2, n - n//2 - 2), ((0, 1), (2, 3)), ((0, 2), (1, 3)), 'NNI 1,1,n/2,n/2'),
                    ((n//4, n//4, n//4, n - 3*(n//4)), ((0, 1), (2, 3)), ((0, 2), (1, 3)), 'NNI equal')]
            for r in range(4 if k < 800 else 2):
                b = 6; a = [rng.choice((1, 1, 2, 5, k // 4)) for _ in range(b - 1)]
                o = list(range(b)); jobs.append((tuple(a + [n - sum(a)]), rnd(rng.sample(o, b)), rnd(rng.sample(o, b)), f'random {a}'))
            for sz, T, S, nm in jobs:
                try: p, q, c = run(sz, T, S, k)
                except ZeroDivisionError: continue                # T = S drawn
                if p < lo[0]: lo = [p, nm]
                if q > hi[0]: hi = [q, nm]
                cm = min(cm, c)
        say(f'   n={n:4d} k={k:3d}  min P/c={lo[0]:.4f} ({lo[1]}), needed in the limit {1 + float(de):.4f};  max N/c={hi[0]:.4f};  min c/|A_k|={cm:.4f}')

JOBS = [(sec2, ()), (sec3, ()), (sec4, ()), (sec5, ()), (sec6, ()), (sec8, ())] + [(large, (Fr(2), True)), (large, (Fr(2),))] + [(large, (e,)) for e in (Fr(1), Fr(1, 2), Fr(1, 10))]
def job(i):
    global say
    buf = []; say = lambda *a: buf.append(' '.join(map(str, a))); rng.seed(20261222 + i)
    f, a = JOBS[i]; t0 = time.time(); f(*a); return buf, f'   [{f.__name__}: {time.time() - t0:.0f} s]'
if __name__ == '__main__':
    from multiprocessing import Pool
    with Pool(4) as pool:
        for i, (buf, end) in enumerate(pool.imap(job, range(len(JOBS)), chunksize=1)):
            if i == 6: say('U/L: exact P_k/c_(k-1), N_k/c_(k-1), c_(k-1)/|A_k| on trees made of common blocks')
            say('\n'.join(buf + [end]))
    say('all checks passed')
