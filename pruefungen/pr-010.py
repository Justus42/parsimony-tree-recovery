"""Independent checks for the review pr-010.md (written from BEWEIS.md, not from the author's programs).

Usage: python3 pr-010.py PART [DIR]      PART = tables | uniform | fixed | sums | thm2 | trees13 | trees18 | trees23
DIR is the folder schranke-5k/zertifikate of the reviewed commit (needed by uniform, fixed, trees13, trees18).
Exact rational arithmetic everywhere except the tree tests, which count in integers. Only the tree parts need numpy.
"""
import glob, json, math, os, random, re, sys
from fractions import Fraction as F
from itertools import product

STEPS = list(product((-1, 0, 1), repeat=2))


def require(ok, *info):                         # unlike assert, survives python -O
    if not ok: raise SystemExit('FAILED ' + repr(info))


# ---------------------------------------------------------------- section 3: tables
def tables():
    """Best possible constants instead of the proposed table: the supremum over all rooted trees of
    (leaf count - factor * cost) is the least fixed point of a max-plus recursion."""
    msgs = 'ab*'
    opp = {'a': 'b', 'b': 'a', '*': '-'}
    def join(p, q):
        if p == '*': return q
        if q == '*' or p == q: return p
        return '*'
    def best(leaf, factor):
        W = {}
        for m, m2 in product(msgs, repeat=2):
            for r in 'ab': W[m, m2, r] = leaf(m, m2, r)
        for step in range(100):
            new = dict(W)
            for m, m2, r1, r2 in product(msgs, repeat=4):
                x = W.get((join(m, r2), join(m2, r2), r1)); y = W.get((join(m, r1), join(m2, r1), r2))
                if x is None or y is None: continue
                key = (m, m2, join(r1, r2)); val = x + y - factor * (opp[r1] == r2)
                if key not in new or val > new[key]: new[key] = val
            if new == W: return W, step
            W = new
        raise SystemExit('FAILED: recursion does not become stationary')
    N, s1 = best(lambda m, m2, r: (m != r) + (m2 == opp[r]), 4)
    M, s2 = best(lambda m, m2, r: int(m == opp[r]), 2)
    K = {'ab': (1, 2, 0), 'a*': (0, 2, 0), '*b': (2, 1, 0), 'aa': (0, 2, -1), 'bb': (2, 0, -1), '**': (1, 1, 0)}
    print('stationary after', s1, 'and', s2, 'rounds')
    for p, row in K.items():
        got = tuple(N[p[0], p[1], r] for r in msgs)
        print('  pair', p, 'table', row, 'true supremum', got)
        require(all(g <= t for g, t in zip(got, row)), p)
    for m, row in {'a': (0, 1, -1), 'b': (1, 0, -1), '*': (0, 0, 0)}.items():
        require(all(M[m, m, r] <= t for r, t in zip(msgs, row)), m)
    print('flip lemma: (n-u(x)) + d(y) - 4v <=', N['a', 'b', 'a'] + 1)
    print('(D): z + 2d - 4v <=', max(N['a', 'a', r] + (0, 2, 1)[i] - 4 * (r == 'b') for i, r in enumerate(msgs)),
          '  d - 2v <=', max(M['a', 'a', r] + (r == 'b') - 2 * (r == 'b') for r in msgs))
    require(N['a', 'b', 'a'] + 1 <= 2)
    require(all(N['a', 'a', r] + (0, 2, 1)[i] - 4 * (r == 'b') <= 0 and M['a', 'a', r] - (r == 'b') <= 0 for i, r in enumerate(msgs)))


# ---------------------------------------------------------------- section 6: tables of charges
def load(path):
    d = json.load(open(path)); Q = d['Q']
    v = {tuple(int(q) for q in c.split(',')): tuple(F(x, Q) for x in w) for c, w in d['classes'].items()}
    require(all(l <= 0 <= min(a, b, f) and l + a + b >= 0 for l, a, b, f in v.values()), path, 'signs or (M)')
    D = F(*d['D']); require(d['kind'] == 'L' or D > 1, path, 'D')
    return d, v, D


def polymin(p0, p1, p2, U):
    pts = [F(0), U]
    if p2 > 0 and 0 < -p1 / (2 * p2) < U: pts.append(-p1 / (2 * p2))
    return min(p0 + p1 * u + p2 * u * u for u in pts)


def uniform_ok(d, v, D, K):
    """(U) for every k >= K, n = 5k+3; returns None or the first violated condition."""
    R, E = d['R'], d['E']
    if set(v) != {(r, e) for r in range(R + 1) for e in range(E + 1)} - {(0, 0)}: return 'classes missing'
    if any(v[r, E][2] or v[r, E][3] for r in range(R + 1)): return 'tail in e'
    inG = lambda r, e: r >= 0 and e >= 0 and (r, e) != (0, 0)
    g = lambda r, e: v[min(r, R), min(e, E)]
    worst = None
    for r, e in product(range(R + 3), range(E + 3)):      # larger r, e repeat the last pattern, see review
        if not inG(r, e): continue
        l, a, b, f = g(r, e)
        for dt, ds in STEPS:                              # r = k-t, e = s-k
            q = l + a * dt + b * ds; r2, e2 = r - dt, e + ds
            if inG(r2, e2):
                l2, a2, b2, _ = g(r2, e2); q += l2 - a2 * dt - b2 * ds
            if q > 0: return 'P', r, e, dt, ds
        if f > 0:
            if r == 0 or any(not inG(r - x, e + 1) for x in (-1, 0, 1) if r - x >= 0): return 'F', r, e
            if K + 1 < 4 * e: return 'F level', r, e      # n = 5k+3 >= 4(k+e)+2 for all k >= K
        m = max([g(r + x, e - 1)[3] for x in (-1, 0, 1) if inG(r + x, e - 1)] or [F(0)])
        cap = F(e) if r == 0 else -D
        # n/k = 5+3u, (n-4t)/k = 1+(3+4r)u, (n-4s)/k = 1+(3-4e)u, 1/rho_(k+e-1) = (2+2eu)/(3+(5-2e)u)
        c0 = cap + f + 5 * l + a + b; c1 = 3 * l + a * (3 + 4 * r) + b * (3 - 4 * e)
        w = 5 - 2 * e
        if m == 0: w = 0
        elif 3 + w * F(1, K) <= 0: return 'denominator', r, e
        x = polymin(3 * c0 - 2 * m, w * c0 + 3 * c1 - 2 * e * m, w * c1, F(1, K))
        if x < 0: return 'B', r, e, float(x)
        worst = x if worst is None else min(worst, x)
    return None if worst >= 0 else 'B'


def fixed_ok(d, v, D, k, n):
    """balance lemma for one k and one n, every class (t, s); returns None or the first violated condition."""
    kind, R, E = d['kind'], d['R'], d['E']
    if kind == 'U':
        if not d['uniform'] and set(v) != {(r, e) for r in range(k) for e in range(E + 1)} - {(0, 0)}: return 'classes missing'
        if any(v[r, E][2] or v[r, E][3] for r in range(R + 1)): return 'tail in e'
        inG = lambda t, s: 1 <= t <= k <= s and (t, s) != (k, k)
        g = lambda t, s: v[min(k - t, R), min(s - k, E)]
        cap = lambda t, s: F(s - k) if t == k else -D
        classes = [(t, s) for t in range(1, k + 1) for s in range(k, k + E + 4) if inG(t, s)]
    else:
        if set(v) != {(r, e) for r in range(R + 1) for e in range(k - 1)}: return 'classes missing'
        if any(any(v[R, e]) for e in range(k - 1)): return 'tail in r'
        inG = lambda t, s: t >= k and 1 <= s <= k - 1
        g = lambda t, s: v[min(t - k, R), k - 1 - s]
        cap = lambda t, s: F(s + 1 - k) if t == k else F(1)
        classes = [(t, s) for t in range(k, k + R + 4) for s in range(1, k)]
    for t, s in classes:
        l, a, b, f = g(t, s)
        for dt, ds in STEPS:
            if t + dt < 1 or s + ds < 1: continue         # score 0 only for constant characters, class (0,0)
            q = l + a * dt + b * ds
            if inG(t + dt, s + ds):
                l2, a2, b2, _ = g(t + dt, s + ds); q += l2 - a2 * dt - b2 * ds
            if q > 0: return 'P', t, s, dt, ds
        if f > 0:
            v0 = s if kind == 'U' else t
            goal = [(t + x, s + 1) if kind == 'U' else (t + 1, s + x) for x in (-1, 0, 1)]
            if n < 4 * v0 + 2 or any(min(c) >= 1 and not inG(*c) for c in goal): return 'F', t, s
        src = [(t + x, s - 1) if kind == 'U' else (t - 1, s + x) for x in (-1, 0, 1)]
        m = max([g(*c)[3] for c in src if inG(*c)] or [F(0)])
        lev = (s if kind == 'U' else t) - 1
        inflow = m * F(2 * lev + 2, n - 2 * lev) if m else 0
        x = cap(t, s) + f + (n * l + a * (n - 4 * t) + b * (n - 4 * s)) / k - inflow
        if x < 0: return 'B', t, s, float(x)
    return None


def mutants(d, v):
    """changed tables that a checker has to look at: one entry moved by 10 percent"""
    rng = random.Random(1)
    for _ in range(60):
        c = rng.choice(sorted(v)); i = rng.randrange(4); w = dict(v); x = list(v[c])
        x[i] = x[i] * F(11, 10) if rng.random() < .5 else x[i] * F(9, 10)
        if x[i] != v[c][i]: w[c] = tuple(x); yield w


def uniform(folder):
    d, v, D = load(os.path.join(folder, 'U_ab07.json')); require(d['uniform'] and d['k'] == 7)
    require(uniform_ok(d, v, D, 7) is None, uniform_ok(d, v, D, 7))
    print('U_ab07: all k >= 7 at n = 5k+3 ok, D =', D)
    for k in range(7, 41):
        for n in (5 * k + 3, 5 * k + 4, 7 * k): require(fixed_ok(d, v, D, k, n) is None, k, n, fixed_ok(d, v, D, k, n))
    print('direct check k = 7..40 ok')
    ms = list(mutants(d, v)); print('mutants rejected:', sum(uniform_ok(d, w, D, 7) is not None for w in ms), 'of', len(ms))
    print('control, D = 3/2 rejected:', uniform_ok(d, v, F(3, 2), 7) is not None)


def fixed(folder):
    have = {'U': set(), 'L': set()}
    for p in sorted(glob.glob(os.path.join(folder, '*.json'))):
        d, v, D = load(p)
        if d['uniform']: continue
        kind, k = re.match(r'([UL])_k(\d+)', os.path.basename(p)).groups(); k = int(k); require(kind == d['kind'] and k == d['k'])
        for n in (5 * k + 3, 5 * k + 4, 6 * k + 9): require(fixed_ok(d, v, D, k, n) is None, p, n, fixed_ok(d, v, D, k, n))
        ms = list(mutants(d, v)); bad = sum(fixed_ok(d, w, D, k, 5 * k + 3) is not None for w in ms)
        have[kind].add(k); print(os.path.basename(p), 'ok; mutants rejected', bad, 'of', len(ms))
    print('U:', sorted(have['U']), ' L:', sorted(have['L']))
    fail = {k for k in range(2, 150) if not lstar(5 * k + 3, k)}
    require(have['U'] == set(range(2, 7)) and fail <= have['L'], fail)
    print('every k = 2..149 is covered for (L), k = 2..6 for (U)')


# ---------------------------------------------------------------- (L*)
def lstar(n, k):
    """exists J with n >= 4(k+J-1)+2 and Pi_1+...+Pi_J >= k-2; products rounded down at 40 digits"""
    S = 10 ** 40; pi, tot, J = S, 0, 0
    while tot < (k - 2) * S:
        i = k + J
        if n < 4 * i + 2: return False
        pi = pi * (n - 2 * i) // (2 * i + 2); tot += pi; J += 1
    return True


def sums():
    print('(L*) at n = 5k+3 fails for', [k for k in range(2, 150) if not lstar(5 * k + 3, k)], '(2 <= k < 150)')
    require(all(lstar(5 * k + 3, k) for k in range(150, 20001))); print('(L*) direct for 150 <= k <= 20000 ok')
    q = F(5, 4)                                            # k >= 150, m = floor(k/10) >= 15
    require(5 * (q ** 16 - 1) >= 157 and 5 * q ** 16 * (q - 1) > 10)
    # (2.8k+3)/(2.2k+2) > 5/4  <=>  0.05k + 0.5 > 0 ;  level condition 5k+3 >= 4.4k+2
    print('estimate for k >= 150 ok')


# ---------------------------------------------------------------- section 7
def two_flows(k, n, dl, E):
    """choose eta, then check the balance of both flows class by class instead of (i)-(iii)"""
    v = k + E; rho = F(n - 2 * v, 2 * v + 2)
    if not (dl * dl * E > 1 + 3 * dl and rho > 1 + dl and n >= 4 * v + 2): return False
    eta = F(1, 100)
    while True:
        D = 1 + eta; q = 1 / (D + dl); A = (D + 2 * q * dl) / (1 - q)
        if rho >= D + dl and dl * E >= A: break
        eta /= 10
        if eta < F(1, 10 ** 30): return False
    S = 10 ** 60                                           # beta rounded up at 60 digits, compared with tolerance 1e-40
    up = lambda x: F(-((-x.numerator * S) // x.denominator), S)
    al = lambda e: min(A, dl * max(e - 1, 0))
    b_prev, tol = F(0), F(1, 10 ** 40)
    for e in range(E + 4):
        b = up(max(F(0), D + q * al(e + 1) + q * b_prev - al(e)))
        require(al(e) + b <= A + tol and (e <= E or b == 0), 'cap A / last level', e)
        require(q * (al(e + 1) + b_prev) <= e + tol, 'inflow at t = k', e)
        b_prev = b
    require(al(E + 4) == A)
    return True


def thm2():
    for eps in [F(1), F(9, 10), F(3, 4), F(1, 2), F(1, 3), F(1, 4), F(1, 5), F(1, 7), F(1, 10)]:
        k = math.ceil(800 / eps ** 3); dl = eps / 4; E = math.floor((16 + 12 * eps) / eps ** 2) + 1
        for kk in (k, k + 1, 3 * k):
            n = math.ceil((4 + eps) * kk)
            require(E * eps ** 2 <= 29 and two_flows(kk, n, dl, E), eps, kk)
            y = (eps * kk / 2 - F(5, 2)) / F(9, 2); J = math.floor(y) + 1
            require(J * 10 >= eps * kk and F(n - 2 * (kk + J - 1), 2 * (kk + J - 1) + 2) >= 1 + dl)
            require(dl * J * J / 2 >= kk and lstar(n, kk), eps, kk)
        print('eps', eps, 'k0', k, 'E', E, 'ok', flush=True)
    v = 266 + 29; print('eps = 1, k = 266, n = 1330: rho_(k+E) =', F(1330 - 2 * v, 2 * v + 2), 'and 1+delta = 5/4')
    # eps > 1 is not in the text: k < 800 with n >= (4+eps)k, k >= 800/eps^3 but n < 5k+3
    gap = []
    for k in range(1, 800):
        n = 5 * k + 2
        while n > 4 * k and k * F(n - 4 * k, k) ** 3 >= 800 and n > 5 * k: gap.append((k, n)); n -= 1
    print('eps > 1, outside theorem 1 and theorem 2:', gap)
    for k, n in gap:
        for j in range(2, k + 1): require(two_flows(j, n, F(1, 4), 29) and lstar(n, j), k, n, j)
    print('the same argument (delta = 1/4, E = 29) covers these pairs, too')


# ---------------------------------------------------------------- small trees
def tree_tools():
    import numpy as np
    def random_tree(n, rng, shape='uniform'):              # nested tuples, unrooted tree hung at leaf 0
        t = (1, 2)
        for x in range(3, n):
            def paths(t, p=()):
                yield p
                if isinstance(t, tuple): yield from paths(t[0], p + (0,)); yield from paths(t[1], p + (1,))
            ps = list(paths(t))
            p = rng.choice(ps) if shape == 'uniform' else max(ps, key=len) if shape == 'cat' else min((q for q in ps if not isinstance(get(t, q), tuple)), key=len)
            t = put(t, p, (get(t, p), x))
        return t
    def get(t, p):
        for i in p: t = t[i]
        return t
    def put(t, p, new):
        if not p: return new
        return (put(t[0], p[1:], new), t[1]) if p[0] == 0 else (t[0], put(t[1], p[1:], new))
    def relabel(t, perm): return tuple(relabel(c, perm) for c in t) if isinstance(t, tuple) else perm[t]
    def hang(t):                                           # drop leaf 0 from a rooted tuple: tree seen from leaf 0
        def has(t): return t == 0 if not isinstance(t, tuple) else has(t[0]) or has(t[1])
        def go(t, above):
            if t == 0: return above
            a, b = t if has(t[0]) else (t[1], t[0])
            return go(a, b if above is None else (b, above))
        return go(t, None)
    def splits(t, n):
        out = set()
        def go(t):
            m = sum(go(c) for c in t) if isinstance(t, tuple) else 1 << t
            out.add(m); return m
        go(t); return frozenset(out)                       # sides without leaf 0
    def nni(t, rng):
        ps = []
        def walk(t, p):
            if isinstance(t, tuple):
                for i in (0, 1):
                    if isinstance(t[i], tuple): ps.append((p, i))
                    walk(t[i], p + (i,))
        walk(t, ()); p, i = rng.choice(ps); node = get(t, p); low, other = node[i], node[1 - i]; j = rng.randrange(2)
        return put(t, p, ((low[j], other), low[1 - j]))
    def score(t, n):
        """definition of l: minimum over all inner states, by dynamic programming (no Fitch sets)"""
        x = np.arange(1 << n, dtype=np.uint32)
        def go(t):
            if not isinstance(t, tuple):
                bit = ((x >> t) & 1).astype(np.uint8); return bit * 64, (1 - bit) * 64     # 64 = forbidden
            A0, A1 = go(t[0]); B0, B1 = go(t[1])
            return np.minimum(A0, A1 + 1) + np.minimum(B0, B1 + 1), np.minimum(A1, A0 + 1) + np.minimum(B1, B0 + 1)
        a, b = go(t); bit = (x & 1).astype(np.uint8)
        return np.where(bit == 0, np.minimum(a, b + 1), np.minimum(b, a + 1)).astype(np.int8)
    return np, random_tree, relabel, splits, nni, score, hang


def one_tree(np, v, n):
    """(D), flip lemma, flow lemma on one tree"""
    x = np.arange(1 << n, dtype=np.uint32); u = np.zeros(1 << n, np.int16); d = u.copy()
    for i in range(n): w = v[x ^ np.uint32(1 << i)] - v; u += w == 1; d += w == -1
    w = v.astype(np.int16); nc = w > 0
    require((d <= 2 * w)[nc].all() and (u - d >= n - 4 * w)[nc].all() and (n - u <= 4 * w)[nc].all(), 'D')
    inflow = np.zeros(1 << n)
    for i in range(n):
        y = x ^ np.uint32(1 << i); up = nc & (v[y] == v + 1)
        require(((n - u) + d[y] <= 4 * w + 2)[up].all(), 'flip lemma')
        down = nc & (v[y] == v - 1) & (v > 1); inflow[down] += 1 / u[y][down]
    for s in range(1, n // 2):
        if n >= 4 * s + 2 and (v == s + 1).any(): require(inflow[v == s + 1].max() <= (2 * s + 2) / (n - 2 * s) + 1e-9, 'flow lemma')
    return u, d


def pair(np, t, s, n):
    H = n // 2 + 2; a = np.bincount(t.astype(np.int64) * H + s, minlength=H * H).reshape(H, H); out = {}
    require((a.sum(0) == a.sum(1)).all(), 'equal distribution')
    for k in range(1, H - 1):
        P = sum((j - k) * int(a[k, j]) for j in range(k, H)); N = sum((k - j) * int(a[k, j]) for j in range(k))
        c = int(a[:k, k:].sum()); require(c == int(a[k:, :k].sum()), '(1)')
        out[k] = (P, c, N)
        if k > 1 and lstar(n, k): require(N <= c, 'consequence of (L*)', n, k, N, c)
        if n >= 5 * k + 3: require(P > N and N <= c and (k == 1 or P * 1000 > 1000 * c), 'theorem', n, k, P, c, N)
    return out


def simulate(np, d, v, D, t, s, ut, dt, us, ds, n, k):
    """the balance lemma run literally on one pair of trees, (U) tables only"""
    x = np.arange(1 << n, dtype=np.uint32); R, E = d['R'], d['E']; Q = d['Q']
    G = (t >= 1) & (t <= k) & (s >= k) & ~((t == k) & (s == k))
    r = np.clip(k - t, 0, R); e = np.clip(s - k, 0, E); tab = np.zeros((4, R + 1, E + 1), np.int64)
    for c, w in v.items():
        for i in range(4): tab[i][c] = int(w[i] * Q)
    L, A, B, f = (np.where(G, tab[i][r, e], 0) for i in range(4))
    total = 0; recv = np.zeros(1 << n)
    for i in range(n):
        y = x ^ np.uint32(1 << i); a1 = t[y].astype(int) - t; b1 = s[y].astype(int) - s
        q = L + A * a1 + B * b1; total += int(q.sum()); require((q + np.where(G[y], q[y], 0) <= 0)[G].all(), 'charges')
        m = b1 == -1; recv[m] += (f[y][m] / us[y][m].clip(1))
    bracket = n * L + A * (n - 4 * t.astype(int)) + B * (n - 4 * s.astype(int))
    own = n * L + A * (ut - dt).astype(int) + B * (us - ds).astype(int)
    require(total <= 0 and int(own.sum()) == total and (own >= bracket).all(), 'sum of charges')
    require(abs(recv.sum() - f.sum()) < 1e-3 * max(1, f.sum()) and (recv[~G] == 0).all(), 'flow stays inside')


def trees(n, pairs, folder=None, k=None):
    np, rt, relabel, splits, nni, score, hang = tree_tools(); rng = random.Random(n); low = {}
    if n == 13:                                            # positive control, Fischer's example 1
        T = (1, ((2, 3), ((4, 5), (6, 7)))); S = (1, ((6, 7), ((2, 3), (4, 5))))
        P, c, N = pair(np, score(T, 8), score(S, 8), 8)[2]; print('control n = 8, k = 2: P - N =', P - N); require(P - N == -2)
        # counterexample to (L) quoted in section 9, outside the theorems: n = 12, k = 3
        T = ((((((0, 1), (2, 3)), (6, 7)), (8, 9)), (10, 11)), (4, 5)); S = (((8, 9), (10, 11)), ((2, 3), ((4, 5), ((0, 1), (6, 7)))))
        t, s = score(hang(T), 12), score(hang(S), 12)
        print('n = 12, k = 3, trees of section 9: (P, c, N) =', pair(np, t, s, 12)[3], ' (L*) applies:', lstar(12, 3))
        for m in range(4, 13):
            for sh in ('uniform', 'uniform', 'uniform', 'cat', 'bal'): one_tree(np, score(rt(m, rng, sh), m), m)
        cnt = 0
        for m in (8, 9, 10, 11, 12, 14):
            for _ in range(40):
                T = rt(m, rng); S = rng.choice((nni(T, rng), rt(m, rng)))
                if splits(T, m) != splits(S, m): pair(np, score(T, m), score(S, m), m); cnt += 1
        print('single trees n = 4..12 ok, pairs n = 8..12 and 14 ok:', cnt)
    cert = load(os.path.join(folder, 'U_k%02d.json' % k)) if folder else None
    done = 0
    for i in range(pairs):
        T = rt(n, rng, ('uniform', 'cat', 'bal')[i % 3])
        if i % 2: S = nni(T, rng)
        else: p = list(range(1, n)); rng.shuffle(p); S = relabel(rt(n, rng, ('bal', 'uniform', 'cat')[i // 2 % 3]), [0] + p)
        if splits(T, n) == splits(S, n): continue
        t, s = score(T, n), score(S, n); done += 1
        for q, (P, c, N) in pair(np, t, s, n).items():
            if n >= 5 * q + 3 and q > 1: low[q] = min(low.get(q, 9e9), P / c)
        if cert and i < 12: simulate(np, *cert, t, s, *one_tree(np, t, n), *one_tree(np, s, n), n, k)
    print('n =', n, 'pairs', done, 'ok, smallest P_k/c_(k-1):', low, '; balance lemma simulated' if cert else '')


if __name__ == '__main__':
    part = sys.argv[1]; folder = sys.argv[2] if len(sys.argv) > 2 else None
    {'tables': tables, 'sums': sums, 'thm2': thm2, 'uniform': lambda: uniform(folder), 'fixed': lambda: fixed(folder),
     'trees13': lambda: trees(13, 300, folder, 2), 'trees18': lambda: trees(18, 24, folder, 3), 'trees23': lambda: trees(23, 4)}[part]()
