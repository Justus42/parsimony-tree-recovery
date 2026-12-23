"""Independent checks for the review of pull request 93 (ohne-glattheit/BEWEIS.md).

Shares no code with the pull request. All of this is a hint, not a proof: no program reaches
the range k >= K of the theorems.

Usage: python3 pr-093.py [part ...]   parts: law moments runs scale lemma4 count local wins sites
Needs numpy. All parts together: about 40 seconds.
"""
import cmath, itertools, math, random, sys, time
import numpy as np

A, B, N = 0, 1, 2                      # messages a, b, * ("none")
JOIN = [[(A, 0), (N, 1), (A, 0)], [(N, 1), (B, 0), (B, 0)], [(A, 0), (B, 0), (N, 0)]]


# ---------- joint law of (message in T, message in S) with weights z^t W^j, j = 0, 1, 2 ----------
# A law is {(mT, mS): (w0, w1, w2)}. z is an integer 2^B (exact, Kronecker) or a complex number.

class Ring:
    def __init__(self, z, scale=False):
        self.z, self.zp = z, [1, z, z * z]
        for _ in range(40):
            self.zp.append(self.zp[-1] * z)
        self.lam = (1 + cmath.sqrt(1 + 8 * z)) / 2 if scale else 1
        self.cache = {}

    def block(self, d):
        if d not in self.cache:
            x, y, l = 1 / self.lam if self.lam != 1 else 1, 0, self.lam
            for _ in range(d - 1):
                x, y = (x + y, 2 * self.z * x) if l == 1 else ((x + y) / l, 2 * self.z * x / l)
            self.cache[d] = {(A, A): (x, 0, 0), (B, B): (x, 0, 0)}
            if d > 1:
                self.cache[d][(N, N)] = (y, 0, 0)
        return self.cache[d]


def times(p, q):
    return (p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[0] * q[2] + 2 * p[1] * q[1] + p[2] * q[0])


def evaluate(tree, msgs):
    if isinstance(tree, int):
        return msgs[tree], 0
    u, c = evaluate(tree[0], msgs)
    v, e = evaluate(tree[1], msgs)
    m, k = JOIN[u][v]
    return m, c + e + k


def site(R, laws, tT, tS):
    """laws of the legs; tT, tS nested pairs of leg numbers (the root leg is the output)"""
    out = {}
    memo = {}
    for combo in itertools.product(*[list(l.items()) for l in laws]):
        kT, kS = tuple(c[0][0] for c in combo), tuple(c[0][1] for c in combo)
        if kT not in memo:
            memo[kT] = (evaluate(tT, kT), evaluate(tS, kT))
        if kS not in memo:
            memo[kS] = (evaluate(tT, kS), evaluate(tS, kS))
        (mT, cT), (mS, cS) = memo[kT][0], memo[kS][1]
        w = combo[0][1]
        for c in combo[1:]:
            w = times(w, c[1])
        d = cS - cT
        z = R.zp[cT]
        w = (w[0] * z, (w[1] + d * w[0]) * z, (w[2] + 2 * d * w[1] + d * d * w[0]) * z)
        o = out.get((mT, mS), (0, 0, 0))
        out[(mT, mS)] = (o[0] + w[0], o[1] + w[1], o[2] + w[2])
    return out


def total(R, law1, law2):
    s = [0, 0, 0]
    for w in site(R, [law1, law2], (0, 1), (0, 1)).values():
        for i in range(3):
            s[i] += w[i]
    return s


# ---------- plans: ('b', d) block | ('c', [d...], sub) chain | ('v', sub, sub) | ('s', tT, tS, subs) ----------

def size(p):
    if p[0] == 'b':
        return p[1]
    if p[0] == 'c':
        return sum(p[1]) + size(p[2])
    return sum(size(q) for q in (p[1:] if p[0] == 'v' else p[3]))


def law(R, p, only=None, cnt=None):
    """only: number of the single site to rebuild (None: all, -1: none)"""
    cnt = cnt if cnt is not None else [0]
    if p[0] == 'b':
        return R.block(p[1])
    if p[0] == 'c':
        l = law(R, p[2], only, cnt)
        for d in p[1]:
            l = site(R, [l, R.block(d)], (0, 1), (0, 1))
        return l
    if p[0] == 'v':
        return site(R, [law(R, p[1], only, cnt), law(R, p[2], only, cnt)], (0, 1), (0, 1))
    me = cnt[0]
    cnt[0] += 1
    subs = [law(R, q, only, cnt) for q in p[3]]
    return site(R, subs, p[1], p[2] if only is None or only == me else p[1])


def sites_in(p):
    if p[0] == 'b':
        return 0
    if p[0] == 'c':
        return sites_in(p[2])
    if p[0] == 'v':
        return sites_in(p[1]) + sites_in(p[2])
    return 1 + sum(map(sites_in, p[3]))


def exact(p, d, only=None):
    """integer polynomials sum z^t and sum z^t W and number sum W^2; root = block of d leaves"""
    n = size(p) + d
    bits = n + 40
    R = Ring(1 << bits)
    s = total(R, law(R, p, only), R.block(d))
    out = []
    for v in s:
        c, half = [], 1 << (bits - 1)
        while v:
            r = v & ((1 << bits) - 1)
            if r >= half:
                r -= 1 << bits
            c.append(r)
            v = (v - r) >> bits
        out.append(c)
    return n, out[0], out[1], sum(out[2])


def leaves_of(p, tag, T):
    """explicit nested tree on labelled leaves, for brute force"""
    if p[0] == 'b':
        t = tag.pop()
        for _ in range(p[1] - 1):
            t = (t, tag.pop())
        return t
    if p[0] == 'c':
        t = leaves_of(p[2], tag, T)
        for d in p[1]:
            t = (t, leaves_of(('b', d), tag, T))
        return t
    if p[0] == 'v':
        x = leaves_of(p[1], tag, T)
        return (x, leaves_of(p[2], tag, T))
    subs = [leaves_of(q, tag, T) for q in p[3]]
    build = lambda t: subs[t] if isinstance(t, int) else (build(t[0]), build(t[1]))
    return build(p[1] if T else p[2])


def lengths(tree, n):
    """Sankoff over all 2^n characters at once"""
    X = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1

    def go(t):
        if isinstance(t, int):
            return np.where(X[:, t] == 0, 0, 99), np.where(X[:, t] == 1, 0, 99)
        (a, b), (c, d) = go(t[0]), go(t[1])
        return np.minimum(a, b + 1) + np.minimum(c, d + 1), np.minimum(b, a + 1) + np.minimum(d, c + 1)
    return np.minimum(*go(tree))


# ---------- random ingredients ----------

def rtree(rng, items):
    items = list(items)
    while len(items) > 1:
        i, j = rng.sample(range(len(items)), 2)
        x, y = items[i], items[j]
        items = [v for k, v in enumerate(items) if k not in (i, j)] + [(x, y)]
    return items[0]


def splits(t):
    out = set()

    def go(t):
        if isinstance(t, int):
            return frozenset([t])
        s = go(t[0]) | go(t[1])
        out.add(s)
        return s
    go(t)
    return out


def rsite(rng, g):
    while True:
        a, b = rtree(rng, range(g)), rtree(rng, range(g))
        if splits(a) != splits(b):
            return a, b


def rplan(rng, r, gap, dsize, g=3):
    """r sites joined by chains of `gap` blocks, with ordinary branchings in between"""
    chain = lambda q: ('c', [dsize() for _ in range(gap)], q) if gap else q
    if r == 1:
        a, b = rsite(rng, g)
        return ('s', a, b, [('b', dsize()) for _ in range(g)])
    if r >= 2 and rng.random() < .35:
        k = rng.randint(1, r - 1)
        return ('v', chain(rplan(rng, k, gap, dsize, g)), chain(rplan(rng, r - k, gap, dsize, g)))
    a, b = rsite(rng, g)
    if r >= 3 and rng.random() < .4:
        k = rng.randint(1, r - 2)
        subs = [chain(rplan(rng, k, gap, dsize, g)), chain(rplan(rng, r - 1 - k, gap, dsize, g))]
    else:
        subs = [chain(rplan(rng, r - 1, gap, dsize, g))]
    return ('s', a, b, subs + [('b', dsize()) for _ in range(g - len(subs))])


def H_of(D):
    H, s = [], 0
    for v in D:
        s += v
        H.append(s)
    assert s == 0 and min(H) >= 0
    return H


# ---------- parts ----------

def part_law():
    rng = random.Random(1)
    ok = 0
    while ok < 40:
        p = rplan(rng, rng.choice((1, 2, 3)), rng.choice((0, 1, 2)), lambda: rng.choice((1, 1, 2, 3)), rng.choice((3, 4)))
        n = size(p) + 1
        if n > 14:
            continue
        n, P, D, W2 = exact(p, 1)
        t = lengths((leaves_of(p, list(range(n - 1)), True), n - 1), n)
        s = lengths((leaves_of(p, list(range(n - 1)), False), n - 1), n)
        for k in range(len(P)):
            assert (t == k).sum() == P[k] and (s == k).sum() == P[k]
            assert (s - t)[t == k].sum() == (D[k] if k < len(D) else 0)
        assert ((s - t) ** 2).sum() == W2
        ok += 1
    print("law: 40 plans (n <= 14) against Sankoff over all characters: equal")


def part_moments():
    """Lemma 2 of PR 91 with growth in r: exact moments of N^{a*}, up to r = 24"""
    rmax = 24
    C = [[math.comb(r, i) for i in range(r + 1)] for r in range(rmax + 1)]
    rng = random.Random(2)
    leaf = (1, {(ty, m): np.full(rmax + 1, 0.5) if m != N else np.zeros(rmax + 1) for ty in 'ab' for m in (A, B, N)})
    prob = {}

    def combine(u, v):
        (n1, L1), (n2, L2) = u, v
        out = {(ty, m): np.zeros(rmax + 1) for ty in 'ab' for m in (A, B, N)}
        for ty in 'ab':
            me, other = (A, B) if ty == 'a' else (B, A)
            down = {me: None, other: 'b' if ty == 'a' else 'a', N: ty}   # change a* seen through message m
            for m1 in (A, B, N):
                for m2 in (A, B, N):
                    t1, t2 = down[m2], down[m1]
                    x = L1[(t1 or 'a', m1)].copy()
                    y = L2[(t2 or 'a', m2)].copy()
                    if t1 is None:
                        x[1:] = 0
                    if t2 is None:
                        y[1:] = 0
                    out[(ty, JOIN[m1][m2][0])] += np.array([sum(C[r][i] * x[i] * y[r - i] for i in range(r + 1)) for r in range(rmax + 1)])
        return n1 + n2, out

    worst = np.zeros(rmax + 1)
    bad = 0

    def record(v, ch=None):
        nonlocal bad
        n, L = v
        M = sum(L[('a', m)] for m in (A, B, N))
        for r in range(1, rmax + 1):
            q = M[r] / n ** (.47 * r)
            worst[r] = max(worst[r], q if r == 1 else (q / math.factorial(r) ** 2) ** (1 / (r - 1)))
        if ch:
            (n1, L1), (n2, L2) = ch
            M1, M2 = (sum(l[('a', m)] for m in (A, B, N)) for l in (L1, L2))
            be = lambda d: 2 / 3 + (-1) ** d / (3 * 2.0 ** min(d, 60))
            for r in range(2, rmax + 1):
                rhs = be(n2) * M1[r] + be(n1) * M2[r] + 4 * sum(C[r][i] * M1[i] * M2[r - i] for i in range(1, r))
                bad += M[r] > rhs * (1 + 1e-9)
    record(leaf)
    full = [leaf]
    for _ in range(11):
        full.append(combine(full[-1], full[-1])); record(full[-1], (full[-2], full[-2]))
    for unit in range(3):
        c = full[unit]
        for _ in range(150):
            o = c; c = combine(c, full[unit]); record(c, (o, full[unit]))
    for _ in range(8):
        pool = [leaf] * 150
        while len(pool) > 1:
            u, v = pool.pop(rng.randrange(len(pool))), pool.pop(rng.randrange(len(pool)))
            w = combine(u, v); record(w, (u, v)); pool.append(w)
    print("moments: M_1/L^0.47 <= %.3f; recursion with factor 4 violated %d times" % (worst[1], bad))
    print("  (M_r/((r!)^2 L^(0.47r)))^(1/(r-1)) for r = 2, 4, 8, 16, 24:", " ".join("%.3f" % worst[r] for r in (2, 4, 8, 16, 24)))


def run_types(blocks, z):
    """type -> normalised sum z^{K(*,*)} for a chain of common blocks"""
    R = Ring(z, True)
    st = {((A, 0), (B, 0), (N, 0)): 1.0 + 0j}
    for d in blocks:
        new = {}
        for s, w in st.items():
            for (m, _), (g, _, _) in R.block(d).items():
                t = [JOIN[u][m] for u, _ in s]
                c0 = t[2][1]
                key = tuple((t[i][0], s[i][1] + t[i][1] - c0) for i in range(3))
                new[key] = new.get(key, 0) + w * g * z ** c0
        st = new
    out = {}
    for s, w in st.items():
        # K(p,q) - K(*,*): message m_p at the right end against q
        f = tuple(c + JOIN[m][q][1] for m, c in s for q in (A, B, N))
        out[f] = out.get(f, 0) + w
    return out


def part_runs():
    """(2), Landau and the size of the types: worst constants over many chains"""
    rng = random.Random(3)
    c2 = al = lo = 0
    lo = 9; ntypes = set(); values = set()
    for L in (1, 2, 3, 5, 10, 40, 200):
        for rep in range(4):
            bl = [rng.choice((1, 2, 3, 4, 7, 30)) if rep else 1 for _ in range(L)]
            for rho in (1 / 8, .25, .5, .8, 1.0, 1.1):
                g0 = run_types(bl, complex(rho))
                h = 1e-4
                gp, gm = run_types(bl, complex(rho * math.exp(h))), run_types(bl, complex(rho * math.exp(-h)))
                lo = min(lo, sum(v.real for v in g0.values()))
                for k, v in g0.items():
                    ntypes.add(k); values |= set(k)
                    if v.real > 1e-13:
                        al = max(al, abs(gp[k] - gm[k]).real / (2 * h) / math.sqrt(v.real))
                for th in (.02, .1, .3):
                    g = run_types(bl, cmath.rect(rho, th))
                    c2 = max(c2, max((abs(g[k]) - g0[k].real) / th ** 2 for k in g0))
    print("runs: %d types, values %s; (|g(z)|-g(rho))/theta^2 <= %.3f; |g'|/sqrt(g) <= %.3f; sum of g >= %.3f"
          % (len(ntypes), sorted(values), c2, al, lo))


def part_scale():
    """Lemma 1 to 3: |E_z W|/b on the scale 1/sqrt(b), Var_rho W / b, R/b, growth of R"""
    rng = random.Random(4)
    print("scale: r sites, gap, block sizes: max|E_zW|/r (theta <= 1/sqrt r), max Var/r, R/r range, max|R(z)|/R(rho)")
    for name, ds in (("1", lambda: 1), ("1-3", lambda: rng.choice((1, 2, 3))), ("1-60", lambda: rng.choice((1, 2, 5, 20, 60)))):
        for gap in (0, 3, 12):
            for r in (10, 40, 160):
                sys.setrecursionlimit(10000)
                p = rplan(rng, r, gap, ds)
                e = v = gr = 0; lo, hi = 9, 0
                for rho in (.25, .5, .8, .97, 1.0):
                    def EW(z):
                        R = Ring(z, True)
                        s = total(R, law(R, p), R.block(1))
                        return s[1] / s[0], s[2] / s[0]
                    zz = rho if rho < 1 else 1 - 1e-5
                    m, q = EW(complex(zz))
                    R0 = m.real / (1 - zz)
                    lo, hi = min(lo, R0 / r), max(hi, R0 / r)
                    v = max(v, (q - m * m).real / r)
                    for f in (.25, .5, 1):
                        z = cmath.rect(rho, f / math.sqrt(r))
                        x = EW(z)[0]
                        e = max(e, abs(x) / r)
                        gr = max(gr, abs(x / (1 - z)) / R0)
                print("  %-5s gap %2d r %3d: %.3f  %.3f  %.4f..%.4f  %.3f" % (name, gap, r, e, v, lo, hi, gr))


def walsh(f):
    f = f.copy(); h = 1
    while h < len(f):
        f = f.reshape(-1, 2, h)
        f = np.stack((f[:, 0] + f[:, 1], f[:, 0] - f[:, 1]), 1).reshape(-1)
        h *= 2
    return f


def flip_tools(n):
    idx = np.arange(1 << n)
    pop = np.array([bin(i).count('1') for i in range(1 << n)])
    sgn = [1 - 2 * ((idx >> i) & 1) for i in range(n)]
    D = lambda g, i: (g[idx & ~(1 << i)] - g[idx | (1 << i)]) / 2
    def tilde(g):
        c = walsh(g) / len(g); c[1:] /= pop[1:]; c[0] = 0
        return walsh(c)
    return sgn, D, tilde


def caterpillar_pair(L, gl=3, gr=3):
    """site of gl+... at both ends, common chain of L leaves in between (single leaves)"""
    n = gl + L + gr
    o = list(range(n))
    s = o[:]
    s[1], s[2] = s[2], s[1]                    # swap next to the left cherry
    s[n - 3], s[n - 2] = s[n - 2], s[n - 3]
    def cat(o):
        t = o[0]
        for i in o[1:]:
            t = (t, i)
        return t
    return n, cat(o), cat(s)


def part_lemma4():
    """Lemma 4: E|Y - A2| must not grow with the length of the runs; constants in (4)"""
    print("lemma4: two sites, common chain of L leaves: L, A1, E|Y-A2|, sd(Y)")
    for L in (2, 4, 6, 8, 10, 12):
        n, T, S = caterpillar_pair(L)
        t, s = lengths(T, n).astype(float), lengths(S, n).astype(float)
        sgn, D, tilde = flip_tools(n)
        mT = [-2 * D(t, i) for i in range(n)]
        ind = [(sgn[i] == mT[i]) * sgn[i] for i in range(n)]
        U = lambda g: sum(ind[i] * D(tilde(g), i) for i in range(n))
        X = U(s - t); Y = U(X)
        assert abs(X.mean() - ((s - t) ** 2).mean() / 2) < 1e-9
        print("  L=%2d  %.4f  %.4f  %.4f" % (L, X.mean(), abs(Y - Y.mean()).mean(), Y.std()))
    n, T, S = caterpillar_pair(7)
    t, s = lengths(T, n).astype(float), lengths(S, n).astype(float)
    sgn, D, tilde = flip_tools(n)
    mT, mS = [-2 * D(t, i) for i in range(n)], [-2 * D(s, i) for i in range(n)]
    I = np.array([[1. if i == j else max(abs(D(mT[i], j)).mean(), 0) for j in range(n)] for i in range(n)]) \
        + np.array([[1. if i == j else abs(D(mS[i], j)).mean() for j in range(n)] for i in range(n)])
    eta = [.75 ** min(max(i - 3, 0), max(n - 4 - i, 0)) if 3 <= i <= n - 4 else 1 for i in range(n)]
    ca = max((mT[i] != mS[i]).mean() / eta[i] for i in range(n))
    c1 = c2 = c3 = 0
    for i in range(n):
        ind = (sgn[i] == mT[i]) * sgn[i]
        # int_0^1 T_r f dr: divide Walsh coefficients by |A|+1; f = m^T - m^S does not depend on x_i
        smooth = lambda f: walsh(walsh(f) / len(f) / (1 + pops))
        pops = np.array([bin(k).count('1') for k in range(1 << n)])
        xi = ind * smooth(mT[i] - mS[i]) / 2
        for j in range(n):
            Dx = D(xi, j)
            c1 = max(c1, abs(Dx).mean() / min(eta[i], I[i, j]))
            Yij = (sgn[j] == mT[j]) * sgn[j] * smooth(Dx)
            c2 = max(c2, abs(Yij).mean() / min(eta[i], I[i, j]))
            for l in range(n):
                c3 = max(c3, abs(D(Yij, l)).mean() / (min(eta[i], I[j, l]) + min(eta[i], I[i, l])))
    print("  n=13, chain of 7: P(m^T != m^S)/eta <= %.3f, E|D_j xi_i| const %.3f, (4): %.3f and %.3f" % (ca, c1, c2, c3))


def part_count():
    """(5): sum_{i,j} q^{h_i} I_ij^0.95 / b for trees with long runs; b >= number of non-run blocks"""
    rng = random.Random(6)
    beta = lambda d: 2 / 3 + (-1) ** d / (3 * 2. ** min(d, 60))
    print("count: sum/m for m base leaves (b of order m) and runs of L single leaves")
    for q in (.75 ** .5, .75 ** .04):
        for m in (8, 32, 128):
            row = []
            for L in (0, 40, 640, 5120):
                # post-order pass: G, F with weights; pairs counted at the lowest common ancestor.
                # The factor beta at that ancestor is <= 1 and is included exactly.
                n = m + (2 * m - 4) * L
                tot = m * 1.0
                def cherry(u, v):
                    nonlocal tot
                    tot += (u[1] * v[2] + u[2] * v[1]) * beta(max(n - u[0] - v[0], 1)) ** .95
                    a, b = beta(v[0]) ** .95, beta(u[0]) ** .95
                    return (u[0] + v[0], a * u[1] + b * v[1], a * u[2] + b * v[2])
                def run(u):
                    nonlocal tot
                    for k in range(L):
                        w = q ** min(k, L - 1 - k)
                        tot += w
                        u = cherry(u, (1, w, 1.0))
                    return u
                pool = [(1, 1.0, 1.0)] * m
                while len(pool) > 1:
                    u = pool.pop(rng.randrange(len(pool))); v = pool.pop(rng.randrange(len(pool)))
                    pool.append(run(cherry(u, v)) if len(pool) > 1 else cherry(u, v))
                row.append("%8.1f" % (tot / m))
            print("  q=%.3f m=%3d L=0,40,640,5120:" % (q, m), " ".join(row))


def part_local():
    """5.1: exact left side against y1 V^(-3/2) exp(-y1^2/2V)/sqrt(2 pi) at the rho with y1 = 0.5 sqrt(n)"""
    rng = random.Random(7)
    print("local: ratio exact/main term for d = n/3 - k about sqrt(n)")
    for gap, name in ((0, "dense sites"), (6, "gap 6")):
        for r in (12, 36, 80) if gap == 0 else (4, 12, 36):
            p = rplan(rng, r, gap, lambda: rng.choice((1, 2)))
            n, P, D, _ = exact(p, 1)
            H = H_of(D)
            k = int(n / 3 - math.sqrt(n))
            y = lambda rho: n * (.5 - .5 / math.sqrt(1 + 8 * rho)) - k + .5 - .5 * math.sqrt(n)
            a, b = .2, 1.
            for _ in range(60):
                c = (a + b) / 2
                a, b = (c, b) if y(c) < 0 else (a, c)
            w = math.sqrt(1 + 8 * a); V = n * (w * w - 1) / (4 * w ** 3); y1 = .5 * math.sqrt(n)
            top = max(H); h = [float(v / top) if v else 0. for v in H]
            hs = sum(v * a ** j for j, v in enumerate(h))
            left = (h[k] * a ** k - h[k - 1] * a ** (k - 1)) / hs
            print("  %-11s r %3d n %4d k %3d rho %.3f: %.3f" % (name, r, n, k, a, left / (y1 * V ** -1.5 * math.exp(-y1 * y1 / 2 / V) / math.sqrt(2 * math.pi))))


def part_wins():
    rng = random.Random(8)
    tot = lose = checked = control = 0; emin = 9
    for _ in range(250):
        g = rng.choice((3, 3, 4, 5))
        p = rplan(rng, rng.randint(1, 8 if g < 5 else 3), rng.choice((0, 0, 1, 2, 5)), rng.choice((lambda: 1, lambda: 2, lambda: rng.choice((1, 2, 3)), lambda: rng.choice((1, 4, 9)))), g)
        n, P, D, _ = exact(p, rng.choice((1, 2, 3)))
        if n < 9:
            continue
        D += [0] * n
        H = H_of(D)
        ks = range(1, (n - 3) // 3 + 1)
        checked += len(ks); tot += 1
        lose += any((D[k] if k < len(D) else 0) <= 0 for k in ks)
        if n % 3 == 2:
            control += D[(n - 2) // 3] <= 0
        emin = min(emin, sum(j * h for j, h in enumerate(H)) / sum(H) - (n - 5) / 3)
    print("wins: control at n = 3k+2: T fails in %d pairs" % control)
    print("wins: %d random pairs with branchings, %d values of k with n >= 3k+3, T fails in %d pairs, smallest e %.3f" % (tot, checked, lose, emin))


def part_sites():
    """(6) of Theorem C with ordinary branchings: errors per site against the gap D"""
    rng = random.Random(9)
    print("sites: 5 sites with branchings, worst of 4 plans: gap, |EW^2 - sum EV_j^2|/r, |E tau^2 W - sum E tau^2 V_j|/r, |e - mean e_j|")
    for gap in (0, 2, 4, 8, 12, 16):
        w = [0, 0, 0]
        for rep in range(4):
            rr = random.Random(100 + rep)
            p = rplan(rr, 5, gap, lambda: rr.choice((1, 2, 3)), 3 + rep % 2)
            r = sites_in(p)
            def data(only):
                n, P, D, W2 = exact(p, 1, only)
                mu = sum(k * v for k, v in enumerate(P)) / 2 ** n
                H = H_of(D)
                assert W2 == 2 * sum(H)
                f = 2.0 ** -n
                q = sum((k - mu) ** 2 * (v / 2 ** n) for k, v in enumerate(D))
                e = sum(j * h for j, h in enumerate(H)) / sum(H) - (n - 5) / 3
                assert abs(e - (17 / 18 - q / (W2 / 2 ** n))) < 1e-3 + 10 * n * n * f
                return W2 / 2 ** n, q, e
            a = data(None)
            b = [data(j) for j in range(r)]
            s2, sq = sum(x[0] for x in b), sum(x[1] for x in b)
            w = [max(w[0], abs(a[0] - s2) / r), max(w[1], abs(a[1] - sq) / r), max(w[2], abs(a[2] - sum(x[0] * x[2] for x in b) / s2))]
        print("  gap %2d: %.6f  %.6f  %.6f" % (gap, *w))


if __name__ == "__main__":
    names = sys.argv[1:] or "law moments runs scale lemma4 count local wins sites".split()
    for x in names:
        t0 = time.time()
        globals()["part_" + x]()
        print("  [%s: %.0f s]" % (x, time.time() - t0), flush=True)
