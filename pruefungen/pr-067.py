"""Independent checks for the review of pull request 67 (grosse-k-aus-m/BEWEIS.md).  Shares no code with that pull request.
Evidence, not proof.   python3 pr-067.py   (numpy only, under a minute)"""
import math
import random
from collections import defaultdict
from itertools import product

import numpy as np

A, B, O = 0, 1, 2  # messages a, b, *
JOIN = [[A, O, A], [O, B, B], [A, B, O]]
COST = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]


def lam(z):
    return (1 + np.sqrt(1 + 8 * z)) / 2


def XY(m, z, scale):
    """X_m, Y_m at the points z, divided by scale^m"""
    x0, x1 = 0 * z, 0 * z + 1 / scale  # X_{m-1} / scale^m and X_m / scale^m, starting with m = 1
    for _ in range(m - 1):
        x0, x1 = x1 / scale, (x1 + 2 * z * x0) / scale
    return x1, 2 * z * x0


# ---- pairs of trees: a few single blocks, plus one long chain ("run") that sits in both trees
def rand_tree(items, rng):
    items = list(items)
    while len(items) > 1:
        i, j = rng.sample(range(len(items)), 2)
        x, y = items[i], items[j]
        items = [v for t, v in enumerate(items) if t not in (i, j)] + [(x, y)]
    return items[0]


def rand_with_run(s, rng):
    """rooted at block 0: ('run', reversed?, subtree beyond the run) sits somewhere in the tree"""
    rest = list(range(1, s))
    rng.shuffle(rest)
    cut = rng.randrange(1, s - 1)
    below = ("run", rng.random() < .5, rand_tree(rest[:cut], rng))
    return rand_tree(rest[cut:] + [below], rng)


def evaluate(t, msg, table):
    """message and cost of rooted tree t; table[p][q] = K(p,q) - K(*,*)"""
    if isinstance(t, int):
        return msg[t], 0
    if t[0] == "run":
        m, c = evaluate(t[2], msg, table)
        K = [[table[q][p] for q in range(3)] for p in range(3)] if t[1] else table
        base = K[m][O]
        out = A if K[m][B] > base else B if K[m][A] > base else O
        return out, c + base
    (m, c), (r, d) = evaluate(t[0], msg, table), evaluate(t[1], msg, table)
    return JOIN[m][r], c + d + COST[m][r]


def cost(t, msg, table):
    m, c = evaluate(t, msg, table)
    return c + COST[m][msg[0]]


def run_types(sizes, z, scale):
    """dict type -> sum of z^K(*,*) over all colourings of the run of that type, divided by scale^M"""
    start = ((A, 0), (B, 0), (O, 0))
    cur = {start: 0 * z + 1}
    w = {m: XY(m, z, scale) for m in set(sizes)}
    for m in sizes:
        x, y = w[m]
        new = defaultdict(lambda: 0 * z)
        for st, v in cur.items():
            for r in (A, B, O):
                b = COST[st[O][0]][r]
                key = tuple((JOIN[p][r], c + COST[p][r] - b) for p, c in st)
                new[key] = new[key] + v * (y if r == O else x) * (z if b else 1)
        cur = new
    out = defaultdict(lambda: 0 * z)
    for st, v in cur.items():
        tab = tuple(tuple(c + COST[m][q] for q in range(3)) for m, c in st)
        out[tab] = out[tab] + v
    return out


def delta(T, S, s, sizes, run, z, scale):
    """sum_x z^t W, divided by scale^n"""
    tot = 0 * z
    w = [XY(m, z, scale) for m in sizes]
    pw = [z ** e for e in range(2 * s + 6)]
    types = run_types(run, z, scale)
    big = 0
    for msg in product(range(3), repeat=s):
        g = 1
        for i, r in enumerate(msg):
            g = g * w[i][r == O]
        for tab, v in types.items():
            e, f = cost(T, msg, tab), cost(S, msg, tab)
            big = max(big, abs(f - e))
            if e != f:
                tot = tot + (f - e) * pw[e] * g * v
    return tot, max(np.abs(v).max() for v in types.values()), big


def P(n, z, scale):
    x, y = XY(n, z, scale)
    return 2 * x + y


# ---- brute force over all characters
def expand(t, sizes, run, off, rng_shape):
    if isinstance(t, int):
        return rng_shape[t]
    if t[0] == "run":
        cur = expand(t[2], sizes, run, off, rng_shape)
        blocks = rng_shape["run"][::-1] if t[1] else rng_shape["run"]
        for b in blocks:
            cur = (cur, b)
        return cur
    return (expand(t[0], sizes, run, off, rng_shape), expand(t[1], sizes, run, off, rng_shape))


def fitch(t, bits):
    if isinstance(t, tuple):
        (m, c), (r, d) = fitch(t[0], bits), fitch(t[1], bits)
        i = m & r
        return np.where(i, i, m | r), c + d + (i == 0)
    return bits[t], 0


def shapes(sizes, run, rng):
    sh, off = {}, 0
    for i, m in enumerate(sizes):
        sh[i] = rand_tree(range(off, off + m), rng)
        off += m
    sh["run"] = []
    for m in run:
        sh["run"].append(rand_tree(range(off, off + m), rng))
        off += m
    return sh, off


def ts(T, S, n):
    x = np.arange(2 ** n)
    bits = [1 + (x >> i & 1) for i in range(n)]
    return fitch(T, bits)[1], fitch(S, bits)[1]


def distinct(T, S, s):
    """do T and S differ (some character of block messages or run type gives another cost)?"""
    z = np.array([.7])
    return abs(delta(T, S, s, [1] * s, [1] * 7, z, 1.)[0][0]) > 1e-9


def check_brute(rng):
    done = 0
    while done < 40:
        s = rng.choice([4, 5])
        T, S = rand_with_run(s, rng), rand_with_run(s, rng)
        sizes, run = [rng.choice([1, 1, 2, 3]) for _ in range(s)], [rng.choice([1, 1, 2, 4]) for _ in range(rng.randrange(1, 6))]
        n = sum(sizes) + sum(run)
        if n > 14:
            continue
        sh, _ = shapes(sizes, run, rng)
        t, u = ts((expand(T, sizes, run, 0, sh), sh[0]), (expand(S, sizes, run, 0, sh), sh[0]), n)
        z = np.array([.3 + .1j, 1 + .15j, .8])
        for w in z:
            zz = np.array([w])
            d, _, _ = delta(T, S, s, sizes, run, zz, 1.)
            direct = (w ** t * (u - t)).sum()
            assert abs(d[0] - direct) < 1e-8 * (1 + abs(direct))
            d, _, _ = delta(T, S, s, sizes, run, zz, lam(zz))
            assert abs(d[0] * lam(w) ** n - direct) < 1e-8 * (1 + abs(direct))
            assert abs(P(n, zz, 1.)[0] - (w ** t).sum()) < 1e-8 * abs((w ** t).sum())
        done += 1
    print("A  W depends only on the types, block/run formula = direct count over all 2^n characters: 40 pairs, n <= 14")


def check_strip(rng):
    """Satz 2 / Lemma 2: |E_z W| stays bounded when the common run gets longer"""
    pairs = []
    while len(pairs) < 12:
        s = rng.choice([4, 5, 6])
        T, S = rand_with_run(s, rng), rand_with_run(s, rng)
        if distinct(T, S, s):
            pairs.append((s, T, S))
    ang = np.exp(1j * np.linspace(0, math.pi, 9))
    z = np.concatenate([c + r * ang for c in (.25, .5, .75, 1.) for r in (.05, .1)])
    for L in (10, 40, 160, 640):
        ez = ty = low = 0
        low = 9
        for s, T, S in pairs:
            sizes = [rng.choice([1, 2, 5]) for _ in range(s)]
            run = [rng.choice([1, 1, 2, 3, 9]) for _ in range(L)]
            n = sum(sizes) + sum(run)
            d, tt, big = delta(T, S, s, sizes, run, z, lam(z))
            ez, ty = max(ez, (abs(d / P(n, z, lam(z))) / s).max()), max(ty, tt)
            r = np.array([.25, .5, .75, .95, .999]) + 0j
            R = (delta(T, S, s, sizes, run, r, lam(r))[0] / P(n, r, lam(r)) / (1 - r)).real
            low = min(low, R.min() / s)
        print("B  run of %3d blocks, distance <= 0.1 from I: max |E_z W|/s = %.3f, max type sum = %.3f; min R(rho)/s on I = %.4f"
              % (L, ez, ty, low))


def coefficients(T, S, s, sizes, run, rho, N):
    """h_j rho^j / H(rho) by a discrete Fourier transform on |z| = rho"""
    z = rho * np.exp(2j * math.pi * np.arange(N) / N)
    l = float(lam(rho))
    d, _, _ = delta(T, S, s, sizes, run, z, l)
    c = np.fft.fft(d).real / N          # Delta_j rho^j
    h = np.zeros(N)
    acc = 0.
    for j in range(N):                  # h_j = h_{j-1} + Delta_j
        acc = acc * rho + c[j]
        h[j] = acc
    return h / h.sum()


def check_local(rng):
    """formula (8), the sign at n = 3k+3, and decay of |H| on the circle (Lemma 3)"""
    w = lambda r: math.sqrt(1 + 8 * r)
    v2 = lambda r: (w(r) ** 2 - 1) / (4 * w(r) ** 3)
    q = lambda r: (3 - w(r) ** 2) / (4 * w(r) ** 2)
    pairs = []
    while len(pairs) < 6:
        T, S = rand_with_run(4, rng), rand_with_run(4, rng)
        if distinct(T, S, 4):
            pairs.append((T, S))
    for n in (60, 240, 960):
        err, gap, cc, wins = {1.: 0, .6: 0}, 9, 9, 0
        for T, S in pairs:
            sizes = [2] * 4
            run = []
            while sum(run) < n - 8:
                run.append(min(n - 8 - sum(run), rng.choice([1, 2, 3])))
            for rho in err:
                h = coefficients(T, S, 4, sizes, run, rho, 1024 if n > 500 else 512)
                j = np.arange(len(h))
                m = (h * j).sum()
                V = (h * (j - m) ** 2).sum()
                for k in range(int(m) - 1, int(m) + 3):
                    left = (h[k] - h[k - 1]) * math.sqrt(2 * math.pi) * V ** 1.5
                    err[rho] = max(err[rho], abs(left - (m - k + .5 - q(rho))))
                if rho == 1.:
                    gap = min(gap, m - (n - 5) / 3)
                    k = (n - 3) // 3
                    wins += h[k] > h[k - 1]
                f = abs(np.fft.fft(h))
                th = 2 * math.pi * np.arange(len(h)) / len(h)
                use = (th > .1) & (th <= math.pi)
                cc = min(cc, (-np.log(np.maximum(f[use], 1e-11)) / (n * th[use] ** 2))[f[use] > 1e-11].min(initial=9))
        print("C  n = %4d: error in (8) at rho = 1: %.3f, at 0.6: %.3f; min H'/H - (n-5)/3 = %.3f; T wins at n = 3k+3 in %d of %d; "
              "decay constant >= %.4f" % (n, err[1.], err[.6], gap, wins, len(pairs), cc))


def check_nni():
    """neighbour trees: H = 2 z X_{n1} X_{n2} X_{n3} X_{n4}, exact integers; sharp test of the constant -1/6 and of (9)"""
    def X(m):
        return [math.comb(m - 1 - j, j) * 2 ** j for j in range((m - 1) // 2 + 1)]

    def mul(p, r):
        out = [0] * (len(p) + len(r) - 1)
        for i, v in enumerate(p):
            for j, u in enumerate(r):
                out[i + j] += v * u
        return out
    rows = []
    for sizes in ((2, 2, 2), (1, 2, 2), (1, 1, 1), (2, 2, 4)):
        for n in (600, 601, 602, 2400, 2401, 2402):
            h = [0] + X(n - sum(sizes))
            for s in sizes:
                h = mul(h, X(s))
            H = sum(h)
            m = sum(j * v for j, v in enumerate(h))
            mean = m / H
            var = sum(j * j * v for j, v in enumerate(h)) / H - mean ** 2
            worst = 0
            for k in range(int(mean) - 1, int(mean) + 3):
                y = mean - k + .5 + 1 / 6
                worst = max(worst, abs((h[k] - h[k - 1]) / H * math.sqrt(2 * math.pi) * var ** 1.5 - y))
                assert abs(y) < .02 or (h[k] > h[k - 1]) == (y > 0)
            k3 = (n - 3) // 3
            assert h[k3] > h[k3 - 1]
            rows.append((n, worst, mean - (n - 5) / 3))
            if sizes == (2, 2, 2) and n % 3 == 2:
                k = (n - 2) // 3
                assert h[k] < h[k - 1]                                  # just outside the conjectured range T loses
    print("D  neighbour trees, n up to 2402, exact: sign of h_k - h_{k-1} = sign of mean - k + 2/3; largest error in (8) for n ~ 600: %.3f, n ~ 2400: %.3f; "
          "smallest H'/H - (n-5)/3 = %.4f (2/9 = %.4f)" % (max(r[1] for r in rows if r[0] < 700), max(r[1] for r in rows if r[0] > 700), min(r[2] for r in rows), 2 / 9))


def check_random_small(rng):
    """arbitrary pairs of trees (all blocks different): Lemma H, identity (5), R > 0, decay of |H|"""
    low, cc = 9, 9
    G = lambda w, z: sum((w - 1 - i) * z ** i for i in range(w - 1)) if w >= 0 else sum((i + 1) * z ** (w + i) for i in range(-w))
    for _ in range(40):
        n = rng.randrange(8, 16)
        t, s = ts(rand_tree(range(n), rng), rand_tree(range(n), rng), n)
        if (t == s).all():
            continue
        W = s - t
        d = np.bincount(t, W, n + 1)
        h = np.cumsum(d)
        assert h.min() >= 0 and abs(h[-1]) < 1e-9
        for z in (.4 + .2j, 1.05 + .1j):
            five = sum(z ** int(a) * G(int(b), z) * c for (a, b), c in
                       zip(*(lambda u, c: (u, c))(*np.unique(np.stack([t, W], 1), axis=0, return_counts=True))))
            assert abs(five - np.polyval(h[::-1], z)) < 1e-6 * abs(five)
        for rho in (.25, .6, 1.):
            Hr, Pn = np.polyval(h[::-1], rho), (rho ** t).sum()
            low = min(low, Hr / Pn / n)
            th = np.linspace(.1, math.pi, 60)
            v = abs(np.polyval(h[::-1], rho * np.exp(1j * th))) / Hr
            cc = min(cc, (-np.log(np.maximum(v, 1e-300)) / (n * th ** 2)).min())
    print("E  random pairs, 8 <= n <= 15, all characters: Lemma H and (5) hold; min R(rho)/n = %.4f; decay constant >= %.4f" % (low, cc))


def check_sites(rng):
    """Lemma 3 of stichproben and the places used in Lemma 3 here: N_j all a => recolouring j raises t and s by exactly 1"""
    def forced(t):
        if not isinstance(t, tuple):
            return {t}, 0
        (f, h), (g, i) = forced(t[0]), forced(t[1])
        if h and i:
            return f | g, h + i
        if not h and not i:
            return f | g, 1
        (f, d), hd = ((f, t[1]), i) if not h else ((g, t[0]), h)
        for a in (0, 1):
            if not isinstance(d[a], tuple):
                return f | {d[a]}, hd
        return f | forced(d)[0], hd

    def reroot(t, j):
        """the two directions at the node of leaf j"""
        def go(t, up):
            if t == j:
                return up
            if isinstance(t, tuple):
                for a in (0, 1):
                    r = go(t[a], t[1 - a] if up is None else (up, t[1 - a]))
                    if r is not None:
                        return r
        return go(t, None)
    count = 0
    for _ in range(60):
        n = rng.randrange(20, 120)
        T, S = rand_tree(range(n), rng), rand_tree(range(n), rng)
        j = rng.randrange(n)
        N = set()
        for t in (T, S):
            d = reroot(t, j)
            for part in d:
                f, h = forced(part)
                assert len(f) <= max(1, 3 * h - 1)
                N |= f
        assert j not in N
        col = np.random.default_rng(rng.randrange(10 ** 9)).integers(1, 3, size=(n, 300))
        for i in N:
            col[i] = 1
        col[j] = 1
        a, b = fitch(T, col)[1], fitch(S, col)[1]
        col[j] = 2
        assert (fitch(T, col)[1] == a + 1).all() and (fitch(S, col)[1] == b + 1).all()
        count += 1
    print("F  forcing sets: at most 3h-1 leaves per direction; recolouring j raises t and s by 1 in %d pairs, 300 colourings each" % count)


def check_constants():
    f = lambda u: math.log(float(lam(math.exp(u))))
    e = 1e-2
    d1 = (f(e) - f(-e)) / (2 * e)
    d2 = (f(e) - 2 * f(0) + f(-e)) / e ** 2
    d3 = (f(2 * e) - 2 * f(e) + 2 * f(-e) - f(-2 * e)) / (2 * e ** 3)
    G = lambda w, r: 1 + (sum((w - 1 - i) * r ** i for i in range(w - 1)) if w >= 0 else sum((i + 1) * r ** (w + i) for i in range(-w)))
    ratio = max(max(G(w + s, r) / G(w, r), G(w, r) / G(w + s, r)) for r in (.25, .3, .5, .8, 1.) for w in range(-60, 60) for s in (1, 2))
    print("G  v1, v2, v3 at z = 1: %.5f %.5f %.5f (1/3, 2/27 = .07407, -2/81 = -.02469); 1+G_w changes by a factor <= %.1f when W changes by <= 2"
          % (d1, d2, d3, ratio))


if __name__ == "__main__":
    rng = random.Random(67)
    check_constants()
    check_nni()
    check_sites(rng)
    check_random_small(rng)
    check_brute(rng)
    check_strip(rng)
    check_local(rng)
