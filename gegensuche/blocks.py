"""Exact comparison of tree pairs that share m pendant subtrees ("blocks").

If T and T' arise from trees t, t' on m leaves by replacing leaf i with the same
rooted subtree of size n_i, then the excess
    E_k = sum_{f in A_k(T)} l(f,T') - l(f,T)
depends only on (t, t', n_1..n_m, k): the number of characters on a rooted
binary subtree with given Fitch set and change number depends on its size only.
Every pair (T, T') has this form with m = n; small m reaches large n.

Fitch sets are coded 1 = {0}, 2 = {1}, 3 = {0,1}. All numbers are integers below
2^53 for n <= 45, so float64 arithmetic is exact there.
"""
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
import numpy as np


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def edge_views(t):
    """Every edge of the unrooted tree as (one side, other side)."""
    def walk(down, up):
        yield down, up
        if not isinstance(down, int):
            yield from walk(down[0], (down[1], up))
            yield from walk(down[1], (down[0], up))
    yield from walk(t[0], t[1])
    if not isinstance(t[1], int):
        yield from walk(t[1][0], (t[1][1], t[0]))
        yield from walk(t[1][1], (t[1][0], t[0]))


@lru_cache(None)
def all_trees(m):
    """All (2m-5)!! trees on 0..m-1."""
    if m == 3:
        return (((0, 1), 2),)
    return tuple(((a, m - 1), b) for t in all_trees(m - 1) for a, b in edge_views(t))


def splits(t):
    full = (1 << len(leaves(t))) - 1
    out = set()

    def mask(u):
        s = 1 << u if isinstance(u, int) else mask(u[0]) | mask(u[1])
        c = full & ~s if s & 1 else s
        if bin(c).count("1") > 1 and c != full - 1:
            out.add(c)
        return s
    mask(t)
    return frozenset(out)


def labelled_shape(t, label):
    """Canonical form of the unrooted tree whose leaf i carries label[i]."""
    def canon(u):
        return (0, label[u]) if isinstance(u, int) else (1,) + tuple(sorted((canon(u[0]), canon(u[1]))))
    return min(tuple(sorted((canon(a), canon(b)))) for a, b in edge_views(t))


@lru_cache(None)
def shapes(m):
    seen = {}
    if m == 3:
        return all_trees(3)
    for t in shapes(m - 1):
        for a, b in edge_views(t):
            u = ((a, m - 1), b)
            seen.setdefault(labelled_shape(u, [0] * m), u)
    return tuple(seen.values())


def automorphisms(t):
    """Leaf permutations p with p(t) = t (as unrooted labelled tree), m <= 9."""
    m = len(leaves(t))
    base = splits(t)
    full = (1 << m) - 1
    out = []

    def extend(p):
        i = len(p)
        if i == m:
            q = set()
            for s in base:
                c = sum(1 << p[j] for j in range(m) if s >> j & 1)
                q.add(full & ~c if c & 1 else c)
            if q == base:
                out.append(tuple(p))
            return
        for x in range(m):
            if x not in p and all(dist[i][j] == dist[x][p[j]] for j in range(i)):
                extend(p + [x])
    dist = [[0 if i == j else sum((s >> i ^ s >> j) & 1 for s in base) for j in range(m)] for i in range(m)]
    extend([])
    return out


# ---- state counts of a block ------------------------------------------------

def _mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _add(*ps):
    n = max(map(len, ps))
    return [sum(p[i] for p in ps if i < len(p)) for i in range(n)]


@lru_cache(None)
def block(size):
    """(U, B): U[j] = characters with Fitch set {0} and j changes (same for {1}),
    B[j] = with Fitch set {0,1}."""
    if size == 1:
        return [1], [0]
    U, B = block(size - 1)
    # join with a single leaf (U = 1, B = 0)
    return _add(U, B), _add([0], [0] + [2 * u for u in U])


# ---- block states -----------------------------------------------------------

@lru_cache(None)
def states(m):
    """Fitch-set vectors up to swapping 0 and 1, without the all-{0,1} one."""
    s = np.array(np.meshgrid(*[[1, 2, 3]] * m, indexing="ij"), dtype=np.uint8).reshape(m, -1)
    pure = s != 3
    first = np.argmax(pure, axis=0)
    keep = pure.any(axis=0) & (s[first, np.arange(s.shape[1])] == 1)
    return s[:, keep]


def change_counts(t, s):
    """Changes on tree t for every column of the Fitch-set matrix s."""
    c = np.zeros(s.shape[1], np.uint8)

    def visit(u):
        if isinstance(u, int):
            return s[u]
        a, b = visit(u[0]), visit(u[1])
        i = a & b
        e = i == 0
        np.add(c, e, out=c, casting="unsafe")
        return i | (e * np.uint8(3))
    visit(t)
    return c


def weights(t, sizes, k):
    """w[state, problem] = number of characters in A_k(T) with that block state.
    sizes: array (problems, m); k: array (problems,)."""
    m = sizes.shape[1]
    s = states(m)
    l = change_counts(t, s).astype(int)
    K = int(k.max())
    N = int(sizes.max())
    U = np.zeros((N + 1, K + 1))
    B = np.zeros((N + 1, K + 1))
    for z in range(1, N + 1):
        u, b = block(z)
        U[z, :len(u[:K + 1])] = u[:K + 1]
        B[z, :len(b[:K + 1])] = b[:K + 1]
    P = sizes.shape[0]
    poly = np.zeros((1, P, K + 1))
    poly[0, :, 0] = 1
    for i in range(m):
        parts = []
        for F in (U, B):
            f = F[sizes[:, i]]
            q = np.zeros_like(poly)
            for j in range(K + 1):
                if f[:, j].any():
                    q[:, :, j:] += poly[:, :, :K + 1 - j] * f[None, :, j, None]
            parts.append(q)
        poly = np.concatenate(parts)             # bit i set = block i in state {0,1}
    mixed = ((s == 3) * (1 << np.arange(m))[:, None]).sum(axis=0)
    w = np.zeros((s.shape[1], P))
    pidx = np.arange(P)
    for lv in range(int(l.max()) + 1):
        sel = np.nonzero(l == lv)[0]
        e = k - lv
        ok = e >= 0
        w[np.ix_(sel, pidx[ok])] = poly[mixed[sel][:, None], pidx[ok][None, :], e[ok][None, :]]
    return w, l


# ---- neighbour trees ----------------------------------------------------------

@lru_cache(None)
def P(m):
    return tuple(comb(m - j - 1, j) * 2**j for j in range((m - 1) // 2 + 1))


@lru_cache(None)
def nni(a, b, c, d, k):
    """Excess of either NNI neighbour at an inner edge ab|cd (formula in ZIEL.md)."""
    q = _mul(_mul(P(a), P(b)), _mul(P(c), P(d)))
    g = lambda i: q[i] if 0 <= i < len(q) else 0
    return 2 * (g(k - 1) - g(k - 2))


INF = 1 << 200


@lru_cache(None)
def inner_nni(size, c, d, k):
    """Largest possible value, over all shapes of a block, of the smallest NNI
    excess at the edges inside the block and at its root edge; c, d are the
    sizes of the two parts beyond the root edge."""
    if size == 1:
        return INF, None
    best = (-INF, None)
    for a in range(1, size // 2 + 1):
        b = size - a
        x, xa = inner_nni(a, b, c + d, k)
        y, yb = inner_nni(b, a, c + d, k)
        v = min(nni(a, b, c, d, k), x, y)
        if v > best[0]:
            best = (v, (xa, yb))
    return best


def own_nni(t, sizes, k):
    """Largest possible best-NNI excess among all T of this block pattern:
    (value, list of block shapes)."""
    parts = [None] * len(sizes)
    val = INF
    size = lambda u: sum(sizes[x] for x in leaves(u))
    for a, b in edge_views(t):
        # a is a clade seen from this edge; b is the rest
        for x, y in ((a, b), (b, a)):
            if isinstance(x, int):
                c, d = size(y[0]), size(y[1])
                v, sh = inner_nni(sizes[x], c, d, k)
                parts[x] = sh
                val = min(val, v)
        if not isinstance(a, int) and not isinstance(b, int):
            val = min(val, nni(size(a[0]), size(a[1]), size(b[0]), size(b[1]), k))
    return val, parts


def expand(t, sizes, parts):
    """The real trees behind a block pattern, as a function u -> nested tuple."""
    names = []
    c = 0
    for z in sizes:
        names.append(list(range(c, c + z)))
        c += z

    def fill(sh, nm):
        if sh is None:
            return nm.pop()
        return fill(sh[0], nm), fill(sh[1], nm)
    filled = [fill(parts[i], list(names[i])) for i in range(len(sizes))]

    def build(u):
        return filled[u] if isinstance(u, int) else (build(u[0]), build(u[1]))
    return build(t)


def compositions(n, m):
    c = np.array(list(combinations(range(1, n), m - 1)), dtype=np.int64).reshape(-1, m - 1)
    return np.diff(np.concatenate([np.zeros((len(c), 1), int), c, np.full((len(c), 1), n)], axis=1), axis=1)


def size_vectors(t, n):
    """Size vectors with sum n, one per orbit of the automorphism group of t."""
    m = len(leaves(t))
    c = compositions(n, m)
    if len(c) == 0:
        return c
    key = lambda x: x @ (np.int64(n + 1) ** np.arange(m, dtype=np.int64))
    own = key(c)
    keep = np.ones(len(c), bool)
    for p in automorphisms(t):
        keep &= own <= key(c[:, list(p)])
    return c[keep]
