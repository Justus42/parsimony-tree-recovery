"""Own exact machinery for the review of pull request 102. No code of the pull request is used.

A rooted pair of trees (T-side, S-side) with n leaves is stored by integer moments
    Z[u][v][i][j] = sum over characters with T-message u, S-message v of theta^i W^j,   i <= 2, j <= 1,
with theta = 3 t - n and W = s - t inside the pair. Messages 0, 1 = the two colours, 2 = undecided.
Costs are taken from Sankoff vectors, not from Fitch's rule."""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product, permutations

BIN = ((1,), (1, 1), (1, 2, 1))
VEC = ((0, 1), (1, 0), (0, 0))                      # Sankoff costs (minus their minimum) of the messages
CLASSES = ((0, 0), (0, 1), (0, 2), (2, 0), (2, 2))  # (1,1), (1,-1), (1,0), (0,1), (0,0)


@lru_cache(None)
def meet(p, q):
    """message and cost if two subtrees with messages p, q are joined"""
    a = [min(VEC[p][x] + (x != c) for x in (0, 1)) + min(VEC[q][x] + (x != c) for x in (0, 1)) for c in (0, 1)]
    m = min(a)
    return VEC.index((min(a[0] - m, 1), min(a[1] - m, 1))), m


@lru_cache(None)
def edge(p, q):
    """cost of an edge between messages p and q"""
    return min(VEC[p][x] + VEC[q][y] + (x != y) for x in (0, 1) for y in (0, 1))


def mul(P, Q):
    R = [[0, 0], [0, 0], [0, 0]]
    for i in range(3):
        for a in range(i + 1):
            c = BIN[i][a]
            p0, p1, q0, q1 = P[a][0], P[a][1], Q[i - a][0], Q[i - a][1]
            R[i][0] += c * p0 * q0
            R[i][1] += c * (p0 * q1 + p1 * q0)
    return R


def shift(P, ct, cs):
    h, w = 3 * ct, cs - ct
    return mul(P, [[1, w], [h, h * w], [h * h, h * h * w]])


def add(P, Q):
    for i in range(3):
        for j in range(2):
            P[i][j] += Q[i][j]


def leaf_state():
    one = [[1, 0], [-1, 0], [1, 0]]
    return {(0, 0): one, (1, 1): [r[:] for r in one]}


def run(tree, m):
    if isinstance(tree, int):
        return m[tree], 0
    (a, c), (b, d) = run(tree[0], m), run(tree[1], m)
    r, e = meet(a, b)
    return r, c + d + e


def piece(tt, ts, legs):
    """glue the pairs `legs` (labels 0, 1, ...) below a piece that is tt in T and ts in S"""
    out = {}
    for keys in product(*[list(z) for z in legs]):
        P = legs[0][keys[0]]
        for z, k in zip(legs[1:], keys[1:]):
            P = mul(P, z[k])
        u, ct = run(tt, [k[0] for k in keys])
        v, cs = run(ts, [k[1] for k in keys])
        add(out.setdefault((u, v), [[0, 0], [0, 0], [0, 0]]), shift(P, ct, cs))
    return out


@lru_cache(None)
def _block(d):
    z = leaf_state()
    for _ in range(d - 1):
        z = piece((0, 1), (0, 1), [z, leaf_state()])
    return z


def block(d):
    return _block(d)


def close(A, B):
    """moments of the unrooted pair: A and B joined by an edge"""
    out = [[0, 0], [0, 0], [0, 0]]
    for (u, v), P in A.items():
        for (x, y), Q in B.items():
            add(out, shift(mul(P, Q), edge(u, x), edge(v, y)))
    return out


def F(M, n, delta=Fr(1, 100)):
    """-1/2 E theta^2 W - (7/6 - delta) E theta W with theta = t - n/3"""
    return -(Fr(M[2][1]) / 18 + (Fr(7, 6) - delta) * Fr(M[1][1]) / 3) / 2**n


def excess(M, n):
    """e = H'(1)/H(1) - (n-5)/3 from H(1) = -sum theta W and 2 H'(1) = -sum t(t-1) W"""
    h = -Fr(M[1][1], 3)
    return F(M, n, Fr(0)) * 2**n / h


def vec(Z, n):
    """(p_c, A_c), c = 0..4, times 1: A with theta = 3 t - n"""
    p, A = [], []
    for u, v in CLASSES:
        keys = {(u, v), (u if u == 2 else 1 - u, v if v == 2 else 1 - v)}
        p.append(Fr(sum(Z[k][0][0] for k in keys if k in Z), 2**n))
        A.append(Fr(sum(Z[k][1][0] for k in keys if k in Z), 2**n))
    return p + A


def unit(c, i):
    """virtual arm: class c with weight 1, moment i of theta, no W inside"""
    u, v = CLASSES[c]
    keys = {(u, v), (u if u == 2 else 1 - u, v if v == 2 else 1 - v)}
    P = [[0, 0], [0, 0], [0, 0]]
    P[i][0] = Fr(1, len(keys))
    return {k: P for k in keys}


# --- reduced coordinates y = (x1..x5, eps, n eps, 1), eps = (-1/2)^n ------------------------------------
def lift():
    """(p, A) = L y; K, M, Th are fitted from n = 1..4 and tested up to n = 30"""
    def data(n):
        w = vec(block(n), n)
        return w[0], w[5], w[5] + w[9]                    # P(u != 0), E[theta; u != 0], E theta
    fits = []
    for q in range(3):
        rows = [[Fr(-1, 2)**n, n * Fr(-1, 2)**n, Fr(1), data(n)[q]] for n in (1, 2, 3)]
        for c in range(3):
            p = next(r for r in range(c, 3) if rows[r][c] != 0)
            rows[c], rows[p] = rows[p], rows[c]
            rows[c] = [x / rows[c][c] for x in rows[c]]
            for r in range(3):
                if r != c:
                    rows[r] = [x - rows[r][c] * y for x, y in zip(rows[r], rows[c])]
        fits.append([rows[i][3] for i in range(3)])
        for n in range(1, 31):
            e = Fr(-1, 2)**n
            assert fits[q][0] * e + fits[q][1] * n * e + fits[q][2] == data(n)[q]
    M, K, Th = [[Fr(0)] * 5 + f for f in fits]
    x = [[Fr(int(i == j)) for j in range(8)] for i in range(5)]
    comb = lambda *t: [sum(c * v[j] for c, v in t) for j in range(8)]
    one = [Fr(0)] * 7 + [Fr(1)]
    return [comb((1, M), (-1, x[0]), (-1, x[1])), x[0], x[1], x[1], comb((1, one), (-1, M), (-1, x[1])),
            comb((1, K), (-1, x[2]), (-1, x[3])), x[2], x[3], x[4], comb((1, Th), (-1, K), (-1, x[4]))]


PICK = (1, 2, 6, 7, 8)


def ycoord(Z, n):
    w = vec(Z, n)
    e = Fr(-1, 2)**n
    return [w[i] for i in PICK] + [e, n * e, Fr(1)]


SWAPS = [((0, 1), 2), ((0, 2), 1), (0, (1, 2))]       # port 0, blocks 1 and 2


def rooted(labels):
    """all rooted binary trees, by inserting the last label into every edge"""
    if len(labels) == 1:
        return [labels[0]]

    def ins(t, x):
        yield (t, x)
        if not isinstance(t, int):
            for a in ins(t[0], x):
                yield (a, t[1])
            for b in ins(t[1], x):
                yield (t[0], b)
    return [r for t in rooted(labels[:-1]) for r in ins(t, labels[-1])]


def links(w):
    """all links (T-tree, S-tree, sizes) with w blocks, including T-tree = S-tree"""
    tr = rooted(list(range(w + 1)))
    return [(a, b, s) for a in tr for b in tr for s in product((1, 2, 3), repeat=w)]


def link_forms(tt, ts, sizes, L):
    """exact rows in y: x_new (5 x 8) and f_d (d = 1..5), also tests that second moments cancel"""
    bl = [block(d) for d in sizes]
    m = sum(sizes)
    cols, fs = [], []
    for i in range(3):
        for c in range(5):
            out = piece(tt, ts, [unit(c, i)] + bl)
            base = piece(tt, tt, [unit(c, i)] + bl)
            # f: rebuilt minus unbuilt, where the arm itself is already rebuilt in both
            f = []
            for d in range(1, 6):
                X, Y = close(out, block(d)), close(base, block(d))
                f.append(F([[X[k][j] - Y[k][j] for j in range(2)] for k in range(3)], m + d))
            if i == 2:
                assert not any(f)
            else:
                cols.append(vec(out, m))
                fs.append(f)
    # cols[k] = image of unit k (k = c + 5 i)
    mp = [[sum(cols[k][r] * L[k][j] for k in range(10)) for j in range(8)] for r in PICK]
    g = [[sum(fs[k][d] * L[k][j] for k in range(10)) for j in range(8)] for d in range(5)]
    return mp, g
