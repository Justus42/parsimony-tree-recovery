#!/usr/bin/env python3
"""S-free certificates: T beats EVERY other tree S for k changes, using only facts about s(x) = l(x,S) that hold for all S.

For a fixed tree shape T and k we bound  D(s) = sum over x with t(x)=k of (s(x)-k)  from below over ALL functions s with
  (a) s(x) = s(complement of x), s integer, s(constant) = 0, 1 <= s(x) <= min(#a, #b, n//2) otherwise,
  (b) s submodular on squares: s(+-)+s(-+) >= s(++)+s(--) in any two leaf coordinates, the others fixed,
  (c) s has the same number of characters on every level as t = l(.,T),
  (d) [method "edges" only] for every leaf i and j: as many x with min(s(x), s(x with leaf i flipped)) = j as t has,
  (m) [method "mmi" only] s(AB)+s(AC)+s(AD) >= s(A)+s(B)+s(C)+s(D) for every split of the leaves into 4 parts,
  (e) sum_x t(x)(t(x)-s(x)) >= 2      (true for S != T: the sum is half of sum (s-t)^2, see BERICHT.md).
The step |s(x) - s(x with one leaf flipped)| <= 1, used by "levels", follows from (a) and (b).
Methods, weakest facts first:  mean  = (a),(b),(e) and only the MEAN of s;  levels = (a),(b),(c),(e);
edges = (a)-(e);  mmi = all.
The LP is solved in floating point, its dual is rounded to multiples of 2^-SCALE (as fine as 64-bit integers allow) and weak duality is then evaluated
with integers only.  A printed bound > 0 therefore proves D > 0 (D is an even integer), up to the correctness of this code.

usage: certify.py N K [part of]     all shapes of T with N leaves
       certify.py --control          positive control n=8, k=2, and test of the facts on real tree pairs
"""
import sys, time, random
from math import comb
from fractions import Fraction
import numpy as np, highspy
from scipy.sparse import coo_matrix

U64 = np.uint64
def mix(h):
    h = (h ^ (h >> U64(30))) * U64(0xBF58476D1CE4E5B9); h = (h ^ (h >> U64(27))) * U64(0x94D049BB133111EB)
    return h ^ (h >> U64(31))
SEED = np.array([0x9E3779B97F4A7C15, 0xC2B2AE3D27D4EB4F, 0x165667B19E3779F9], dtype=U64)

def sizes(n):
    """number of characters with j changes on a tree with n >= 2 leaves"""
    return [2] + [2**j * (2*n - 3*j) * comb(n-j-1, j-1) // j for j in range(1, n//2 + 1)]

# ---------- trees as nested pairs, leaves 0..n-1 ----------
def graph(tree):
    g = {}; nxt = [sum(1 for _ in leaves(tree))]
    def f(t):
        if isinstance(t, int): g[t] = []; return t
        a, b = f(t[0]), f(t[1]); v = nxt[0]; nxt[0] += 1
        g[v] = [a, b]; g[a].append(v); g[b].append(v); return v
    a, b = f(tree[0]), f(tree[1]); g[a].append(b); g[b].append(a)
    return g
def leaves(t):
    if isinstance(t, int): yield t
    else: yield from leaves(t[0]); yield from leaves(t[1])
def centre(g):
    left = set(g); deg = {v: len(g[v]) for v in g}
    while len(left) > 2:
        rim = [v for v in left if deg[v] <= 1]
        for v in rim:
            left.discard(v)
            for u in g[v]:
                if u in left: deg[u] -= 1
    return sorted(left)
def canon(tree):
    g = graph(tree); n = sum(1 for v in g if len(g[v]) == 1); c = centre(g)
    def rec(v, p): return 'l' if v < n else '(' + ''.join(sorted(rec(u, v) for u in g[v] if u != p)) + ')'
    if len(c) == 1: return 'V' + ''.join(sorted(rec(u, c[0]) for u in g[c[0]]))
    return 'E' + ''.join(sorted((rec(c[0], c[1]), rec(c[1], c[0]))))
def shapes(N):
    level = {canon((0, (1, 2))): (0, (1, 2))}
    for n in range(3, N):
        new = {}
        def ins(u):
            yield (u, n)
            if not isinstance(u, int):
                for a in ins(u[0]): yield (a, u[1])
                for b in ins(u[1]): yield (u[0], b)
        for t in level.values():
            for r in ins(t[1]): new.setdefault(canon((t[0], r)), (t[0], r))
        level = new
    return list(level.values())
def lengths(n, tree):
    """parsimony length of all 2^n characters (Fitch)"""
    X = np.arange(1 << n); L = np.zeros(1 << n, np.int64)
    def f(t):
        nonlocal L
        if isinstance(t, int): return 1 + ((X >> t) & 1)
        a, b = f(t[0]), f(t[1]); i = a & b; L = L + (i == 0); return np.where(i == 0, 3, i)
    a, b = f(tree[0]), f(tree[1]); return L + ((a & b) == 0)

class Shape:
    """characters, edges and squares of the colour cube up to Aut(T) and colour swap"""
    def __init__(s, tree):
        s.tree = tree; s.g = graph(tree); s.n = n = sum(1 for _ in leaves(tree)); s.c = centre(s.g); X = np.arange(1 << n)
        s.t_all = lengths(n, tree)
        k = s.key(lambda v: (X >> v) & 1)
        _, rep, s.o, s.w = np.unique(k, return_index=True, return_inverse=True, return_counts=True)
        s.rep = rep; s.m = len(rep); s.t = s.t_all[rep]; assert (s.t[s.o] == s.t_all).all()
        pc = np.array([int(x).bit_count() for x in rep]); s.cap = np.minimum(np.minimum(pc, n - pc), n // 2); s.low = (s.cap > 0).astype(int)
        assert [int(s.w[s.t == j].sum()) for j in range(n // 2 + 1)] == sizes(n)
    def key(s, sym):
        def rec(v, p, f):
            if v < s.n: return mix(SEED[f(v)])
            z = U64(0)
            for u in s.g[v]:
                if u != p: z = z + mix(rec(u, v, f) + U64(12345))
            return mix(z)
        def tot(f):
            if len(s.c) == 1: return rec(s.c[0], None, f)
            return mix(mix(rec(s.c[0], s.c[1], f)) + mix(rec(s.c[1], s.c[0], f)))
        sw = np.array([1, 0, 2]); return np.minimum(tot(sym), tot(lambda v: sw[sym(v)]))
    def squares(s):
        """rows (a,b,c,d) with s_a + s_b <= s_c + s_d"""
        n, o, r, out = s.n, s.o, s.rep, []
        for i in range(n):
            for l in range(i):
                x = r[((r >> i) & 1) == ((r >> l) & 1)]; q = np.stack([o[x], o[x ^ (1 << i) ^ (1 << l)], o[x ^ (1 << i)], o[x ^ (1 << l)]], 1)
                out.append(np.concatenate([np.sort(q[:, :2], 1), np.sort(q[:, 2:], 1)], 1))
        q = np.unique(np.concatenate(out), axis=0); return q[(q[:, 0] != q[:, 2]) | (q[:, 1] != q[:, 3])]

class LP:
    """min c.x, rows A x = b (first) or <= b, 0 <= x <= u, all data integers"""
    def __init__(s, nv): s.nv = nv; s.R = []; s.C = []; s.V = []; s.b = []; s.eq = []; s.r = 0; s.c = np.zeros(nv, np.int64); s.u = np.ones(nv, np.int64); s.c0 = 0
    def rows(s, count, r, c, v, b, eq):
        s.R.append(np.asarray(r) + s.r); s.C.append(np.asarray(c)); s.V.append(np.broadcast_to(np.asarray(v, dtype=np.int64), np.shape(r)))
        s.b += list(np.broadcast_to(np.asarray(b, dtype=np.int64), (count,))); s.eq += [eq] * count; s.r += count
    def solve(s, limit):
        A = coo_matrix((np.concatenate(s.V), (np.concatenate(s.R), np.concatenate(s.C))), shape=(s.r, s.nv)).tocsc(); A.sum_duplicates()
        b = np.array(s.b, np.int64); eq = np.array(s.eq); h = highspy.Highs()
        for a, v in (('output_flag', False), ('time_limit', float(limit)), ('solver', 'ipm'), ('run_crossover', 'off'), ('threads', 1), ('ipm_optimality_tolerance', 1e-11), ('primal_feasibility_tolerance', 1e-9), ('dual_feasibility_tolerance', 1e-9)): h.setOptionValue(a, v)
        lp = highspy.HighsLp(); lp.num_col_, lp.num_row_ = s.nv, s.r; lp.col_cost_ = s.c.astype(float); lp.col_lower_ = np.zeros(s.nv); lp.col_upper_ = s.u.astype(float)
        lp.row_upper_ = b.astype(float); lp.row_lower_ = np.where(eq, b, -highspy.kHighsInf).astype(float)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data.astype(float)
        h.passModel(lp); h.run(); val = h.getInfo().objective_function_value + s.c0; s.sol = np.array(h.getSolution().col_value); y = np.array(h.getSolution().row_dual)
        if len(y) != s.r or not np.isfinite(y).all(): return val, None
        # exact part: any integer vector Y with Y <= 0 on the <= rows gives  c.x >= Y.b/2^S + sum min(0, c - Y A/2^S) u
        top = float(np.abs(A).T.astype(float).dot(np.abs(y) + 1).max()) * float(s.u.max()) * 4 + 4.0 * float(np.abs(s.c).max())
        SCALE = min(40, int(np.floor(61 - np.log2(top))))                                                       # no overflow below
        Y = np.round(y * 2.0**SCALE).astype(np.int64); Y[~eq & (Y > 0)] = 0
        assert float(np.abs(A).T.astype(float).dot(np.abs(Y).astype(float)).max()) * float(s.u.max()) * 4 + 4.0 * float(np.abs(s.c).max()) * 2.0**SCALE < 2.0**62
        red = (s.c << SCALE) - A.T.dot(Y); assert red.dtype == np.int64
        bound = sum(int(a) * int(q) for a, q in zip(Y, b) if a and q) + sum(int(a) * int(q) for a, q in zip(red[red < 0], s.u[red < 0])) + (s.c0 << SCALE)
        return val, float(Fraction(bound, 2**SCALE))

def lp_mean(S, k, q=None, strict=True):
    q = S.squares() if q is None else q; z = len(q); w, t = S.w, S.t; P = LP(S.m)          # x = s - low
    P.u = (S.cap - S.low).astype(np.int64); lo = S.low
    f = np.arange(z); P.rows(z, np.tile(f, 4), q.T.ravel(), np.repeat([1, 1, -1, -1], z), lo[q[:, 2]] + lo[q[:, 3]] - lo[q[:, 0]] - lo[q[:, 1]], False)
    a = np.arange(S.m); P.rows(1, 0 * a, a, w, int((w * (t - lo)).sum()), True)
    if strict: P.rows(1, 0 * a, a, w * t, int((w * t * (t - lo)).sum()) - 2, False)
    P.c = np.where(t == k, w, 0); P.c0 = int((P.c * (lo - k)).sum()); return P
def lp_levels(S, k, q=None, strict=True):
    q = S.squares() if q is None else q; z = len(q); w, t = S.w, S.t; K = S.n // 2; P = LP(S.m * K)      # x[o,j] = [s(o) >= j]
    idx = lambda o, j: o * K + j - 1; J = range(1, K + 1); a = np.arange(S.m); f = np.arange(z)
    P.u = np.concatenate([(S.cap >= j).astype(np.int64)[:, None] for j in J], 1).ravel()
    for j in range(1, K): P.rows(S.m, np.tile(a, 2), np.concatenate([idx(a, j + 1), idx(a, j)]), np.repeat([1, -1], S.m), 0, False)
    b = np.where(S.cap > 0)[0]; P.rows(len(b), np.arange(len(b)), idx(b, 1), 1, 1, True)
    P.rows(z, np.tile(f, 4 * K), np.concatenate([idx(q[:, c], j) for c in range(4) for j in J]), np.repeat([1] * (2 * K) + [-1] * (2 * K), z), 0, False)
    e = []
    for i in range(S.n): e.append(np.stack([S.o[S.rep], S.o[S.rep ^ (1 << i)]], 1))
    e = np.unique(np.concatenate(e), axis=0); e = e[e[:, 0] != e[:, 1]]; g = np.arange(len(e))
    for j in range(1, K):
        for x, y in ((0, 1), (1, 0)): P.rows(len(e), np.tile(g, 2), np.concatenate([idx(e[:, x], j + 1), idx(e[:, y], j)]), np.repeat([1, -1], len(e)), 0, False)
    for j in J: P.rows(1, 0 * a, idx(a, j), w, int(w[t >= j].sum()), True)
    if strict: P.rows(1, np.zeros(S.m * K, int), np.arange(S.m * K), np.repeat(w * t, K), int((w * t * t).sum()) - 2, False)
    P.c = np.repeat(np.where(t == k, w, 0), K); P.c0 = -k * int(w[t == k].sum()); return P
def lp_edges(S, k, strict=True):
    """joint laws of the integer values of s on characters, edges and squares, orbits exact"""
    n, N, K, o, w, t, cap, low = S.n, 1 << S.n, S.n // 2, S.o, S.w, S.t, S.cap, S.low
    ins = lambda b, i: ((b >> i) << (i + 1)) | (b & ((1 << i) - 1)); rem = lambda x, i: ((x >> (i + 1)) << i) | (x & ((1 << i) - 1))
    H, Q = N >> 1, N >> 2; B, B2 = np.arange(H), np.arange(Q); Ek = []
    for i in range(n):
        x = ins(B, i); Ek.append(S.key(lambda v: np.full(H, 2) if v == i else (x >> v) & 1))
    _, first, eix, ew = np.unique(np.concatenate(Ek), return_index=True, return_inverse=True, return_counts=True)
    ne = len(first); di = first // H; ex = np.array([ins(b, i) for b, i in zip(first % H, di)]); eix = eix.reshape(n, H); ea, eb = o[ex], o[ex | (1 << di)]
    _, cls = np.unique(S.key(lambda v: (np.arange(n) == v).astype(int)), return_inverse=True); best = {}
    for l in range(n):
        for i in range(l + 1, n):
            x = ins(ins(B2, l), i); u, j = np.unique(S.key(lambda v: np.full(Q, 2) if v in (i, l) else (x >> v) & 1), return_index=True)
            for a, c in zip(u.tolist(), x[j].tolist()): best.setdefault(a, (c, i, l))
    x, i, l = np.array(list(best.values())).T; nf = len(x)
    ver = np.stack([o[x], o[x | 1 << i | 1 << l], o[x | 1 << i], o[x | 1 << l]], 1)                       # 00, 11, 10, 01
    fe = np.stack([eix[i, rem(x, i)], eix[i, rem(x | 1 << l, i)], eix[l, rem(x, l)], eix[l, rem(x | 1 << i, l)]], 1)
    ends = [(0, 2), (3, 1), (0, 3), (2, 1)]; lo, hi = low[ver], cap[ver]; tf, tu = [], []
    for v in range(K + 1):
        for dc in (-1, 0, 1):
            for dd in (-1, 0, 1):
                for db in (-2, -1, 0, 1, 2):
                    if abs(db - dc) > 1 or abs(db - dd) > 1 or db > dc + dd: continue
                    val = np.array([v, v + db, v + dc, v + dd]); z = np.nonzero(((lo <= val) & (val <= hi)).all(1))[0]; tf.append(z); tu.append(np.tile(val, (len(z), 1)))
    tf, tu = np.concatenate(tf), np.concatenate(tu); nt = len(tf); yo = np.concatenate([[0], np.cumsum(cap - low + 1)]); nY = int(yo[-1]); zo, zv = [], []
    for v in range(K + 1):
        for d in (-1, 0, 1):
            z = np.nonzero((low[ea] <= v) & (v <= cap[ea]) & (low[eb] <= v + d) & (v + d <= cap[eb]))[0]; zo.append(z); zv.append(np.tile([v, v + d], (len(z), 1)))
    zo, zv = np.concatenate(zo), np.concatenate(zv); nz = len(zo); P = LP(nY + nz + nt)
    ox = np.repeat(np.arange(S.m), cap - low + 1); lev = np.arange(nY) - yo[ox] + low[ox]; P.rows(S.m, ox, np.arange(nY), 1, 1, True)
    for v in range(1, K + 1): q = np.nonzero(lev == v)[0]; P.rows(1, 0 * q, q, w[ox[q]], int(w[t == v].sum()), True)
    for side, ee in ((0, ea), (1, eb)):
        off = np.concatenate([[0], np.cumsum(cap[ee] - low[ee] + 1)]); e = np.repeat(np.arange(ne), cap[ee] - low[ee] + 1)
        P.rows(int(off[-1]), np.concatenate([off[zo] + zv[:, side] - low[ee[zo]], np.arange(off[-1])]), np.concatenate([nY + np.arange(nz), yo[ee[e]] + np.arange(off[-1]) - off[e]]), np.repeat([1, -1], [nz, off[-1]]), 0, True)
    order = np.argsort(zo, kind='stable'); zc = np.bincount(zo, minlength=ne); zp = np.concatenate([[0], np.cumsum(zc)])
    for q, (p1, p2) in enumerate(ends):
        e = fe[:, q]; same = (ea[e] == ver[:, p1]) & (eb[e] == ver[:, p2]); rev = (ea[e] == ver[:, p2]) & (eb[e] == ver[:, p1]); assert (same | rev).all()
        amb, flip = ea[e] == eb[e], ~same; p = np.where(flip[tf], tu[:, p2], tu[:, p1]); p_ = np.where(flip[tf], tu[:, p1], tu[:, p2])
        code = lambda f, u, v: (f * (K + 2) + np.where(amb[f], np.minimum(u, v), u)) * 3 + np.where(amb[f], (u != v).astype(int), v - u + 1)
        rep = np.repeat(np.arange(nf), zc[e]); zz = order[np.arange(len(rep)) - np.repeat(np.concatenate([[0], np.cumsum(zc[e])[:-1]]), zc[e]) + zp[e[rep]]]
        ak, inv = np.unique(np.concatenate([code(tf, p, p_), code(rep, zv[zz, 0], zv[zz, 1])]), return_inverse=True)
        P.rows(len(ak), inv, np.concatenate([nY + nz + np.arange(nt), nY + zz]), np.repeat([1, -1], [nt, len(zz)]), 0, True)
    N1 = sizes(n - 1); mn = zv.min(1)
    for c in range(cls.max() + 1):
        for v in range(1, K + 1):
            q = np.nonzero((cls[di] == c)[zo] & (mn == v))[0]
            if len(q): P.rows(1, 0 * q, nY + q, ew[zo[q]], int((cls == c).sum()) * (N1[v] if v < len(N1) else 0), True)
    if strict: P.rows(1, 0 * ox, np.arange(nY), w[ox] * t[ox] * lev, int((w * t * t).sum()) - 2, False)
    P.c[:nY] = np.where(t[ox] == k, w[ox] * lev, 0); P.c0 = -k * int(w[t == k].sum()); return P

def four_parts(S):
    """rows (A,B,C,D,AB,AC,AD) of orbits, one leaf fixed in A"""
    n, o, m = S.n, S.o, S.m; full = (1 << n) - 1; seen = np.zeros(0, np.int64); assert m**7 < 2**63
    for st in range(0, 4**(n - 1), 1 << 20):
        c = np.arange(st, min(4**(n - 1), st + (1 << 20)), dtype=np.int64); b0 = np.zeros(len(c), np.int64); b1 = b0.copy()
        for i in range(n): b0 |= ((c >> (2 * i)) & 1) << i; b1 |= ((c >> (2 * i + 1)) & 1) << i
        A, B, C, D = full & ~(b0 | b1), b0 & ~b1, b1 & ~b0, b0 & b1; ok = (A > 0) & (B > 0) & (C > 0) & (D > 0); A, B, C, D = A[ok], B[ok], C[ok], D[ok]
        r = np.concatenate([np.sort(np.stack([o[A], o[B], o[C], o[D]], 1), 1), np.sort(np.stack([o[A | B], o[A | C], o[A | D]], 1), 1)], 1); key = np.zeros(len(r), np.int64)
        for j in range(7): key = key * m + r[:, j]
        seen = np.union1d(seen, key)
    return np.stack([seen // m**(6 - j) % m for j in range(7)], 1)
def lp_mmi(S, k, strict=True):
    P = lp_edges(S, k, strict); M = four_parts(S); yo = np.concatenate([[0], np.cumsum(S.cap - S.low + 1)]); R, C, V = [], [], []
    assert (S.t[M[:, :4]].sum(1) <= S.t[M[:, 4:]].sum(1)).all()
    for j in range(7):
        o = M[:, j]
        for v in range(1, S.n // 2 + 1): g = np.nonzero((S.low[o] <= v) & (v <= S.cap[o]))[0]; R.append(g); C.append(yo[o[g]] + v - S.low[o[g]]); V.append(np.full(len(g), v if j < 4 else -v))
    P.rows(len(M), np.concatenate(R), np.concatenate(C), np.concatenate(V), 0, False); return P

def prove(tree, k, limit=1500, methods=('mean', 'levels', 'edges', 'mmi')):
    S = Shape(tree); q = S.squares(); log = []
    for name in methods:
        if name == 'mmi' and S.m**7 >= 2**63: break                      # too many orbits for four_parts, shape is reported OPEN
        P = lp_mean(S, k, q) if name == 'mean' else lp_levels(S, k, q) if name == 'levels' else lp_edges(S, k) if name == 'edges' else lp_mmi(S, k)
        val, bound = P.solve(limit); log.append((name, val, bound))
        if bound is not None and bound > 0: return True, S, log
    return False, S, log

def rand_tree(n, g):
    p = list(range(n)); g.shuffle(p); t = (p[0], p[1])
    def ins(u, l): return (u, l) if isinstance(u, int) or g.random() < .3 else ((ins(u[0], l), u[1]) if g.random() < .5 else (u[0], ins(u[1], l)))
    for l in p[2:]: t = ins(t, l)
    return t
def control():
    g = random.Random(1); nn = 9; X = np.arange(1 << nn); N, N1 = sizes(nn), sizes(nn - 1)
    for _ in range(300):
        t, s = lengths(nn, rand_tree(nn, g)), lengths(nn, rand_tree(nn, g)); pc = np.array([int(x).bit_count() for x in X])
        assert (s == s[::-1]).all() and s[0] == 0 and (s[1:-1] >= 1).all() and (s <= np.minimum(pc, nn - pc)).all()
        assert [int((s == j).sum()) for j in range(nn // 2 + 1)] == N
        for i in range(nn):
            m = np.minimum(s, s[X ^ (1 << i)]); assert [int((m == j).sum()) for j in range(len(N1))] == [2 * a for a in N1]
            for l in range(i):
                x = X[((X >> i) & 1) == ((X >> l) & 1)]; assert (s[x] + s[x ^ (1 << i) ^ (1 << l)] <= s[x ^ (1 << i)] + s[x ^ (1 << l)]).all()
        for _ in range(200):
            c = np.array([g.randrange(4) for _ in range(nn)]); A, B, C, D = (sum(1 << i for i in range(nn) if c[i] == j) for j in range(4))
            assert s[A | B] + s[A | C] + s[A | D] >= s[A] + s[B] + s[C] + s[D]
        assert (t == s).all() or int((t * (t - s)).sum()) * 2 == int(((s - t)**2).sum()) >= 4
    print('facts (a)-(e),(m): 300 random tree pairs with 9 leaves, no violation')
    T = (((0, 1), (2, 3)), ((4, 5), (6, 7))); S = Shape(T)
    U = (((0, 1), (4, 5)), ((2, 3), (6, 7))); t, u = lengths(8, T), lengths(8, U)
    print('n=8 k=2, four cherries: a real S reaches D =', int((u[t == 2] - 2).sum()), ', LP values without (e):',
          *(f'{name} {f(S, 2, strict=False).solve(100)[0]:.4f}' for name, f in (('mean', lambda S, k, strict: lp_mean(S, k, None, strict)), ('levels', lambda S, k, strict: lp_levels(S, k, None, strict)), ('edges', lp_edges))))
if __name__ == '__main__':
    if sys.argv[1] == '--control': control(); sys.exit()
    n, k = int(sys.argv[1]), int(sys.argv[2]); part, of = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    all_ = shapes(n); used = {}; low = 1e9; t0 = time.time(); bad = 0
    for i, tr in enumerate(all_):
        if i % of != part: continue
        ok, S, log = prove(tr, k); m, v, b = log[-1]
        if ok: used[m] = used.get(m, 0) + 1; low = min(low, b)
        else: bad += 1
        if not ok or m in ('edges', 'mmi') or '-v' in sys.argv: print('  ', 'proved' if ok else 'OPEN', tr, 'orbits', S.m, *(f'{a}: LP {x:.4f} exact bound {"-" if y is None else round(y, 4)};' for a, x, y in log), flush=True)
    print(f'n={n} k={k} part {part}/{of}: shapes {len(all_)}, proved by {used}, open {bad}, smallest exact bound {low:.4f}, {time.time() - t0:.0f} s', flush=True)
