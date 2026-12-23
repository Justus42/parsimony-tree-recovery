"""Smallest E/c in Lemma 3 of ../BERICHT.md, for a tree shape T against the same shape, over ALL mixtures (no
restriction to |sigma - t| <= 1), optionally with (averaged) submodularity of sigma and tau.

Mixtures of admissible functions are described by q_x(L) = P(sigma(x) >= L), L = 2..w(x). Their convex hull is
{0 <= q <= 1, q_x(L+1) <= q_x(L), q_x(L) <= q_y(L-1) for neighbours x, y}: a network matrix, hence integral.
E and c vanish at sigma = t and are linear, so inf E/c over the polytope equals the minimum over the cone of feasible
directions at sigma = tau = t (Charnes-Cooper). Only constraints that are tight at t enter. The LP below is that cone,
normalised by c = 1.  A value <= 0 means: no table (g, phi, theta[, eta], eps) for T against itself, for no eps > 0
(Lemma 3 and its converse, the minimax argument there).  A positive value q means the best eps is at most q (necessary
condition only for the existence of a table with eps < q, and floating point).

sub=True adds, for sigma and for tau, the averaged submodularity
    E sigma(x00) + E sigma(x11) <= E sigma(x01) + E sigma(x10)
on every square of two leaves i, j (other colours fixed) on which l(., T) is tight. A real l(., S) satisfies it
(../../neuer-zugang/BERICHT.md, property (b)), so tables may use it with multipliers lambda >= 0.

usage: python3 lemma3_cone.py k rad sub tree [tree ...]       rad 1 = theta only, 2 = with eta;  sub 0/1
needs numpy, scipy, highspy
"""
import sys, itertools, time
import numpy as np
import scipy.sparse as sp
from two_char_eta import score_all, popcount, rand_tree


def solve(tree, k, rad=1, sub=False, tl=1800, verbose=False):
    import highspy
    def lv(u): return [u] if isinstance(u, int) else [v for c in u for v in lv(c)]
    n = len(lv(tree))
    H = 1 << (n - 1)
    full = (1 << n) - 1
    X = np.arange(H, dtype=np.int64)
    t = score_all(tree, n).astype(np.int64)
    t[0] = 0
    w = np.minimum(popcount(X), n - popcount(X))
    norm = lambda y: np.where(y & H, full ^ y, y)
    nl = np.maximum(w - 1, 0)                        # levels 2..w(x)
    off = np.concatenate([[0], np.cumsum(nl)])
    NV = int(off[-1])

    def var(side, x, L):                             # valid for 2 <= L <= w(x)
        return side * NV + off[x] + (L - 2)

    nvar = 2 * NV
    lo = np.full(nvar, -np.inf)
    hi = np.full(nvar, np.inf)
    xs = np.repeat(X, nl)
    Ls = np.arange(NV) - off[xs] + 2
    one = Ls <= t[xs]                                # q = 1 at t: direction <= 0, else >= 0
    for side in (0, 1):
        hi[side * NV:(side + 1) * NV][one] = 0
        lo[side * NV:(side + 1) * NV][~one] = 0
    nr = 0

    # ---- inequalities A z <= 0
    Ir, Jc, Vv = [], [], []
    # monotone in L, tight where q(L) = q(L+1)
    m = (Ls < w[xs]) & ((Ls + 1 <= t[xs]) | (Ls >= t[xs] + 1))
    idx = np.nonzero(m)[0]
    for side in (0, 1):
        r = nr + np.arange(len(idx))
        Ir += [r, r]; Jc += [side * NV + idx + 1, side * NV + idx]; Vv += [np.ones(len(idx)), -np.ones(len(idx))]
        nr += len(idx)
    # Lipschitz: q_x(L) <= q_y(L-1), L >= 3, tight where [t(x) >= L] == [t(y) >= L-1]
    for i in range(n):
        y = norm(X ^ (1 << i))
        ok = y > 0
        xx, yy = X[ok], y[ok]
        for L in range(3, n // 2 + 1):
            g = (w[xx] >= L) & (w[yy] >= L - 1) & ((t[xx] >= L) == (t[yy] >= L - 1))
            a, b = xx[g], yy[g]
            for side in (0, 1):
                r = nr + np.arange(len(a))
                Ir += [r, r]; Jc += [var(side, a, L), var(side, b, L - 1)]; Vv += [np.ones(len(a)), -np.ones(len(a))]
                nr += len(a)
    if sub:
        cnt = 0
        for i, j in itertools.combinations(range(n), 2):
            bi, bj = 1 << i, 1 << j
            v = np.arange(1 << n, dtype=np.int64)
            v = v[(v & (bi | bj)) == 0]
            v = v[v <= (full ^ v ^ bi ^ bj)]           # one of each complementary pair of squares
            c00, c11, c01, c10 = norm(v), norm(v | bi | bj), norm(v | bj), norm(v | bi)
            g = t[c00] + t[c11] == t[c01] + t[c10]
            for side in (0, 1):
                for corner, sgn in ((c00, 1), (c11, 1), (c01, -1), (c10, -1)):
                    cc = corner[g]
                    r = nr + np.arange(len(cc))
                    for L in range(2, n // 2 + 1):
                        h = w[cc] >= L
                        Ir.append(r[h]); Jc.append(var(side, cc[h], L)); Vv.append(np.full(h.sum(), float(sgn)))
                nr += int(g.sum())
            cnt += int(g.sum())
        if verbose:
            print('tight squares', cnt, flush=True)
    Aub = sp.coo_matrix((np.concatenate(Vv), (np.concatenate(Ir), np.concatenate(Jc))), shape=(nr, nvar)).tocsr()

    # ---- pair statistics: N1(t, sigma) = N2(tau, t), keys (d, a, b, w(x), w(y)-w(x))
    LL = n // 2 + 2
    key = lambda d, a, b, wx, dw: (((d * LL + a) * LL + b) * LL + wx) * 5 + dw + 2
    KI, KJ, KV = [], [], []
    masks = {0: [0], 1: [1 << i for i in range(n)], 2: [(1 << i) | (1 << j) for i, j in itertools.combinations(range(n), 2)]}
    for d in range(rad + 1):
        P = []
        for mk in masks[d]:
            y = norm(X ^ mk)
            ok = (y > 0) & (X > 0)
            P.append(np.column_stack([X[ok], y[ok]]))
        P = np.vstack(P)
        x_, y_ = P[:, 0], P[:, 1]
        # N1: sigma at y; group by (y, t(x), w(x))
        g, cn = np.unique(np.column_stack([y_, t[x_], w[x_]]), axis=0, return_counts=True)
        for b in range(1, n // 2 + 1):
            for L, sg in ((b, 1.0), (b + 1, -1.0)):
                h = (L >= 2) & (L <= w[g[:, 0]]) & (b <= w[g[:, 0]])
                KI.append(key(d, g[h, 1], b, g[h, 2], w[g[h, 0]] - g[h, 2])); KJ.append(var(0, g[h, 0], L)); KV.append(sg * cn[h])
        # N2: tau at x; group by (x, t(y), w(y))
        g, cn = np.unique(np.column_stack([x_, t[y_], w[y_]]), axis=0, return_counts=True)
        for a in range(1, n // 2 + 1):
            for L, sg in ((a, 1.0), (a + 1, -1.0)):
                h = (L >= 2) & (L <= w[g[:, 0]]) & (a <= w[g[:, 0]])
                KI.append(key(d, a, g[h, 1], w[g[h, 0]], g[h, 2] - w[g[h, 0]])); KJ.append(var(1, g[h, 0], L)); KV.append(-sg * cn[h])
    KI = np.concatenate(KI)
    u, KI = np.unique(KI, return_inverse=True)
    Aeq = sp.coo_matrix((np.concatenate(KV).astype(float), (KI, np.concatenate(KJ))), shape=(len(u), nvar)).tocsr()
    Aeq.sum_duplicates(); Aeq.eliminate_zeros()
    Aeq = Aeq[np.diff(Aeq.indptr) > 0]
    sc = np.maximum(abs(Aeq).max(axis=1).toarray().ravel(), 1)
    Aeq = sp.diags(1 / sc) @ Aeq
    # objective E and normalisation c
    obj = np.zeros(nvar)
    obj[:NV][t[xs] == k] = 1.0
    cc = np.zeros(nvar)
    cc[:NV][(t[xs] < k) & (Ls == k)] = 1.0
    M = sp.vstack([Aub, Aeq, sp.csr_matrix(cc[None])]).tocsc()
    rl = np.concatenate([np.full(Aub.shape[0], -np.inf), np.zeros(Aeq.shape[0]), [1.0]])
    ru = np.concatenate([np.zeros(Aub.shape[0]), np.zeros(Aeq.shape[0]), [1.0]])
    if verbose:
        print(f'n={n} k={k} rad={rad} sub={sub}: vars {nvar}, ineq {Aub.shape[0]}, eq {Aeq.shape[0]}', flush=True)
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('time_limit', float(tl))
    h.setOptionValue('solver', 'ipm')
    lp = highspy.HighsLp()
    lp.num_col_ = nvar; lp.num_row_ = M.shape[0]
    inf = highspy.kHighsInf
    lp.col_cost_ = obj
    lp.col_lower_ = np.where(np.isinf(lo), -inf, lo); lp.col_upper_ = np.where(np.isinf(hi), inf, hi)
    lp.row_lower_ = np.where(np.isinf(rl), -inf, rl); lp.row_upper_ = ru
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = M.indptr; lp.a_matrix_.index_ = M.indices; lp.a_matrix_.value_ = M.data
    h.passModel(lp)
    h.run()
    st = h.modelStatusToString(h.getModelStatus())
    val = h.getInfo().objective_function_value
    sol = np.array(h.getSolution().col_value)
    return st, val, dict(sol=sol, NV=NV, off=off, t=t, w=w, n=n)


if __name__ == '__main__':
    k, rad, sub = int(sys.argv[1]), int(sys.argv[2]), bool(int(sys.argv[3]))
    for arg in sys.argv[4:]:
        tree = rand_tree(*map(int, arg.split(':')[1:])) if arg.startswith('rand:') else eval(arg)
        t0 = time.time()
        st, val, _ = solve(tree, k, rad, sub)
        print(f'k={k} rad={rad} sub={int(sub)} tree={tree}: {st}, min E/c = {val:.4f}, (k-1)E/c = {val * (k - 1):.4f}, {time.time() - t0:.0f}s', flush=True)
