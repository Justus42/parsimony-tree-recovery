"""lemma3_cone.py for symmetric shapes: characters are taken up to the symmetries of T (orbits from ../suche/sym.py).

Averaging a solution over the symmetry group gives a solution with the same E and c, so the LP over orbit variables has the
same value as the LP over all characters.  Variables, constraints and meaning as in lemma3_cone.py.

usage: python3 lemma3_cone_sym.py NAME k rad sub [tangent]      NAME a key of SHAPES below, or a labelled tree like ((0,1),(2,3),4)
needs numpy, scipy, highspy
"""
import sys, os, itertools, time
import numpy as np
import scipy.sparse as sp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'suche'))
import sym

c2 = sym.c2
B = sym.B
U6 = (B(4), c2())                   # ((c,c),c), 6 leaves
T3 = (c2(), 'x')                    # (c, leaf), 3 leaves
SHAPES = {
    'c5x3': ((B(4), 'x'),) * 3,               # 15, three arms of 5
    'U2': (U6, U6),                            # 12, two arms ((c,c),c)
    'U3': (U6,) * 3,                           # 18, three arms of 6
    'c7x3': (((B(4), c2()), 'x'),) * 3,        # 21, three arms of 7
    'U4': ((U6, U6), (U6, U6)),                # 24, four arms of 6
    'c8x3': (B(8),) * 3,                       # 24, three arms of 8
    'c9x3': ((B(8), 'x'),) * 3,                # 27, three arms of 9
    't9x3': (((T3, T3), T3),) * 3,             # 27, three arms of three (c, leaf)
    'c10x3': ((B(8), c2()),) * 3,              # 30, three arms of 10
    'U5': (((U6, U6), U6), (U6, U6)),          # 30, five arms of 6
    'c11x3': (((B(8), c2()), 'x'),) * 3,       # 33, three arms of 11
}


def shape_of(tree):
    """labelled tree (nested tuples of ints) -> abstract shape for sym.Sym"""
    return 'x' if isinstance(tree, int) else tuple(shape_of(c) for c in tree)


def build_sym(shape):
    if not isinstance(shape, str) and not isinstance(shape, tuple):
        raise ValueError(shape)
    return sym.Sym(shape)


def orbit(s, y):
    """orbit index of characters y (uint64), -1 for the constant character"""
    return s.map[s.id(y)]


def solve(s, k, rad=1, sub=False, tl=1800, verbose=False, tangent=False, keymode='full', crossover='off', solver='ipm'):
    """tangent=True: only sigma in {t-1, t, t+1} (levels t and t+1 move), a restriction of the adversary, so the value
    is an upper bound for the full one; a value <= 0 still means: no table.
    keymode: which pair statistics must agree. 'full': binned by (w(x), w(y) - w(x)); 'dw': only by w(y) - w(x);
    'none': not binned by w at all.  Coarser bins = fewer constraints on the adversary = tables whose entries do
    not depend on w (or only on its change)."""
    import highspy
    n, N = s.n, s.N
    T, W, size = s.T.astype(np.int64), s.W.astype(np.int64), s.size.astype(float)
    LL = n // 2 + 2
    nl = np.maximum(W - 1, 0)
    off = np.concatenate([[0], np.cumsum(nl)])
    NV = int(off[-1])
    var = lambda side, o, L: side * NV + off[o] + (L - 2)
    nvar = 2 * NV
    os_ = np.repeat(np.arange(N), nl)
    Ls = np.arange(NV) - off[os_] + 2
    one = Ls <= T[os_]
    lo = np.zeros(nvar); hi = np.zeros(nvar)
    for side in (0, 1):
        sl = slice(side * NV, (side + 1) * NV)
        lo[sl] = np.where(one, -np.inf, 0.0)
        hi[sl] = np.where(one, 0.0, np.inf)
        if tangent:
            far = (Ls < T[os_]) | (Ls > T[os_] + 1)
            lo[sl][far] = 0.0
            hi[sl][far] = 0.0
    Ir, Jc, Vv = [], [], []
    nr = 0
    m = (Ls < W[os_]) & ((Ls + 1 <= T[os_]) | (Ls >= T[os_] + 1))
    idx = np.nonzero(m)[0]
    for side in (0, 1):
        r = nr + np.arange(len(idx))
        Ir += [r, r]; Jc += [side * NV + idx + 1, side * NV + idx]; Vv += [np.ones(len(idx)), -np.ones(len(idx))]
        nr += len(idx)
    a_, b_ = s.E[:, 0], s.E[:, 1]
    for L in range(3, n // 2 + 1):
        g = (W[a_] >= L) & (W[b_] >= L - 1) & ((T[a_] >= L) == (T[b_] >= L - 1))
        a, b = a_[g], b_[g]
        for side in (0, 1):
            r = nr + np.arange(len(a))
            Ir += [r, r]; Jc += [var(side, a, L), var(side, b, L - 1)]; Vv += [np.ones(len(a)), -np.ones(len(a))]
            nr += len(a)
    if sub:
        full = s.full
        reps = np.concatenate([s.u, s.u ^ full])            # each orbit rep and its complement as full characters
        nsq = 0
        for i, j in itertools.combinations(range(n), 2):
            bi, bj = np.uint64(1 << i), np.uint64(1 << j)
            same = ((reps >> np.uint64(i)) & np.uint64(1)) == ((reps >> np.uint64(j)) & np.uint64(1))
            v = reps[same]
            corners = [v, v ^ bi ^ bj, v ^ bi, v ^ bj]
            oc = [orbit(s, c) for c in corners]
            tv = [np.where(o >= 0, T[np.maximum(o, 0)], 0) for o in oc]
            g = tv[0] + tv[1] == tv[2] + tv[3]
            r = nr + np.arange(int(g.sum()))
            for o, sg in zip(oc, (1.0, 1.0, -1.0, -1.0)):
                og = o[g]
                for L in range(2, n // 2 + 1):
                    h = (og >= 0) & (W[np.maximum(og, 0)] >= L)
                    for side in (0, 1):
                        Ir.append(r[h] + side * len(r)); Jc.append(var(side, og[h], L)); Vv.append(np.full(int(h.sum()), sg))
            nr += 2 * len(r)
            nsq += len(r)
        if verbose:
            print('tight squares (with repeats)', nsq, flush=True)
    Ir, Jc, Vv = np.concatenate(Ir), np.concatenate(Jc), np.concatenate(Vv)
    fixed = (lo == 0) & (hi == 0)
    keep = ~fixed[Jc]
    Aub = sp.coo_matrix((Vv[keep], (Ir[keep], Jc[keep])), shape=(nr, nvar)).tocsr()
    del Ir, Jc, Vv
    Aub.sum_duplicates()
    Aub.eliminate_zeros()
    Aub = Aub[np.diff(Aub.indptr) > 0]
    # pair statistics
    def key(d, a, b, wx, dw):
        if keymode == 'dw':
            wx = 0 * wx
        elif keymode == 'none':
            wx, dw = 0 * wx, 0 * dw
        return (((d * LL + a) * LL + b) * LL + wx) * 5 + dw + 2
    KI, KJ, KV = [], [], []
    L1 = n // 2 + 1
    for d in range(rad + 1):
        if d == 0:
            h = np.zeros((N, L1 * L1), np.int64); h[np.arange(N), T * L1 + W] = 1
        else:
            h = s.hist(d)
        ro, cl = np.nonzero(h)
        cn = h[ro, cl] * size[ro]
        ta, wa = cl // L1, cl % L1               # t and w of the relative
        for b in range(1, n // 2 + 1):
            for L, sg in ((b, 1.0), (b + 1, -1.0)):
                g = (L >= 2) & (L <= W[ro]) & (b <= W[ro])
                # N1: sigma at the orbit (as y), relative is x
                KI.append(key(d, ta[g], b, wa[g], W[ro[g]] - wa[g])); KJ.append(var(0, ro[g], L)); KV.append(sg * cn[g])
                # N2: tau at the orbit (as x, value b), relative is y
                KI.append(key(d, b, ta[g], W[ro[g]], wa[g] - W[ro[g]])); KJ.append(var(1, ro[g], L)); KV.append(-sg * cn[g])
    KI = np.concatenate(KI)
    u, KI = np.unique(KI, return_inverse=True)
    Aeq = sp.coo_matrix((np.concatenate(KV).astype(float), (KI, np.concatenate(KJ))), shape=(len(u), nvar)).tocsr()
    Aeq.sum_duplicates(); Aeq.eliminate_zeros()
    Aeq = Aeq[np.diff(Aeq.indptr) > 0]
    sc = np.maximum(abs(Aeq).max(axis=1).toarray().ravel(), 1)
    Aeq = sp.diags(1 / sc) @ Aeq
    smax = size.max()
    obj = np.zeros(nvar); obj[:NV] = np.where(T[os_] == k, size[os_] / smax, 0)
    cc = np.zeros(nvar); cc[:NV] = np.where((T[os_] < k) & (Ls == k), size[os_] / smax, 0)
    M = sp.vstack([Aub, Aeq, sp.csr_matrix(cc[None])]).tocsc()
    inf = highspy.kHighsInf
    rl = np.concatenate([np.full(Aub.shape[0], -inf), np.zeros(Aeq.shape[0]), [1.0]])
    ru = np.concatenate([np.zeros(Aub.shape[0]), np.zeros(Aeq.shape[0]), [1.0]])
    if verbose:
        print(f'n={n} k={k} rad={rad} sub={sub}: orbits {N}, vars {nvar}, ineq {Aub.shape[0]}, eq {Aeq.shape[0]}', flush=True)
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('time_limit', float(tl))
    h.setOptionValue('solver', solver)
    h.setOptionValue('run_crossover', crossover)
    lp = highspy.HighsLp()
    lp.num_col_ = nvar; lp.num_row_ = M.shape[0]
    lp.col_cost_ = obj
    lp.col_lower_ = np.where(np.isinf(lo), -inf, lo); lp.col_upper_ = np.where(np.isinf(hi), inf, hi)
    lp.row_lower_ = rl; lp.row_upper_ = ru
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = M.indptr; lp.a_matrix_.index_ = M.indices; lp.a_matrix_.value_ = M.data
    h.passModel(lp)
    h.run()
    return h.modelStatusToString(h.getModelStatus()), h.getInfo().objective_function_value


if __name__ == '__main__':
    nm, k, rad, sub = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), bool(int(sys.argv[4]))
    tangent = len(sys.argv) > 5 and sys.argv[5] == 'tangent'
    t0 = time.time()
    s = build_sym(SHAPES[nm] if nm in SHAPES else shape_of(eval(nm)))
    st, v = solve(s, k, rad, sub, verbose=True, tangent=tangent)
    print(f'{nm} n={s.n} k={k} rad={rad} sub={int(sub)} tangent={int(tangent)}: {st}, min E/c = {v:.4f}, (k-1)E/c = {v * (k - 1):.4f}, {time.time() - t0:.0f}s', flush=True)
