#!/usr/bin/env python3
"""
Schritt 2: Testet K1 + (F1) und K1 + (F1) + (F2) (sowie optional (F3)) für J★
auf ALLEN Baumformen, ALLEN nicht-äquivalenten Kirschen und ALLEN k = 1..n-1
bei n = 6, 7, 8 (mit kleinstem a >= 0 für n + 2a >= 3k + 3), inklusive exakter
ganzzahliger unterer Dualschranke (wie in holes2.py).

Definitionen der linearen Erwartungswert-Ungleichungen auf 2D-Flächen (Blätter p, q):
  (F1) Gemischte Doppelloch-Schranke:
       G(0,1) + G(*,0) <= G(0,*) + G(*,*) + 1  (samt Farb- und Blattausch-Symmetrien)
       [impliziert (E1): G(0,1) + G(1,0) <= 2 G(*,*) + 2]
  (F2) Homochrome Loch-Submodularität:
       G(0,0) + G(*,*) <= G(0,*) + G(*,0)      (samt Farbtausch)
  (F3) Heterochrome Loch-Supermodularität:
       G(0,*) + G(*,1) <= G(0,1) + G(*,*)      (samt Farbtausch)
"""
import sys, time, itertools
sys.path.insert(0, "ideenrunde/2-programme")
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from holes_lp import forms, cherries, fitch_words, automorphisms, block, pmul
from holes2 import propagate, lead


def solve_lp_exact_bound(A, lb, ub, cost, sc, const, tl=300.0):
    """Löst LP via HiGHS und berechnet exakte ganzzahlige untere Dualschranke."""
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("time_limit", float(tl))
    if A.shape[1] > 4000:
        h.setOptionValue("solver", "ipm")
        h.setOptionValue("run_crossover", "off")
    A = A.tocsc()
    A.sum_duplicates()
    lp = highspy.HighsLp()
    m, n = A.shape
    lp.num_col_ = n
    lp.num_row_ = m
    lp.col_cost_ = cost
    lp.col_lower_ = np.zeros(n)
    lp.col_upper_ = np.full(n, highspy.kHighsInf)
    lp.row_lower_ = np.where(np.isneginf(lb), -highspy.kHighsInf, lb)
    lp.row_upper_ = np.where(np.isposinf(ub), highspy.kHighsInf, ub)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr
    lp.a_matrix_.index_ = A.indices
    lp.a_matrix_.value_ = A.data
    h.passModel(lp)
    h.run()
    sol = h.getSolution()
    if not sol.dual_valid and len(sol.row_dual) != m:
        return None, None
    val = h.getInfo().objective_function_value * sc - const
    # Exakte untere Schranke über gerundete Dualgewichte (jede Variable in [0, 1])
    Q = 1 << 44
    y = [int(round(v * Q)) for v in sol.row_dual]
    for i in range(m):
        if np.isposinf(ub[i]):
            y[i] = max(0, y[i])   # >= Zeile: y >= 0
        elif np.isneginf(lb[i]):
            y[i] = min(0, y[i])   # <= Zeile: y <= 0
    c_int = [int(round(v * sc)) for v in cost]
    red = [v * Q for v in c_int]
    C = A.tocoo()
    dat = C.data.astype(np.int64).tolist()
    for i, j, x in zip(C.row.tolist(), C.col.tolist(), dat):
        red[j] -= sc * y[i] * x
    tot = 0
    for i in range(m):
        if y[i] > 0:
            tot += sc * y[i] * int(round(lb[i]))
        elif y[i] < 0:
            tot += sc * y[i] * int(round(ub[i]))
    tot += sum(v for v in red if v < 0) - const * Q
    return val, tot / Q


def build_model(tree, sizes, step=None, mark=True, add_sub=True, add_e1=False, add_f1=False, add_f2=False, add_f3=False):
    """Baut das K1-Basismodell (wie holes2.py ohne Flächen, plus Submodularität und optionale F1/F2/F3)."""
    B = len(sizes)
    N = 3 ** B
    P = [3 ** b for b in range(B)]
    t, dig = fitch_words(tree, B)
    D = np.array(dig, dtype=np.int8)
    cap = np.minimum((D == 0).sum(0), (D == 1).sum(0))
    gens = automorphisms(tree, sizes, step if step and mark else ())
    sw = np.array([1, 0, 2])
    W = [sum(sw[D[b]] * P[b] for b in range(B))] + [
        sum(D[b].astype(int) * P[p[b]] for b in range(B)) for p in gens
    ]
    BP = [list(range(B))] + gens
    flip = [1] + [0] * len(gens)
    orb = propagate(N, W)
    no = int(orb.max()) + 1
    first = np.unique(orb, return_index=True)[1]
    lo = (cap[first] > 0).astype(int)
    hi = cap[first]
    off = np.concatenate([[0], np.cumsum(hi - lo + 1)])
    nv = int(off[-1])

    rows, cols, vals, lb, ub = [], [], [], [], []
    def add_row(terms, l, u):
        i = len(lb)
        for c_, v_ in terms:
            rows.append(i); cols.append(c_); vals.append(v_)
        lb.append(l); ub.append(u)
    def mu(o, j):
        return [(int(off[o] + j - lo[o]), 1.0)] if lo[o] <= j <= hi[o] else []
    def neg(T_):
        return [(c_, -v_) for c_, v_ in T_]
    def mean_terms(o, s):
        return [(int(off[o] + j - lo[o]), float(s * j)) for j in range(lo[o], hi[o] + 1) if j]

    # Normierung der Wahrscheinlichkeiten
    for o in range(no):
        add_row([(int(off[o] + i), 1.0) for i in range(hi[o] - lo[o] + 1)], 1.0, 1.0)

    # 1D-Kantenregeln (K1, identisch zu holes2.py)
    ids = np.concatenate([np.where(D[b] == 2)[0] + N * b for b in range(B)])
    M = len(ids)
    pos = np.full(N * B, -1)
    pos[ids] = np.arange(M)
    v_arr = ids % N
    b_arr = ids // N
    maps = []
    for w_, bp, fl in zip(W, BP, flip):
        m = pos[w_[v_arr] + N * np.array(bp)[b_arr]]
        maps.append(np.concatenate([m + fl * M, m + (1 - fl) * M]))
    eo = propagate(2 * M, maps)
    ne = int(eo.max()) + 1
    ef = np.unique(eo, return_index=True)[1]
    xo = np.zeros(ne, int); xlo = np.zeros(ne, int); xhi = np.zeros(ne, int)
    def X(e, j):
        return [(int(xo[e] + j - xlo[e]), 1.0)] if xlo[e] <= j <= xhi[e] else []
    for e in range(ne):
        i = ef[e]; vv = v_arr[i % M]; oo = orb[vv]
        xo[e] = nv; xlo[e] = lo[oo]; xhi[e] = hi[oo]; nv += int(hi[oo] - lo[oo] + 1)
    for e in range(ne):
        i = ef[e]; s_ = i // M; i %= M; vv = v_arr[i]; bb = b_arr[i]
        oo = orb[vv]; en = orb[vv - (2 - s_) * P[bb]]; e2 = eo[i + (1 - s_) * M]
        for j in range(min(lo[oo], lo[en]), max(hi[oo] + 1, hi[en]) + 1):
            T_ = mu(en, j) + neg(mu(oo, j)) + X(e, j) + neg(X(e, j - 1))
            if T_:
                add_row(T_, 0.0, 0.0)
        for j in range(lo[oo], hi[oo] + 1):
            add_row(mu(oo, j) + neg(X(e, j) + X(e2, j)), 0.0, np.inf)

    # Teilmengenverteilungen (alle R mit |R| >= 2)
    sub_id = np.zeros(N, int)
    for b_ in range(B):
        sub_id += (D[b_] != 2) * (1 << b_)
    order = np.argsort(sub_id, kind="stable")
    st = np.searchsorted(sub_id[order], np.arange((1 << B) + 1))
    seen = set()
    for R in range(1 << B):
        if bin(R).count("1") < 2:
            continue
        ws = order[st[R]:st[R + 1]]
        cn = np.bincount(orb[ws])
        o_nz = np.nonzero(cn)[0]
        key = (tuple(o_nz), tuple(cn[o_nz]))
        if key in seen:
            continue
        seen.add(key)
        for j in range(int(cap[ws].max()) + 1):
            T_ = [(c_, float(cn[oo_])) for oo_ in o_nz for c_, _ in mu(oo_, j)]
            if T_:
                r_ = float((t[ws] == j).sum())
                add_row(T_, r_, r_)

    # K1-Submodularität auf allen Quadraten
    if add_sub:
        s0 = set()
        for p, q in itertools.combinations(range(B), 2):
            base = np.where((D[p] == 0) & (D[q] == 0))[0]
            a00 = orb[base]; a11 = orb[base + P[p] + P[q]]
            a10 = orb[base + P[p]]; a01 = orb[base + P[q]]
            x = np.sort(np.stack([a00, a11], 1), 1)
            y = np.sort(np.stack([a10, a01], 1), 1)
            for r in np.unique(np.concatenate([x, y], 1), axis=0):
                s0.add(tuple(r))
        for x0, x1, y0, y1 in s0:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 0.0)

    # (E1): G(0,1) + G(1,0) - 2 G(*,*) <= 2
    if add_e1:
        se = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]
            ov = orb[vv]; o01 = orb[vv - 2 * P[p] - P[q]]; o10 = orb[vv - P[p] - 2 * P[q]]
            pr = np.sort(np.stack([o01, o10], 1), 1)
            for r in np.unique(np.column_stack([ov, pr]), axis=0):
                se.add(tuple(r))
        for ov, o01, o10 in se:
            T_ = mean_terms(o01, 1) + mean_terms(o10, 1) + mean_terms(ov, -2)
            if T_:
                add_row(T_, -np.inf, 2.0)

    # (F1): G(a, 1-a) + G(*, a) - G(a, *) - G(*, *) <= 1 (samt Blattausch)
    if add_f1:
        s1 = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]
            ov = orb[vv]
            for a_ in (0, 1):
                b_ = 1 - a_
                oab = orb[vv - (2 - a_) * P[p] - (2 - b_) * P[q]]
                oa_ = orb[vv - (2 - a_) * P[p]]; o_a = orb[vv - (2 - a_) * P[q]]
                ob_ = orb[vv - (2 - b_) * P[p]]; o_b = orb[vv - (2 - b_) * P[q]]
                l1 = np.sort(np.stack([oab, o_a], 1), 1); r1 = np.sort(np.stack([oa_, ov], 1), 1)
                for r in np.unique(np.concatenate([l1, r1], 1), axis=0):
                    s1.add(tuple(r))
                l2 = np.sort(np.stack([oab, ob_], 1), 1); r2 = np.sort(np.stack([o_b, ov], 1), 1)
                for r in np.unique(np.concatenate([l2, r2], 1), axis=0):
                    s1.add(tuple(r))
        for x0, x1, y0, y1 in s1:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 1.0)

    # (F2): G(a, a) + G(*, *) - G(a, *) - G(*, a) <= 0
    if add_f2:
        s2 = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]
            ov = orb[vv]
            for a_ in (0, 1):
                oaa = orb[vv - (2 - a_) * P[p] - (2 - a_) * P[q]]
                oa_ = orb[vv - (2 - a_) * P[p]]; o_a = orb[vv - (2 - a_) * P[q]]
                l_ = np.sort(np.stack([oaa, ov], 1), 1); r_ = np.sort(np.stack([oa_, o_a], 1), 1)
                for r in np.unique(np.concatenate([l_, r_], 1), axis=0):
                    s2.add(tuple(r))
        for x0, x1, y0, y1 in s2:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 0.0)

    # (F3): G(a, *) + G(*, 1-a) - G(a, 1-a) - G(*, *) <= 0
    if add_f3:
        s3 = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]
            ov = orb[vv]
            for a_ in (0, 1):
                b_ = 1 - a_
                oab = orb[vv - (2 - a_) * P[p] - (2 - b_) * P[q]]
                oa_ = orb[vv - (2 - a_) * P[p]]; o_b = orb[vv - (2 - b_) * P[q]]
                l_ = np.sort(np.stack([oa_, o_b], 1), 1); r_ = np.sort(np.stack([oab, ov], 1), 1)
                for r in np.unique(np.concatenate([l_, r_], 1), axis=0):
                    s3.add(tuple(r))
        for x0, x1, y0, y1 in s3:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 0.0)

    A = csr_matrix((vals, (rows, cols)), shape=(len(lb), nv))
    return A, np.array(lb), np.array(ub), nv, no, orb, off, lo, hi, t, D


def run_objective(model, sizes, k, a, step=None):
    A, lb, ub, nv, no, orb, off, lo, hi, t, D = model
    B = len(sizes)
    c = lead(D, t, sizes, k, a)
    if step:
        if len(step) == 1 and sizes[step[0]] > 2:
            c -= lead(D, t, [m - 2 * (b_ == step[0]) for b_, m in enumerate(sizes)], k, a + 1)
        else:
            o_ = [b_ for b_ in range(B) if b_ not in step]
            m_ = np.where((D[list(step)] == 2).all(0))[0]
            c[m_] -= lead(D[np.ix_(o_, m_)], t[m_], [sizes[b_] for b_ in o_], k, a + 1)
    co = [0] * no
    for w in np.nonzero(c)[0]:
        co[orb[w]] += int(c[w])
    const = sum(int(c[w]) * int(t[w]) for w in np.nonzero(c)[0])
    sc = max(1, max(abs(x) for x in co))
    cost = np.zeros(nv)
    for o in range(no):
        for j in range(lo[o], hi[o] + 1):
            cost[off[o] + j - lo[o]] = co[o] * j / sc
    return solve_lp_exact_bound(A, lb, ub, cost, sc, const)


def reps(T, B):
    g = automorphisms(T, [1] * B, ())
    done = set(); out = []
    for c in cherries(T):
        if c in done:
            continue
        out.append(c); st = [c]; done.add(c)
        while st:
            x = st.pop()
            for p in g:
                y = tuple(sorted(p[i] for i in x))
                if y not in done:
                    done.add(y); st.append(y)
    return out


def main():
    for mode_name, opts in [
        ("K1+E1", dict(add_e1=True)),
        ("K1+F1+F2", dict(add_f1=True, add_f2=True)),
    ]:
        print(f"=== Modus: {mode_name} (alle Formen, alle Kirschen, k = 1..n-1) ===", flush=True)
        for B in (6, 7, 8):
            t0 = time.time()
            cnt = 0
            worst_val = 0.0
            worst_bnd = 0.0
            fails = []
            for T in forms(B):
                for ch in reps(T, B):
                    model = build_model(T, [1] * B, step=ch, **opts)
                    for k in range(1, B):
                        a = max(0, (3 * k + 4 - B) // 2)
                        val, bnd = run_objective(model, [1] * B, k, a, step=ch)
                        cnt += 1
                        if val < worst_val:
                            worst_val = val
                        if bnd < worst_bnd:
                            worst_bnd = bnd
                        if bnd < -0.5:
                            fails.append((T, ch, k, a, val, bnd))
            print(
                f"  n={B}: {cnt} Fälle in {time.time()-t0:.1f}s | min_val={worst_val:.5g} | "
                f"min_exakte_Schranke={worst_bnd:.5g} | Verstöße(<-0.5)={len(fails)}",
                flush=True,
            )
            for f in fails:
                print(f"    VERSTOSS: T={f[0]} ch={f[1]} k={f[2]} a={f[3]} val={f[4]:.5g} bnd={f[5]:.5g}", flush=True)

    # Gegenprobe außerhalb des Bereichs: n = 8, k = 2, a = 0 (n + 2a = 3k + 2)
    T_ctrl = (((0, 1), (2, 3)), ((4, 5), (6, 7)))
    m_ctrl = build_model(T_ctrl, [1] * 8, step=(0, 1), add_f1=True, add_f2=True)
    v_ctrl, b_ctrl = run_objective(m_ctrl, [1] * 8, 2, 0, step=(0, 1))
    print(f"\nGegenprobe K1+F1+F2 unterhalb Grenze (n=8, k=2, a=0): val={v_ctrl:.5g}, exakte Schranke={b_ctrl:.5g}")


if __name__ == "__main__":
    main()
