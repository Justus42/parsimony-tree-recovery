#!/usr/bin/env python3
"""
Schritt 3a: Analyse der dualen Struktur auf Raupen T_n (n = 6, 7, 8, 9) für
J★ mit Endkirsche {0, 1}.
Untersucht:
1. Welche Regelgruppen (1D-Kanten, Submod, F1, F2, Teilmengenverteilungen nach
   Kodemension 0, 1, 2, ...) bei k = 2 und k = 3 nötig sind.
2. Welche dualen Gewichte (insbesondere auf den Teilmengenverteilungen und auf
   F1/F2) aktiv sind und ob ein einfaches Muster in n erkennbar ist.
"""
import sys, itertools, time
sys.path.insert(0, "fremdberichte/2026-12-25-neon-baumeigenschaft")
sys.path.insert(0, "ideenrunde/2-programme")
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from holes_lp import fitch_words, automorphisms
from holes2 import propagate, lead


def build_tagged_model(n, cherry=(0, 1), codim=None, only_means=False, add_sub=True, add_f1=True, add_f2=True):
    """Baut das LP für die n-Blatt-Raupe und merkt sich für jede Zeile Typ & Metadaten."""
    T = 0
    for i in range(1, n):
        T = (T, i)
    B = n
    N = 3 ** B
    P = [3 ** b for b in range(B)]
    t, dig = fitch_words(T, B)
    D = np.array(dig, dtype=np.int8)
    cap = np.minimum((D == 0).sum(0), (D == 1).sum(0))
    gens = automorphisms(T, [1] * B, cherry)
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
    chars = "01*"
    o2s = ["".join(chars[(first[o] // P[b]) % 3] for b in range(B)) for o in range(no)]

    rows, cols, vals, lb, ub, tags = [], [], [], [], [], []
    def add_row(terms, l, u, tag):
        i = len(lb)
        for c_, v_ in terms:
            rows.append(i); cols.append(c_); vals.append(v_)
        lb.append(l); ub.append(u); tags.append(tag)
    def mu(o, j):
        return [(int(off[o] + j - lo[o]), 1.0)] if lo[o] <= j <= hi[o] else []
    def neg(T_):
        return [(c_, -v_) for c_, v_ in T_]
    def mean_terms(o, s):
        return [(int(off[o] + j - lo[o]), float(s * j)) for j in range(lo[o], hi[o] + 1) if j]

    for o in range(no):
        add_row([(int(off[o] + i), 1.0) for i in range(hi[o] - lo[o] + 1)], 1.0, 1.0, ("norm", o))

    # 1D edges
    ids = np.concatenate([np.where(D[b] == 2)[0] + N * b for b in range(B)])
    M = len(ids); pos = np.full(N * B, -1); pos[ids] = np.arange(M)
    v_arr = ids % N; b_arr = ids // N
    maps = []
    for w_, bp, fl in zip(W, BP, flip):
        m = pos[w_[v_arr] + N * np.array(bp)[b_arr]]
        maps.append(np.concatenate([m + fl * M, m + (1 - fl) * M]))
    eo = propagate(2 * M, maps); ne = int(eo.max()) + 1; ef = np.unique(eo, return_index=True)[1]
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
                add_row(T_, 0.0, 0.0, ("edge_eq", bb))
        for j in range(lo[oo], hi[oo] + 1):
            add_row(mu(oo, j) + neg(X(e, j) + X(e2, j)), 0.0, np.inf, ("edge_min", bb))

    # Subset distributions (or means only)
    sub_id = np.zeros(N, int)
    for b_ in range(B):
        sub_id += (D[b_] != 2) * (1 << b_)
    order = np.argsort(sub_id, kind="stable")
    st = np.searchsorted(sub_id[order], np.arange((1 << B) + 1))
    seen = set()
    for R in range(1 << B):
        cnt1 = bin(R).count("1")
        if cnt1 < 2:
            continue
        if codim is not None and cnt1 < B - codim:
            continue
        ws = order[st[R]:st[R + 1]]
        cn = np.bincount(orb[ws]); o_nz = np.nonzero(cn)[0]
        key = (tuple(o_nz), tuple(cn[o_nz]))
        if key in seen:
            continue
        seen.add(key)
        cd = B - cnt1
        if only_means:
            T_ = [term for oo_ in o_nz for term in mean_terms(oo_, cn[oo_])]
            if T_:
                add_row(T_, float(t[ws].sum()), float(t[ws].sum()), ("mean", cd, R))
        else:
            for j in range(int(cap[ws].max()) + 1):
                T_ = [(c_, float(cn[oo_])) for oo_ in o_nz for c_, _ in mu(oo_, j)]
                if T_:
                    r_ = float((t[ws] == j).sum())
                    add_row(T_, r_, r_, ("dist", cd, R, j))

    # Submodularity
    if add_sub:
        s0 = set()
        for p, q in itertools.combinations(range(B), 2):
            base = np.where((D[p] == 0) & (D[q] == 0))[0]
            x = np.sort(np.stack([orb[base], orb[base + P[p] + P[q]]], 1), 1)
            y = np.sort(np.stack([orb[base + P[p]], orb[base + P[q]]], 1), 1)
            for r in np.unique(np.concatenate([x, y], 1), axis=0):
                s0.add(tuple(r))
        for x0, x1, y0, y1 in s0:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 0.0, ("sub",))

    # F1
    if add_f1:
        s1 = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]; ov = orb[vv]
            for a_ in (0, 1):
                b_ = 1 - a_
                oab = orb[vv - (2 - a_) * P[p] - (2 - b_) * P[q]]
                oa_ = orb[vv - (2 - a_) * P[p]]; o_a = orb[vv - (2 - a_) * P[q]]
                ob_ = orb[vv - (2 - b_) * P[p]]; o_b = orb[vv - (2 - b_) * P[q]]
                for l_, r_ in (
                    (np.sort(np.stack([oab, o_a], 1), 1), np.sort(np.stack([oa_, ov], 1), 1)),
                    (np.sort(np.stack([oab, ob_], 1), 1), np.sort(np.stack([o_b, ov], 1), 1)),
                ):
                    for r in np.unique(np.concatenate([l_, r_], 1), axis=0):
                        s1.add(tuple(r))
        for x0, x1, y0, y1 in s1:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 1.0, ("F1", o2s[x0], o2s[x1], o2s[y0], o2s[y1]))

    # F2
    if add_f2:
        s2 = set()
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]; ov = orb[vv]
            for a_ in (0, 1):
                oaa = orb[vv - (2 - a_) * P[p] - (2 - a_) * P[q]]
                oa_ = orb[vv - (2 - a_) * P[p]]; o_a = orb[vv - (2 - a_) * P[q]]
                l_ = np.sort(np.stack([oaa, ov], 1), 1); r_ = np.sort(np.stack([oa_, o_a], 1), 1)
                for r in np.unique(np.concatenate([l_, r_], 1), axis=0):
                    s2.add(tuple(r))
        for x0, x1, y0, y1 in s2:
            T_ = mean_terms(x0, 1) + mean_terms(x1, 1) + mean_terms(y0, -1) + mean_terms(y1, -1)
            if T_:
                add_row(T_, -np.inf, 0.0, ("F2", o2s[x0], o2s[x1], o2s[y0], o2s[y1]))

    A = csr_matrix((vals, (rows, cols)), shape=(len(lb), nv))
    return A, np.array(lb), np.array(ub), tags, nv, no, orb, off, lo, hi, t, D


def solve_and_inspect(n, k, a, model, cherry=(0, 1)):
    A, lb, ub, tags, nv, no, orb, off, lo, hi, t, D = model
    c = lead(D, t, [1] * n, k, a)
    o_ = [b_ for b_ in range(n) if b_ not in cherry]
    m_ = np.where((D[list(cherry)] == 2).all(0))[0]
    c[m_] -= lead(D[np.ix_(o_, m_)], t[m_], [1] * (n - 2), k, a + 1)
    co = [0] * no
    for w in np.nonzero(c)[0]:
        co[orb[w]] += int(c[w])
    const = sum(int(c[w]) * int(t[w]) for w in np.nonzero(c)[0])
    sc = max(1, max(abs(x) for x in co))
    cost = np.zeros(nv)
    for o in range(no):
        for j in range(lo[o], hi[o] + 1):
            cost[off[o] + j - lo[o]] = co[o] * j / sc

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    # Use simplex for n <= 7 to get sparse exact-like vertex duals!
    if nv > 5000:
        h.setOptionValue("solver", "ipm")
        h.setOptionValue("run_crossover", "off")
    A_csc = A.tocsc(); A_csc.sum_duplicates()
    lp = highspy.HighsLp()
    m_, n_ = A_csc.shape
    lp.num_col_ = n_; lp.num_row_ = m_
    lp.col_cost_ = cost; lp.col_lower_ = np.zeros(n_); lp.col_upper_ = np.full(n_, highspy.kHighsInf)
    lp.row_lower_ = np.where(np.isneginf(lb), -highspy.kHighsInf, lb)
    lp.row_upper_ = np.where(np.isposinf(ub), highspy.kHighsInf, ub)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A_csc.indptr; lp.a_matrix_.index_ = A_csc.indices; lp.a_matrix_.value_ = A_csc.data
    h.passModel(lp); h.run(); sol = h.getSolution()
    val = h.getInfo().objective_function_value * sc - const
    y = np.array(sol.row_dual) * sc
    # Summarize active duals by tag type
    summary = {}
    for yi, tg in zip(y, tags):
        if abs(yi) > 1e-4:
            k_tg = tg[0] if tg[0] not in ("dist", "mean") else (tg[0], f"codim={tg[1]}")
            summary[k_tg] = summary.get(k_tg, 0) + 1
    return val, summary, y, tags


def main():
    print("=== Schritt 3a: Kodimensions- und Regelbedarf auf Raupen n = 6, 7, 8, 9 ===", flush=True)
    for k in (2, 3):
        print(f"\n--- k = {k} ---", flush=True)
        for n in (6, 7, 8, 9):
            if k == 3 and n == 9:
                continue
            a = max(0, (3 * k + 4 - n) // 2)
            row_str = []
            for lbl, kw in [
                ("K1", dict(codim=None, only_means=False, add_sub=True, add_f1=False, add_f2=False)),
                ("F1+F2(means,cd2)", dict(codim=2, only_means=True, add_sub=True, add_f1=True, add_f2=True)),
                ("F1+F2(dist,cd2)", dict(codim=2, only_means=False, add_sub=True, add_f1=True, add_f2=True)),
                ("F1+F2(dist,all)", dict(codim=None, only_means=False, add_sub=True, add_f1=True, add_f2=True)),
            ]:
                if n == 9 and lbl == "F1+F2(dist,all)":
                    # already running or slow? let's run cd2 first; for n=9 cd2 has much fewer dist rows
                    pass
                m = build_tagged_model(n, (0, 1), **kw)
                val, summ, _, _ = solve_and_inspect(n, k, a, m)
                row_str.append(f"{lbl}={val:.4g}")
            print(f"  n={n} k={k} a={a} (n+2a={n+2*a}): " + " | ".join(row_str), flush=True)


if __name__ == "__main__":
    main()
