#!/usr/bin/env python3
"""
Schritt 3 (Exakte Nachweise und Bruchpunktanalyse auf Raupen n = 6, 7, 8):
1. Exakte Facettenberechnung (ConvexHull) der 14 gültigen 2D-Flächenmuster PAT
   -> zeigt, dass (F1), (F2), (F3) zusammen mit 1D-Monotonie die vollständige
      Erwartungswert-Hülle in R^9 bilden.
2. Exakte Ganzzahl-Prüfung (Fraction) der 4-zeiligen Dualidentität für
   n = 6, k = 3, a = 3 (Raupe, Kirsche {0,1}) mit Gewichten (6, -18, 6, 6, 6, 5).
3. Test des kirchenlokalen 4-Teilmengen-LPs (X, X-0, X-1, X-01) auf Raupen
   n = 6, 7, 8 für k = 1, 2, 3 -> exakter Bruchpunkt bei n = 8.
"""
import sys
from fractions import Fraction
from math import gcd
from functools import reduce
sys.path.insert(0, "ideenrunde/2-programme")
import numpy as np
import highspy
from scipy.spatial import ConvexHull
from scipy.sparse import csr_matrix
from holes2 import PAT, propagate, lead
from holes_lp import fitch_words, automorphisms


def check_pat_facets():
    print("=== 1. Facetten der 14 2D-Flächenmuster (PAT) in R^8 (relativ zu G(*,*)) ===")
    pts = []
    for p in PAT:
        (c00, c01), (c10, c11) = p[0]
        r0, r1 = p[1]; s0, s1 = p[2]
        pts.append([c00, c01, c10, c11, r0, r1, s0, s1])
    pts = np.array(pts, dtype=float)
    names = ["00", "01", "10", "11", "0*", "1*", "*0", "*1"]
    hull = ConvexHull(pts)
    seen = set()
    for eq in hull.equations:
        nz = [abs(x) for x in eq if abs(x) > 1e-8]
        sc = min(nz)
        for mul in (1, 2, 3, 4, 6):
            cand = [round(x / sc * mul) for x in eq]
            if max(abs(x / sc * mul - c) for x, c in zip(eq, cand)) < 1e-5:
                g = reduce(gcd, [abs(c) for c in cand if c != 0])
                seen.add(tuple(c // g for c in cand))
                break
    # Verifiziere jede Facette exakt ganzzahlig an allen 14 Punkten
    for f in sorted(seen):
        a, b = f[:-1], f[-1]
        vals = [sum(a[i] * int(pts[j, i]) for i in range(8)) + b for j in range(len(PAT))]
        assert max(vals) == 0, f"Facette nicht scharf/gültig: {f}"
        terms = [f"{c:+d}*{nm}" for c, nm in zip(a, names) if c != 0]
        c_star = -sum(a)
        print(f"  {' '.join(terms):28s} (**: {c_star:+d}) <= {-b}")
    print(f"Gesamt: {len(seen)} eindeutige Facetten (4 Monotonie + 4 F1 + 2 F2 + 2 F3).\n")


def verify_n6_exact_identity():
    print("=== 2. Exakte Ganzzahl-Dualidentität für n = 6 (Raupe), k = 3, a = 3 ===")
    T6 = (((((0, 1), 2), 3), 4), 5)
    B = 6; N = 3 ** B; P = [3 ** b for b in range(B)]
    t, dig = fitch_words(T6, B); D = np.array(dig, dtype=np.int8)
    cap = np.minimum((D == 0).sum(0), (D == 1).sum(0))
    full_mask = (D != 2).all(0)
    m_ch = (D[0] == 2) & (D[1] == 2) & (D[2:] != 2).all(0)

    # Zielvektor c für J★(n=6, k=3, a=3)
    c = lead(D, t, [1] * 6, 3, 3)
    c[m_ch] -= lead(D[np.ix_([2, 3, 4, 5], m_ch)], t[m_ch], [1] * 4, 3, 4)
    c_int = np.array([int(x) for x in c], dtype=int)

    # Baue die explizite Dualkombination:
    #   6 * sum_X (G - t) - 18 * sum_{X\01} (G - t)
    # + 6 * sum_{w in X: t=1, w not in {111100,000011}} (G(w) - 1)
    # + 6 * sum_{w in X\01: t=1, cap=1} (1 - G(w))
    # + 6 * sum_{w in {111100,000011}} (G(w) - G(w_ch))
    # + 5 * sum_{v in {**1010,**0110,**1001,**0101}} (2 G(v) + 2 - G(v^01) - G(v^10))
    # + 2 * sum_{w in {000000,111111}} G(w)  - 14 * sum_{w in {**0000,**1111}} G(w)   [G = 0 dort!]
    # Prüfe Koeffizient für Koeffizient auf allen 729 Wörtern!
    lhs = np.zeros(N, dtype=int)
    const_term = 0

    # 6 * mean(X) - 18 * mean(X\01)
    for w in np.where(full_mask)[0]:
        lhs[w] += 6; const_term -= 6 * int(t[w])
    for w in np.where(m_ch)[0]:
        lhs[w] -= 18; const_term += 18 * int(t[w])

    # Wörter mit t = 0 (konstant: G = t = 0)
    for w in np.where(full_mask & (t == 0))[0]:
        lhs[w] += 2
    for w in np.where(m_ch & (t == 0))[0]:
        lhs[w] -= 14

    # 6 * (G(w) - 1) für t=1 in X außer {111100, 000011}, und 6*(G(w)-G(w_ch)) für {111100, 000011}
    for w in np.where(full_mask & (t == 1))[0]:
        w_ch = w + (2 - int(D[0, w])) * P[0] + (2 - int(D[1, w])) * P[1]
        if int(D[0, w]) == int(D[1, w]) and int(cap[w_ch]) == 2 and int(t[w_ch]) == 1:
            # genau {111100, 000011} mit w_ch in {**1100, **0011}
            lhs[w] += 6; lhs[w_ch] -= 6
        else:
            lhs[w] += 6; const_term -= 6

    # 6 * (1 - G(w)) für 3-1-Splits in X\01 (cap = 1, t = 1)
    for w in np.where(m_ch & (t == 1) & (cap == 1))[0]:
        lhs[w] -= 6; const_term += 6

    # 5 * (2 G(v) + 2 - G(v^01) - G(v^10)) für v in X\01 mit t(v) = 2 (Bahn **1010)
    for v in np.where(m_ch & (t == 2))[0]:
        v01 = v - 2 * P[0] - P[1]
        v10 = v - P[0] - 2 * P[1]
        lhs[v] += 10; lhs[v01] -= 5; lhs[v10] -= 5; const_term += 10

    target_const = -sum(int(c_int[w]) * int(t[w]) for w in range(N))
    assert (lhs == c_int).all(), "Koeffizienten stimmen nicht überein!"
    assert const_term == target_const, f"Konstante stimmt nicht: {const_term} != {target_const}"
    print("  Alle 729 Wort-Koeffizienten und Konstante stimmen EXAKT überein!")
    print("  => J★(n=6 Raupe, k=3, a=3) >= 0 folgt in 4 Zeilen aus mean(X), mean(X\\01), 1<=G<=cap, Monotonie und (E1).\n")


def check_cherry_local_breakpoint():
    print("=== 3. Kirchenlokales 4-Teilmengen-LP (X, X-0, X-1, X-01) auf Raupen n = 6, 7, 8 ===")
    for n in (6, 7, 8):
        T = 0
        for i in range(1, n):
            T = (T, i)
        ch = (0, 1); B = n; N = 3 ** B; P = [3 ** b for b in range(B)]
        t, dig = fitch_words(T, B); D = np.array(dig, dtype=np.int8)
        cap = np.minimum((D == 0).sum(0), (D == 1).sum(0))
        gens = automorphisms(T, [1] * B, ch)
        sw = np.array([1, 0, 2])
        W = [sum(sw[D[b]] * P[b] for b in range(B))] + [
            sum(D[b].astype(int) * P[p[b]] for b in range(B)) for p in gens
        ]
        orb = propagate(N, W); no = int(orb.max()) + 1
        first = np.unique(orb, return_index=True)[1]
        lo = (cap[first] > 0).astype(int); hi = cap[first]
        off = np.concatenate([[0], np.cumsum(hi - lo + 1)]); nv = int(off[-1])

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
        def mt(o, s):
            return [(int(off[o] + j - lo[o]), float(s * j)) for j in range(lo[o], hi[o] + 1) if j]

        mask4 = (D[2:] != 2).all(0)
        orbs4 = sorted(set(orb[mask4]))
        for o in orbs4:
            add_row([(int(off[o] + i), 1.0) for i in range(hi[o] - lo[o] + 1)], 1.0, 1.0)
        for b_ in (0, 1):
            seen_e = set()
            for v_ in np.where(mask4 & (D[b_] == 2))[0]:
                ov = orb[v_]; o0 = orb[v_ - 2 * P[b_]]; o1 = orb[v_ - P[b_]]
                key = (ov, min(o0, o1), max(o0, o1))
                if key in seen_e:
                    continue
                seen_e.add(key)
                e0 = nv; nv += int(hi[ov] - lo[ov] + 1)
                e1 = nv; nv += int(hi[ov] - lo[ov] + 1)
                def X(base, j):
                    return [(int(base + j - lo[ov]), 1.0)] if lo[ov] <= j <= hi[ov] else []
                for en, eb in ((o0, e0), (o1, e1)):
                    for j in range(min(lo[ov], lo[en]), max(hi[ov] + 1, hi[en]) + 1):
                        T_ = mu(en, j) + neg(mu(ov, j)) + X(eb, j) + neg(X(eb, j - 1))
                        if T_:
                            add_row(T_, 0.0, 0.0)
                for j in range(lo[ov], hi[ov] + 1):
                    add_row(mu(ov, j) + neg(X(e0, j) + X(e1, j)), 0.0, np.inf)
        seen_v = set()
        for v_ in np.where(mask4 & (D[0] == 2) & (D[1] == 2))[0]:
            ov = orb[v_]
            if ov in seen_v:
                continue
            seen_v.add(ov)
            o00 = orb[v_ - 2 * P[0] - 2 * P[1]]; o11 = orb[v_ - P[0] - P[1]]
            o01 = orb[v_ - 2 * P[0] - P[1]]; o10 = orb[v_ - P[0] - 2 * P[1]]
            o0_ = orb[v_ - 2 * P[0]]; o1_ = orb[v_ - P[0]]
            o_0 = orb[v_ - 2 * P[1]]; o_1 = orb[v_ - P[1]]
            add_row(mt(o00, 1) + mt(o11, 1) + mt(o01, -1) + mt(o10, -1), -np.inf, 0.0)
            for a1, a2, b1, b2 in ((o01, o_0, o0_, ov), (o01, o1_, o_1, ov), (o10, o_1, o1_, ov), (o10, o0_, o_0, ov)):
                add_row(mt(a1, 1) + mt(a2, 1) + mt(b1, -1) + mt(b2, -1), -np.inf, 1.0)
            for a1, b1, b2 in ((o00, o0_, o_0), (o11, o1_, o_1)):
                add_row(mt(a1, 1) + mt(ov, 1) + mt(b1, -1) + mt(b2, -1), -np.inf, 0.0)
            for a1, a2, b1 in ((o0_, o_1, o01), (o1_, o_0, o10)):
                add_row(mt(a1, 1) + mt(a2, 1) + mt(b1, -1) + mt(ov, -1), -np.inf, 0.0)
        sub_id = sum((D[b_] != 2) * (1 << b_) for b_ in range(B))
        for R in ((1 << B) - 1, (1 << B) - 2, (1 << B) - 3, (1 << B) - 4):
            ws = np.where(sub_id == R)[0]
            cn = np.bincount(orb[ws]); o_nz = np.nonzero(cn)[0]
            for j in range(int(cap[ws].max()) + 1):
                T_ = [(c_, float(cn[oo_])) for oo_ in o_nz for c_, _ in mu(oo_, j)]
                if T_:
                    add_row(T_, float((t[ws] == j).sum()), float((t[ws] == j).sum()))
        A = csr_matrix((vals, (rows, cols)), shape=(len(lb), nv)).tocsc()
        A.sum_duplicates()
        out = []
        for k in (1, 2, 3):
            a = max(0, (3 * k + 4 - n) // 2)
            c = lead(D, t, [1] * n, k, a)
            m_ = np.where((D[0] == 2) & (D[1] == 2) & (D[2:] != 2).all(0))[0]
            c[m_] -= lead(D[np.ix_(list(range(2, n)), m_)], t[m_], [1] * (n - 2), k, a + 1)
            co = [0] * no
            for w in np.nonzero(c)[0]:
                co[orb[w]] += int(c[w])
            const = sum(int(c[w]) * int(t[w]) for w in np.nonzero(c)[0])
            sc = max(1, max(abs(x) for x in co))
            cost = np.zeros(nv)
            for o in orbs4:
                for j in range(lo[o], hi[o] + 1):
                    cost[off[o] + j - lo[o]] = co[o] * j / sc
            h = highspy.Highs(); h.setOptionValue("output_flag", False)
            lp = highspy.HighsLp(); lp.num_col_ = nv; lp.num_row_ = len(lb)
            lp.col_cost_ = cost; lp.col_lower_ = np.zeros(nv); lp.col_upper_ = np.full(nv, highspy.kHighsInf)
            lp.row_lower_ = np.where(np.isneginf(lb), -highspy.kHighsInf, lb)
            lp.row_upper_ = np.where(np.isposinf(ub), highspy.kHighsInf, ub)
            lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
            lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices; lp.a_matrix_.value_ = A.data
            h.passModel(lp); h.run()
            val = h.getInfo().objective_function_value * sc - const
            out.append(f"k={k}(a={a}): {val:.4f}")
        print(f"  Raupe n={n}: " + " | ".join(out))


if __name__ == "__main__":
    check_pat_facets()
    verify_n6_exact_identity()
    check_cherry_local_breakpoint()
