#!/usr/bin/env python3
"""
Schritt 1: Exakte Nachrechnung des K1-Gegenbeispiels bei n = 6, k = 3, a = 3
(Wert -4 auf der 6-Blatt-Raupe mit Kirsche {0,1}) und Prüfung der verletzten
Baumeigenschaft (E1): G(x°, 0, 1) + G(x°, 1, 0) <= 2 G(x°, *, *) + 2.
"""
import sys
from fractions import Fraction
sys.path.insert(0, "ideenrunde/2-programme")
import numpy as np
from holes_lp import solve, fitch_words, automorphisms, orbits

def main():
    T = (((((0, 1), 2), 3), 4), 5)
    cherry = (0, 1)
    B = 6
    N = 3 ** B
    P = [3 ** b for b in range(B)]
    chars = "01*"
    w2s = lambda w: "".join(chars[(w // P[b]) % 3] for b in range(B))

    val, res, orb, off, lo, hi, t, co, D, const = solve(
        T, [1] * B, cherry, 3, 3, mode="J", sub=True, want=True
    )
    print(f"LP-Minimum in K1 (mit Submodularität), n=6, k=3, a=3: {val:.10f}")

    # Runde alle LP-Variablen auf exakte Viertel (Nenner 4) und prüfe EXAKT in Fraction!
    x_rat = [Fraction(round(v * 4), 4) for v in res.x]
    max_round_err = max(abs(float(xr) - xv) for xr, xv in zip(x_rat, res.x))
    print(f"Maximale Rundungsabweichung auf Nenner 4: {max_round_err:.3e}")
    assert max_round_err < 1e-6, "Lösung liegt nicht auf 1/4-Gitter!"
    assert all(xr >= 0 for xr in x_rat)

    # Exakte Zielwertprüfung in Fraction
    no = len(lo)
    E_orb = []
    for o in range(no):
        probs = [x_rat[off[o] + j - lo[o]] for j in range(lo[o], hi[o] + 1)]
        assert sum(probs) == 1, f"Orbit {o}: Summe != 1"
        E_orb.append(sum(j * probs[j - lo[o]] for j in range(lo[o], hi[o] + 1)))

    exact_obj = sum(Fraction(int(co[o])) * E_orb[o] for o in range(no)) - Fraction(const)
    print(f"Exakter Zielwert (Fraction) des K1-Gegenbeispiels: {exact_obj}")
    assert exact_obj == Fraction(-4)

    # Exakte Prüfung aller K1-Regeln (Teilmengenverteilungen, Submodularität, Kanten-Minimalität)
    # 1. Teilmengenverteilungen
    colored = D != 2
    sid = sum(colored[b] * (1 << b) for b in range(B))
    for R in range(1 << B):
        ws = np.where(sid == R)[0]
        if bin(R).count("1") < 2:
            continue
        max_j = int(np.minimum((D[:, ws] == 0).sum(0), (D[:, ws] == 1).sum(0)).max())
        for j in range(max_j + 1):
            lhs = sum(
                x_rat[off[orb[w]] + j - lo[orb[w]]]
                for w in ws
                if lo[orb[w]] <= j <= hi[orb[w]]
            )
            rhs = Fraction(int((t[ws] == j).sum()))
            assert lhs == rhs, f"Verteilung verletzt bei R={R}, j={j}: {lhs} != {rhs}"
    print("Alle 57 Teilmengenverteilungen (|R| >= 2): EXAKT erfüllt.")

    # 2. Submodularität auf allen Quadraten
    import itertools
    max_sub_viol = Fraction(0)
    for p, q in itertools.combinations(range(B), 2):
        for w in np.where((D[p] == 0) & (D[q] == 0))[0]:
            v = (
                E_orb[orb[w]]
                + E_orb[orb[w + P[p] + P[q]]]
                - E_orb[orb[w + P[p]]]
                - E_orb[orb[w + P[q]]]
            )
            if v > max_sub_viol:
                max_sub_viol = v
    assert max_sub_viol <= 0
    print(f"Submodularität auf allen Quadraten: EXAKT erfüllt (max Überschuss = {max_sub_viol}).")

    # 3. Prüfung von (E1): G(0,1) + G(1,0) <= 2 G(*,*) + 2 auf allen 2D-Flächen
    viols = []
    for p, q in itertools.combinations(range(B), 2):
        for v in np.where((D[p] == 2) & (D[q] == 2))[0]:
            w01 = v - 2 * P[p] - P[q]
            w10 = v - P[p] - 2 * P[q]
            excess = E_orb[orb[w01]] + E_orb[orb[w10]] - 2 * E_orb[orb[v]] - 2
            if excess > 0:
                viols.append((w2s(v), p, q, E_orb[orb[v]], E_orb[orb[w01]], E_orb[orb[w10]], excess))
    print(f"\nVerletzungen von (E1): G(0,1) + G(1,0) <= 2 G(*,*) + 2 : {len(viols)} Wörter")
    for s, p, q, ev, e01, e10, ex in viols:
        print(f"  v={s} (Blätter {p},{q}): E[*]={ev}, E[01]={e01}, E[10]={e10} -> E[01]+E[10] - (2E[*]+2) = +{ex}")

    # 4. Gegenprüfung: (E1) für alle 105 echten Bäume auf n = 6 Blättern
    from holes_lp import alltrees
    trees = alltrees(6)
    for tr in trees:
        cost_tr, _ = fitch_words(tr, 6)
        for p, q in itertools.combinations(range(B), 2):
            vv = np.where((D[p] == 2) & (D[q] == 2))[0]
            lhs = cost_tr[vv - 2 * P[p] - P[q]] + cost_tr[vv - P[p] - 2 * P[q]]
            rhs = 2 * cost_tr[vv] + 2
            assert (lhs <= rhs).all()
    print(f"Gegenprüfung: alle {len(trees)} echten Bäume auf n=6 erfüllen (E1) auf allen 2D-Flächen exakt.")

if __name__ == "__main__":
    main()
