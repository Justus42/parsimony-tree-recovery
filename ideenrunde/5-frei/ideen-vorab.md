# Eigene Ideen, vor dem Lesen von versuche/ (Stand 23.12.2026, ungetestet)

Gelesen war bis hier nur lageanalyse/BERICHT.md, Abschnitt 5. Alles hier ist Vermutung oder Rechnung im Kopf.
Schreibweise: d_k = [z^k]Δ(T,S), r_k = Zahl der Färbungen mit Wert k (für alle Bäume gleich).

**F1. Aufsummieren und reelle Nullstellen.** D_k = d_0 + … + d_k ist trivial ≥ 0: l(·,S) und l(·,T) sind gleich verteilt,
und {l_T ≤ k} sammelt gerade die kleinsten Werte von l_T (Umordnung). Genauer
D_k = Σ_{l_T ≤ k} (l_S − k)⁺ + Σ_{l_T > k} (k − l_S)⁺. Außerdem D_n = 0. Die Vermutung heißt dann: D wächst bis k = ⌊n/3⌋ − 1.
Hat D(z) = Δ(z)/(1−z) nur reelle Nullstellen, liegt der Gipfel nach Darroch höchstens eins neben dem Mittelwert
D'(1)/D(1), und die Vermutung schrumpft auf eine einzige Ungleichung zweiten Grades je Paar. Schwächer: D logarithmisch konkav,
dann genügt der Rand k = ⌊n/3⌋ − 1. Umgeht das Hindernis, weil keine Kirsche abgeschnitten wird.
Test: Nullstellen und log-Konkavität von D.

**F2. Andere Basis (Bernstein-Vorzeichen).** Mit z = t(1+t)/2 ist [z^k]Δ = 2^k [t^k] Δ(1+2t)/(1+t)^{k+1}. Entwickle Δ·(1+2t)
in t^j(1+t)^{n+1−j} mit Koeffizienten q_j. Sind die q_j ≥ 0 oder wechseln nur einmal das Vorzeichen, folgen alle k zugleich.
Test: Vorzeichenmuster der q_j.

**F3. Fourier auf dem Würfel.** Die Fitch-Regel ist eine kommutative Algebra mit Eins *, A² = A, B² = B, AB = z. Mit u = A+B,
v = A−B: u² = u+2z, uv = v, v² = u−2z. Daher sind die Fourier-Koeffizienten von z^{l(x,T)} Produkte entlang
disjunkter Wege und hängen nur von den Größen der anhängenden Teilbäume ab. Λ und Δ zerfallen in Stufen |W| = 2, 4, 6, …
Hoffnung: jede Stufe (oder jede Anfangssumme) ist für sich ≥ 0. Test: Stufen einzeln ausrechnen.

**F4. Wo die Bäume uneins sind.** Mit f = l_T − μ, g = l_S − μ wird Λ ≥ 0 zu E[f²(g−f)] ≤ c·E[(f−g)²], c ≈ 17/18.
Symmetrisiert: Unter dem Maß (l_T−l_S)² ist das Mittel von (l_T+l_S)/2 mindestens μ − 17/18. Test: wie weit fällt es, wächst die
Lücke mit n?

**F5. Totale Positivität.** Ist die Matrix M_ab = #{x: l_T = a, l_S = b} total positiv (2×2-Minoren ≥ 0), ist E[l_S | l_T = k]
monoton; ist die Steigung höchstens 1, gibt es nur einen Vorzeichenwechsel. Test: Minoren und Steigung.

**F6. Austauschdynamik.** Ein zufälliges Blatt umfärben ändert l_T um höchstens 1. Schreibe d_k als Fluss dieser Kette
zwischen den Stufen k−1, k, k+1. Test: Ist die mittlere Drift auf der Stufe k linear in k?
