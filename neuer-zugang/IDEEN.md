# Ideen von null an

Geschrieben am 23.12.2026, bevor `STATUS.md`, `versuche/` oder ein Beweisordner gelesen wurde (gelesen waren nur `CLAUDE.md`,
`PROTOKOLL.md`, `ZIEL.md`). Alles hier ist Ideenskizze, nichts ist geprüft.

Bezeichnungen: l_T(x) statt l(x,T), Δ = l_S − l_T, N_k = |A_k(T)|, M_ij = Zahl der x mit l_T = i und l_S = j,
D_k = Σ über A_k(T) von Δ. Zu zeigen: D_k > 0 für 1 ≤ k ≤ (n − 3)/3.

Grundtatsache (Steel): N_k hängt nur von n und k ab, nicht vom Baum. l_S und l_T sind also gleich verteilt.

1. **Umordnen.** A_≤k(T) und A_≤k(S) sind gleich groß, und A_≤k(S) sind die Merkmale mit den kleinsten l_S. Also ist
   R_k := D_0 + … + D_k ≥ 0 für jedes k, ohne jede Rechnung. Die Vermutung sagt: R_k wächst bis k = ⌊(n−3)/3⌋.
2. **Regression zur Mitte / Gibbs.** Aus der Gleichverteilung folgt Σ_x z^{l_T} z^Δ = Σ_x z^{l_T} für jedes z, also
   Σ_k z^k D_k ≥ 0 für z < 1. z = 1 gehört zum Mittelwert von l_T, und der ist n/3 − 2/9 (ungefähr). Das erklärt die Grenze n/3:
   Darunter zieht der Mittelwert l_S nach oben, darüber nach unten.
3. **Kopplung.** l_S ändert sich um höchstens 1, wenn man ein Blatt umfärbt. Gäbe es eine Kopplung von A_(k−1)(T) und A_k(T)
   mit je einer Umfärbung, wäre D_k/N_k fallend. Hindernis: Es gibt lokale Maxima von l_T (Viererblöcke 0011).
4. **Diagonalen.** R_k = Σ |l_S − k − ½| über alle x, für die l_S und l_T auf verschiedenen Seiten von k + ½ liegen.
   Gesucht wäre eine Einbettung, die l_S und l_T beide um 1 erhöht (M_ij ≤ M_(i+1)(j+1) für i ≠ j weit genug unten).
5. **Mittel über alle Blätter.** Induktion, die nicht eine Kirsche entfernt, sondern über das Weglassen jedes Blatts mittelt.
6. **Nullstellen und dritte Momente.** R(z) = Σ R_k z^k hat R(1) = ½ Σ_x Δ². Hätte R nur reelle Nullstellen, läge der größte
   Koeffizient nach Darroch weniger als 1 neben dem Mittelwert R'(1)/R(1), und der ist
   Σ Δ² [ (l_S + l_T)/2 − ½ − Δ/6 ] / Σ Δ², summiert über **alle** 2^n Merkmale. k kommt darin nicht mehr vor.
   Bei Nachbarbäumen ergibt das n/3 − 7/9 (ungefähr), knapp über n/3 − 1.
7. **Zugfolge nach Fitch als gekappte Summe.** Zustände −1, 0, 1, Elternwert = gekappte Summe der Kinder. Fourier-Zerlegung von l_T.
