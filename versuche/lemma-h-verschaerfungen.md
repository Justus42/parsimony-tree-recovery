# Lemma H: welche stärkeren Aussagen gelten, welche nicht

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 5. **Alles nur gerechnet, nichts bewiesen.** Lemma H steht in `sieben-bloecke/BEWEIS.md` (PR 35): Δ(z) = Σ_x z^t(s − t) = (1 − z)·H(z), H hat nichtnegative Koeffizienten.
Die Vermutung sagt, dass die Koeffizienten von H bis k wachsen, solange n ≥ 3k + 3 ist. Gesucht war eine stärkere Aussage, die sich per Induktion beweisen lässt. Gesucht wurde mit Abstieg über zufälliges Umhängen, bis zu 150.000 Baumpaare bei (9, 2) und bis zu 300.000 bei (12, 3) je Aussage.
Beispiele nachzählen: `python3 lemma-h/check_examples.py`.

## Gefallen

Zeile = Zahl der Merkmale mit t = k, sortiert nach s = 0, 1, 2, …

1. **„Unter t = k ist s = k + j mindestens so häufig wie s = k − j“,** einzeln für jedes j oder aufsummiert ab j. Hält in der Suche bei (9, 2), fällt bei (12, 3): Zeile 0, 14, 40, 738, 328, 0, 0. Bei j = 2 stehen 14 gegen 0. Die Summe ist trotzdem 260.
2. **„Für jede Kirsche von T sind die Merkmale mit gleichen Farben auf der Kirsche für sich schon im Plus“,** ebenso die mit verschiedenen Farben. Beide fallen bei (9, 2), mit −2 und −4.
3. **Dasselbe für jede Kirsche von S, gleiche Farben.** Fällt bei (9, 2) mit −12, bei (12, 3) mit −112. Bei *verschiedenen* Farben auf einer Kirsche von S war das Kleinste genau 0, diese Hälfte ist nicht gefallen. Allein hilft sie nicht.
4. **„H ist eine Mischung (nichtnegative Summe) der H von Nachbarbäumen.“** Für Nachbarn mit Teilbaumgrößen a, b, c, d ist H = 2z·X_aX_bX_cX_d. Bis n = 7 stimmt es, ab n = 8 ist es falsch: H ist dort bis auf einen Faktor z(1 + 6z + 3,5z²) für
   T = (0,(((4,((2,3),1)),5),(7,6))), S = (0,(6,(7,(((3,(2,1)),4),5)))). Der Kegel ist etwas zu schmal, die Abweichung wächst mit n.
5. **Induktion über gemeinsame Kirschen.** Entfernt man eine, bleibt Δ_n = Δ_{n−1} + 2zΔ_{n−2}. Der erste Teil liegt am Rand außerhalb des Bereichs, und die Summe beider Teile ist nichts anderes als die Vermutung für Kirschen. Es entsteht keine schwächere Aussage.

## Nicht gefallen: der Schwerpunkt von H

> **Vermutung M.** Für alle T ≠ S ist H'(1)/H(1) ≥ (n − 5)/3. Mit W = s − t heißt das: Σ_x W²·(2t + s − n + 7/2) ≥ 0, Summe über **alle** Merkmale.

- *Herkunft:* H'(1) = (1/6)·Σ W²(3t + W − 3/2) und H(1) = ½·ΣW², weil t und s gleich verteilt sind. In M kommt k nicht mehr vor.
- *Gerechnet:* alle Paare auf höchstens 7 Blöcken ohne gemeinsame Kirsche, bis 6 Blöcke mit allen Größen aus {1, 2, 3, 4, 5, 8, ∞}, bei 7 Blöcken aus {1, 2, 3, ∞} (`python3 lemma-h/mean_of_h.py m`). Kleinster Wert von H'(1)/H(1) − (n − 5)/3:

  | Blöcke | 4 | 5 | 6 | 7 |
  |---|---|---|---|---|
  | kleinster Wert | 0 | 0,133 | 0,203 | 0,222 |

  Immer sind dabei alle Blöcke zwei Blätter groß. Gleichheit gibt es nur bei n = 8, Nachbarbäume mit Größen 2, 2, 2, 2.
- *Bedeutung:* Hält man das Paar auf den Blöcken fest und lässt k mit n = 3k + 3 wachsen, entscheidet nach meiner Rechnung (Integralformel, zweite Ableitung bei q = −1/2, nur skizziert) genau das Vorzeichen in M, ob T gewinnt.
  M mit „>“ ab n = 9 gäbe dann für jede feste Blockzahl alle bis auf endlich viele k. Für die ganze Vermutung reicht M allein nicht.
- *Warum noch kein Beweis:* Umfärben mit der Schranke u − d ≥ n − 4t gibt nur einen Schwerpunkt bei n/4 statt n/3. In der Fourier-Zerlegung ist M eine quadratische Form in den Koeffizienten von t und s, deren Gewichte für weit
  verstreute Blattmengen negativ werden. Eine Induktion müsste das Paar (H(1), H'(1)) beim Entfernen einer Kirsche zugleich kontrollieren.

## Folgerung für das Weitermachen

Der direkte Vergleich über Lemma H ist nicht gefallen, aber keine der einfachen Verschärfungen trägt. M ist der kleinste offene Baustein, der noch für alle Bäume gilt. Fortschritt gab es stattdessen bei der Schranke für alle k: `schranke-4-25k/BEWEIS.md`.
