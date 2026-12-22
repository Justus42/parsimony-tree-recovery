# Weg über Nachbarbäume: was gefallen ist und was bleibt

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 3. Alles hier ist gerechnet, nicht geprüft. Der bewiesene Teilfall (Status behauptet) steht in
`nachbarweg/BEWEIS.md`, Programme und Ausgaben in `nachbarweg/`. Die ganze Vermutung ist auf diesem Weg **nicht** bewiesen.

E(S) ist Σ s − t über A_k(T). „Block“ heißt gemeinsamer Teilbaum von T und S. „Umhängen“ heißt: einen Teilbaum abschneiden und woanders ansetzen. Getestet wurden
alle Größenmuster und alle Bäume S auf m Blöcken am Rand n = 3k + 3: m = 5 bis k = 6, m = 6 bis k = 5, m = 7 bis k = 5, m = 8 bis k = 3 (`check_moves.py`).

## Der Plan

S schrittweise zu T umbauen, ohne dass E steigt. Eine gemeinsame Kirsche wird danach zu einem Block. So bleiben n und k gleich, und das bekannte
Problem der Kirschen-Induktion (n − 1 fällt am Rand aus dem Bereich) entfällt. Nötig ist nur ein Schritt, der immer geht.

## Gefallene Zwischenbehauptungen

1. **„Für eine Kirsche {i, j} von T kann man i neben j oder j neben i hängen, ohne E zu erhöhen.“** Hier haben T und S keine gemeinsame Kirsche, und man darf die beste Kirsche wählen.
   Falsch bei n = 12, k = 3 mit 7 Blöcken: T = ((((((0,2),3),4),5),6),1), S = ((0,6),(2,(1,(4,(3,5))))), Größen (2,2,2,1,1,2,2). E(S) = 98, nach den vier
   Schritten 102, 100, 102, 102. Unabhängig nachgezählt (`verify_counterexamples.py`). Mit 7 Blöcken bei (15, 4) und (18, 5) gab es keinen Fall, mit 8 Blöcken bei (12, 3) 110.
2. **Dasselbe im Mittel der beiden Schritte** (wäre leichter zu beweisen): fällt zusätzlich bei n = 15, k = 4 mit 7 Blöcken.
3. **„Zu jedem S ≠ T gibt es einen Nachbarbaum von S, der nicht schlechter ist.“** Falsch bei n = 12, 15 und 18. Beispiel n = 12: E(S) = 120, bester Nachbar von S 122.
   Reine Nachbarschritte reichen als Weg also nicht.
4. **„Es gibt ein Umhängen, das einen gemeinsamen Split dazugewinnt und E nicht erhöht.“** Falsch beim Beispiel aus Punkt 1: bestenfalls 100 statt 98.
   Der bessere Baum (82) liegt nicht erkennbar näher an T.
5. **„R liegt immer im Kegel 𝓒_{n−8}“** (das Werkzeug aus `nachbarweg/BEWEIS.md`, Abschnitt 3). Falsch schon beim Umhängen über einen Weg mit fünf Teilen (2,2,2,2,2) und B = 2
   (n = 12): Die eindeutige Zerlegung nach z^s·I_{max(n−8−3s, 0)} hat Koeffizienten 3, −1, 6. Der negative Term ist klein gegen den ersten, das Vorzeichen von E stimmt trotzdem.
6. **„E wächst, je weiter man einen Teilbaum von seinem Platz wegschiebt.“** Falsch bei n = 12, k = 3: B = 2, Weg (1,1,1,1,6) gibt 106, der letzte Schritt weiter, Weg (1,1,1,1,2,4), gibt 104.
   Nach der nur nachgerechneten Formel (7) in `nachbarweg/BEWEIS.md` heißt das: Einen Teil weiter zu zerlegen, kann E etwas senken.

## Was brauchbar bleibt

- **Behauptung D, nicht gefallen:** *Für n ≥ 3k + 3 hat jedes S ≠ T durch einmaliges Umhängen einen echt besseren Baum.* Kein Gegenbeispiel in allen Mustern oben, bei n = 3k + 2 fällt sie wie
  erwartet. Aus D folgt die ganze Vermutung sofort, auch ohne den Satz über Nachbarbäume: E sinkt bis T. Es fehlt eine Regel, *welches* Umhängen man wählt. Die Punkte 1 und 4 schließen die naheliegenden Regeln aus.
- **Formel für Zerschneiden und neu Verbinden.** T und S entstehen aus denselben zwei Teilen durch je eine Verbindungskante. h, h' ∈ {0, 1} sei, ob die Nachrichten an der Kante
  in T bzw. S entgegengesetzt sind, c die Kosten in beiden Teilen. Weil h und h' nach Kosten gleich verteilt sind, ist
  **Δ(z) = (1 − z)·Σ_{x: h = 1, h' = 0} z^c**. Bei n ≥ 3k + 3 bleibt also zu zeigen, dass diese Anzahlen von k − 1 nach k wachsen.
- **Teilfrage A** in `nachbarweg/BEWEIS.md`, Abschnitt 6: jedes einzelne Umhängen im ganzen Bereich, eine reine Aussage über Koeffizienten, bis k = 7 am Rand nachgerechnet. Der Abstand wächst mit der
  Zahl der Teile stark, ein grober Beweis könnte also genügen. Ein Beweis von A wäre ein sinnvoller nächster Auftrag.
- **Nicht hilfreich war** die Fourier-Zerlegung von z^{t(x)} nach Blattmengen: Für zwei Blätter ist sie (1 − z) mal ein Produkt der bekannten Polynome, aber die Vorzeichen
  der Koeffizienten wechseln auch im Bereich der Vermutung, schon bei k = 1 und weit entfernten Blättern.

## Wiederholen

```
cd nachbarweg
python3 check_theorem.py
python3 verify_counterexamples.py
python3 check_moves.py 7 12 3        # Blöcke, n, k; Ausgaben gesammelt in ergebnisse/check_moves.txt
python3 scan_regraft.py 5            # k, dazu wahlweise n
```
