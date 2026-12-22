# Ziel und mathematischer Startstand

Version 1.2, Stand 22.12.2026. Alles unter „Vorarbeit“ ist **ungeprüft** und wird in Stufe 0 unabhängig nachgerechnet.

## Begriffe

- **Baum T:** ungewurzelt, binär (innere Knoten haben Grad 3), n Blätter, fest beschriftet mit X = {1, …, n}.
- **Merkmal f:** Abbildung X → {a, b}.
- **Änderungszahl l(f, T):** kleinste Zahl von Kanten mit verschiedenen Enden, wenn man f auf die inneren Knoten fortsetzt.
- **A_k(T):** alle Merkmale mit l(f, T) = k, jedes einmal.
- **T gewinnt gegen T':** Σ l(f, T) < Σ l(f, T'), summiert über f in A_k(T).

## Vermutung

Quelle: Mareike Fischer, arXiv 2403.01282v5, Vermutung 2. Ist 1 ≤ k ≤ (n − 3)/3, dann gewinnt T gegen **jeden** anderen
binären Baum T' mit denselben Blättern. Vermutung 1 dort (k < n/4) ist für k ≥ 2 schwächer.

**Bekannt laut dieser Arbeit:** k = 1 für alle n, k = 2 ab n = 9. Für Nachbarbäume (ein NNI-Schritt), wenn
n > 9k − 11 + sqrt(9k² − 22k + 17), also jedenfalls ab n ≥ 12k. Für n ≥ 8 und passende k nahe n/2 gibt es Nachbarbäume, die besser
sind als T.

## Fremde Teillösungen (behauptet, hier nicht geprüft)

Gefunden am 22.12.2026, Einzelheiten in `literatur/2026-12-22-literaturwache.md`. Beide Repos sind nicht begutachtet.

- **The-Anh Vu-Le**, `vltanh/phylogenetics-open-questions`, Stand a657f5fb, Apache 2.0:
  - Nachbarbäume im ganzen Bereich n ≥ 3k + 3 (Paket `fischer2025-correctness.4-nni-parsimony-bound`).
  - Alle Bäume für k = 1, für k = 2 ab n = 9, für k = 3 ab n = 21 und für **3n ≥ 25k + 1** (Paket `fischer2025-correctness.2-global-flips`).
    Eine frische Sitzung prüft diesen Beweis zuerst.
- **Vlad-Andrei Pomirleanu**, `sparklesviii23/solved-conjectures`, Stand cdf0899d, alle Rechte vorbehalten: k = 3 für alle Bäume ab n = 12,
  teils per Computer. Nur zitieren, nichts übernehmen.

## Hauptziel

T gewinnt gegen jeden anderen Baum auch in der Lücke **3k + 3 ≤ n < (25k + 1)/3 ab k = 4**. Zwischenziel ist eine deutlich bessere Zahl als
25/3, also ein Beweis für n ≥ C·k (plus Rest) mit kleinerem C. Stufe 1 und 2 werden nicht neu bewiesen.

Für die ganze Vermutung fehlen dann noch die kleinen k in geprüfter Form. Bei k = 3 und 12 ≤ n ≤ 20 kennen wir
bisher nur den Beweis von Pomirleanu und die Computersuche von Goloboff und Wilkinson 2018.

## Zweites Ziel (nur falls der Beweis für 3n ≥ 25k + 1 hält)

Wie viele zufällig gezogene Merkmale aus A_k(T) reichen, damit T mit hoher Wahrscheinlichkeit gewinnt? Vorher klären, ob das schon jemand
hat. Goloboff und Wilkinson 2018 nennen dazu Beobachtungen ohne Beweis.

## Vorarbeit (Claude Opus 5.6, 22.12.2026)

Programm `vorarbeit/tests.py`, Ausgabe `vorarbeit/ergebnis.txt`.

**1. Nachbarbäume als Polynomfrage.** Teilt eine innere Kante T in vier Teilbäume mit n_1, …, n_4 Blättern und entsteht T' durch
den NNI-Schritt daran, sei

```
P_m(x) = Σ_j C(m−j−1, j) (2x)^j        P_1 = P_2 = 1,  P_m = P_(m−1) + 2x P_(m−2)
Q = P_(n_1) P_(n_2) P_(n_3) P_(n_4)    q_i = Koeffizient von x^i in Q
Σ l(f, T') − Σ l(f, T) = 2 (q_(k−1) − q_(k−2))     über f in A_k(T)
```

T gewinnt also genau dann, wenn q_(k−1) > q_(k−2). Die Formel folgt aus dem Beweis von Satz 3 bei Fischer. Sie stimmte in 219
von 219 direkt ausgezählten Fällen (n = 4 bis 11).

**2. Grenze bei Nachbarbäumen.** Für alle 24.735 Größenmuster bis n = 60 gilt q_(k−1) > q_(k−2) im ganzen Bereich k ≤ (n − 3)/3.
Für jedes n von 6 bis 60 scheitert mindestens ein Muster schon bei k = ⌊(n − 3)/3⌋ + 1. Die Grenze der Vermutung wäre damit bestmöglich.

**3. Andere Bäume.** Stichproben mit gieriger Suche fanden für (n, k) = (9, 2), (12, 3), (13, 3) und (15, 4) unter rund 175.000
Vergleichen keinen Baum, der mindestens so gut ist wie T. Außerhalb des Bereichs, bei (8, 2), findet dasselbe Programm welche
(Positivkontrolle).

## Erste Ideen

- **Nachbarbäume** (nur falls für Stufe 3 gebraucht, siehe Vu-Le): Die P_m haben vermutlich nur reelle Nullstellen. Dann wäre Q
  log-konkav, und es genügt, die Lage des größten Koeffizienten abzuschätzen. Alternativ Induktion über die Rekursion.
- **Alle Bäume:** Induktion durch Entfernen einer Kirsche. A_k(T) zerfällt in A_k eines Baums mit n − 1 und zwei Kopien von
  A_(k−1) eines Baums mit n − 2 Blättern (Wilde und Fischer; schon Steel 1993, S. 257, und 1989, S. 94–95). Das passt zu n ≥ 3k + 3,
  denn (n − 2) ≥ 3(k − 1) + 3 bleibt erhalten.
  Kritisch ist, dass T' die Kirsche nicht haben muss und n − 1 am Rand zu klein wird.
- **Alle Bäume, schwächer:** n ≥ C·k mit C deutlich unter 25/3. Irgendeine feste Zahl C wäre nicht mehr neu, falls der Beweis von Vu-Le hält.
- **Umformulierung:** l(f, T) ist die größte Zahl kantendisjunkter Wege zwischen a- und b-Blättern (Menger;
  so schon bei Steel 1993, S. 253).
- **Quellen zu Steel:** M. A. Steel, *Distributions on bicoloured binary trees arising from the principle of parsimony*, Discrete Appl. Math. 41
  (1993) 245–261, und *Distributions on bicoloured evolutionary trees*, Dissertation, Massey University, 1989.
- **Warnung:** Von Nachbar zu Nachbar zu gehen reicht nicht. T gewinnt gegen seine Nachbarn, daraus folgt nichts für entfernte Bäume.

## Mögliche Ausbauziele (erst nach Rücksprache mit Justus)

1. Höchstens k statt genau k: folgt durch Summieren aus dem Hauptsatz.
2. Stichproben: seit Version 1.2 das zweite Ziel, siehe oben.
3. Genaue Beschreibung, für welche Bäume es auch bei k > (n − 3)/3 klappt.
4. Vier Zustände wie bei DNA.

Netzwerke sind ausgenommen, daran arbeitet Fischers Gruppe.

## Risiken

- Fischers Gruppe in Greifswald ist der naheliegendste Bearbeiter und nennt die Frage selbst als nächsten Schritt.
- Vu-Le und Pomirleanu haben an denselben Fragen gearbeitet und können die Lücke zuerst schließen.
- Der Schritt von Nachbarbäumen zu allen Bäumen ist vermutlich der schwere Teil.
- Die Vermutung kann falsch sein. Für große n ist sie bei entfernten Bäumen kaum getestet.
