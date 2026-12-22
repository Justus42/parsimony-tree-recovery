# Prüfurteil: Vu-Le, „Global parsimony on exact score layers by leaf flips“

**Datum:** 22.12.2026. **Prüfer:** frische Claude-Sitzung (Opus 5.6), am Beweis und am Projekt vorher nicht beteiligt.

**Quelle:** The-Anh Vu-Le, <https://github.com/vltanh/phylogenetics-open-questions>, Commit
`a657f5fb2612fcbbbffa93258edf7d03aa18b4d6`, Ordner `answers/packages/fischer2025-correctness.2-global-flips`
(`docs/paper.tex`, `docs/paper.pdf`, `lean/`, `check.py`). Definitionen: M. Fischer, arXiv 2403.01282v5, Abschnitt 2.1.

## Aussage

Seien T und S verschiedene ungewurzelte binäre Bäume mit denselben n fest benannten Blättern, k ≥ 1 und 3n ≥ 25k + 1.
Sei A_k(T) die Menge aller Merkmale f: X → {a, b} mit l(f, T) = k, jedes einmal gezählt. Dann ist
Σ l(f, T) < Σ l(f, S), summiert über f in A_k(T).

## Urteil

1. **Der Papierbeweis hält.** Ich habe keinen Fehler und keine echte Lücke gefunden. Einige Schritte sind sehr knapp
   aufgeschrieben; sie lassen sich alle elementar ausführen (unten je Schritt).
2. **Status nach Abschnitt 4: noch nicht „geprüft“, sondern „behauptet“.** Es fehlt der vollständige Lean-Beweis. Der
   vorhandene Lean-Teil kennt keine Bäume. Er beweist die Zählung und die Induktion für abstrakte Funktionen und setzt
   die Baum-Eigenschaften voraus.

Umfang: geprüft ist nur der Fall 3n ≥ 25k + 1. Abschnitt 3 des Manuskripts (k = 2, n ≥ 9) und der Zusatz k = 3, n ≥ 21
gehören nicht zum Auftrag; dazu gibt es hier kein Urteil.

## Vergleich mit Fischers Definitionen

| Punkt | Fischer v5 | Manuskript | Ergebnis |
|---|---|---|---|
| Baum | ungewurzelt, innere Knoten Grad 3, Blätter bijektiv benannt | ebenso | gleich |
| Gleichheit | Isomorphie, die jedes Blatt festhält | „distinct“ auf gleichen benannten Blättern, benutzt als verschiedene Split-Mengen | gleichwertig (Buneman) |
| l(f, T) | Minimum der Wechsel über alle Fortsetzungen | „minimum numbers of disagreeing edges over vertex extensions“ | gleich |
| A_k(T) | alle f: X → {a, b} mit l(f, T) = k, also genau k | {x : t(x) = k}, beide Komplemente gezählt | gleich |

Zählt man statt f und Komplement nur eines von beiden, halbiert sich jede Differenz. Das Vorzeichen bleibt gleich.

## Schritt für Schritt

Bezeichnungen: t, s sind die Änderungszahlen auf T, S; P_j = Σ über t(x) = j von max(s − t, 0); G_k = Σ über t(x) = k von
(s − t). Zu zeigen ist G_k > 0. Aus 3n ≥ 25k + 1 folgt n ≥ 9.

| Nr. | Schritt | Befund | Begründung |
|---|---|---|---|
| 1 | Fitch-Regeln, Rechenregel w² = w + 2z | hält | Nachgerechnet: X = X₁X₂ + X₁Y₂ + X₂Y₁, Y = Y₁Y₂ + 2z X₁X₂. Benutzt wird, dass die Farbe außerhalb der Fitch-Menge genau eins mehr kostet. Das folgt per Induktion, im Text nur skizziert. |
| 2 | Verteilung der Änderungszahlen hängt nur von n ab, daraus Gleichung (2) | hält | Jeder gewurzelte Baum liefert wⁿ in einer kommutativen, assoziativen Algebra. Wurzeln auf einer Kante ändert das Minimum nicht. |
| 3 | P_0 = 0 | hält | t = 0 heißt konstantes Merkmal, also s = 0. |
| 4 | P_1 > 0 (ein Split von T fehlt in S) | hält | t = 1 genau dann, wenn das Merkmal ein Split von T ist. Beide Bäume haben 2n − 3 Splits, und die Splits bestimmen den Baum. Also fehlt einer; auf S hat er s ≥ 2. |
| 5 | Ein Blatt umfärben ändert l um höchstens 1 | hält | Dieselbe Fortsetzung weiterbenutzen, nur die Blattkante ändert sich. |
| 6 | Lemma 1, Botschaft am Blatt: eigene Farbe, Gegenfarbe, ∗ entspricht +1, −1, 0 | hält | Folgt aus Schritt 1, Wurzel am Blatt. |
| 7 | Lemma 1, z_a + B_a + 2E_a = 2C_a + E_a | hält | Alle Tripeltypen einzeln durchgegangen; innere Kanten zählen an beiden Enden, Blattkanten liefern genau z_a. |
| 8 | Lemma 1, C_a + D = h + d_b | hält | Jede innere Kante mit Gegenfarben zählt genau einmal, Blattkanten liefern d_b. |
| 9 | Lemma 1, v + h = C_0 + C_1 + D | hält | Wurzel auf einer Blattkante. Jede innere Kante ist Elternkante genau eines Knotens; die Wurzelkosten heben sich mit der Wurzelkante weg. |
| 10 | Lemma 1, 2v − z_a − 2d_a = B_a + E_a ≥ 0 | hält | Folgt aus 7 bis 9 durch Einsetzen. |
| 11 | Lemma 1, u_a > 0 erzwingt B_a > 0 | hält | Sonst ist an jedem Knoten aaa, also das Merkmal konstant. Für diese Aussage (3n ≥ 25k + 1) nicht nötig. |
| 12 | Folgerungen d ≤ 2v und u − d ≥ n − 4v | hält | Summe über beide Farben. Randfall v = 0: jede Umfärbung erhöht, also u − d = n. |
| 13 | Ungleichung (3): G_k ≥ P_k − Σ_{j<k} P_j | hält | Aus (2). Für t < k ist der Beitrag höchstens max(s − t, 0), auch bei s < t. Für t = k ist er genau der Verlust, für t > k ist er ≤ 0. |
| 14 | Lemma 2, untere Schranke (n − 4j − 4)·g je Startmerkmal | hält | u ≥ u − d ≥ n − 4j auf T und g − 1 ≥ 0. Gilt auch, wenn n − 4j − 4 negativ ist. |
| 15 | Lemma 2, Umfärbungen mit gleichem t | hält | Summe der Zuwächse hebt sich paarweise auf. Auch Startpunkte mit s ≤ j sind abgedeckt. |
| 16 | Lemma 2, Umfärbungen nach t = j + 1 | hält | Beitrag genau s(y) − (j + 1), höchstens 2(j + 1) Rückwege nach Lemma 1. |
| 17 | Lemma 2, Umfärbungen nach t = j − 1 | hält | Nur bei wachsendem s positiv, dann r ≥ 3. 2(j − 1 + r) ≤ 2(j + 2)r/3 ist gleichwertig zu 3(j − 1) ≤ (j − 1)r. |
| 18 | Induktion: 2P_{j−1} ≤ P_j und Σ_{i<j} P_i < P_j für j ≤ k | hält | Anfang j = 1 aus 3 und 4. Schritt: 3(n − 4j − 4) − (j + 2) ≥ 12(j + 1) ist genau 3n ≥ 25j + 26 = 25(j + 1) + 1. |
| 19 | Schluss G_k > 0 | hält | 13 und 18. Insbesondere ist A_k(T) nicht leer. |

Knapp aufgeschrieben, aber ohne Folgen: die Fitch-Eigenschaft in Schritt 1, das Rekonstruieren des Baums aus Splits in
Schritt 4 (Standardsatz von Buneman) und n ≥ 3 in Schritt 7. PDF und TeX habe ich nur in der Aussage und stichprobenhaft
im Beweis verglichen; Grundlage dieses Urteils ist die TeX-Datei.

## Eigene Rechnung

Programm: [`vu-le-global-flips.py`](vu-le-global-flips.py), nur aus den Aussagen geschrieben, exakt ganzzahlig.
Das ist ein Hinweis, kein Beleg.

- **Positivkontrolle bestanden:** Für n = 8, k = 2 findet das Programm Paare mit G_2 = −2, dort verliert T also.
- Drei Verfahren für l (Definition mit allen Fortsetzungen, Fitch, Minimalkosten) stimmen auf allen Bäumen mit n = 4 bis 6
  überein.
- Alle Gleichungen von Lemma 1 (Schritte 5 bis 12) gelten für jedes Merkmal: alle Bäume mit n ≤ 7, alle Baumformen mit
  n = 8 und 9, dazu Zufallsbäume mit n = 12, 14, 17.
- Verteilungsgleichheit, Ungleichung (3) und Lemma 2 für alle j: alle Paare bis n = 9 (T bis auf Umbenennen der Blätter,
  810 804 Paare bei n = 9), dazu Zufalls- und Nachbarpaare (NNI) bei n = 12, 14, 17.
- Die Einzelschranken 14 bis 17: alle Paare bis n = 7 und die Paare bei n = 12 und 14.
- Im behaupteten Bereich: k = 1, n = 9 vollständig (kleinste Differenz 2); k = 2, n = 17 Stichprobe (kleinste Differenz 34);
  k = 3, n = 26 an 12 Paaren vollständig ausgezählt (kleinste Differenz 1164). Für k ≥ 4 (n ≥ 34) nicht gerechnet.

Das fremde `check.py` habe ich gelesen und dann ausgeführt. Es läuft durch und meldet −1 bei n = 8 und 1 bei n = 9, je
Komplementpaar einmal gezählt. Das passt zu meinen Werten −2 und 2.

## Was der Lean-Teil beweist

Lokal gebaut mit Lean 4.37.0-rc1 und dem festgelegten Mathlib-Stand: Bau erfolgreich, `Audit.lean` meldet 334 Deklarationen in
Ordnung. `#print axioms` zeigt für `globalBound`, `fromSplits`, `fischer` und `vertex` nur `propext`, `Classical.choice`,
`Quot.sound`. In Bibliothek und `Solution.lean` steht kein `sorry` und kein `native_decide`. Die `sorry` in
`Challenge.lean` sind absichtliche Platzhalter und werden nicht importiert.

Der einschlägige Satz ist `globalBound`: Aus `Pair F t s`, 1 ≤ k und 25k + 1 ≤ 3n folgt 0 < `gap t s k`. Dabei sind
t, s beliebige ganzzahlige Funktionen auf einer beliebigen endlichen Menge und F beliebige Umkehrabbildungen.
**Baum, Merkmal, Fortsetzung, Änderungszahl und Baumgleichheit kommen nicht vor.** Die Aussage lässt sich deshalb nicht
Wort für Wort mit Fischer vergleichen.

| Voraussetzung in Lean | Inhalt | Im Papier bewiesen? |
|---|---|---|
| `Pair.inv` | zweimal Umfärben ist nichts | ja, trivial |
| `Profile.pos`, `Profile.lip` | l ≥ 0, Änderung höchstens 1 | ja, Schritt 5 |
| `Profile.cap`, `Profile.drift` | d ≤ 2v, u − d ≥ n − 4v | ja, Schritt 12 |
| `Pair.base` | t = 0 ⇒ s = 0 | ja, Schritt 3 |
| `Pair.split` | ein Merkmal mit t = 1, s ≥ 2 | ja, Schritt 4 |
| `Pair.equal` | gleiche Verteilung der Änderungszahlen | ja, Schritte 1 und 2 |

`Profile.cap` und `Profile.drift` leitet Lean aus `TreeData` her. Dort stehen die Gleichungen 7 bis 9 und Schritt 11 wieder als
Voraussetzung. In Lean bewiesen sind davon nur die Tabelle je einzelnem Knoten (`vertex`) und die Assoziativität
(`associative`), nicht die Summe über einen Baum. Echte Bäume erfüllen alle Voraussetzungen: Das
folgt aus dem Papier, und die Rechnung bestätigt es für alle Paare bis n = 9. Ein Beispiel in Lean fehlt.

In Lean bewiesen sind also die Schritte 10 und 12 (aus den Gleichungen) sowie 13 bis 19. Nur auf Papier stehen die Schritte
1 bis 9 und 11 für echte Bäume.

## Was bis „geprüft“ fehlt (Abschnitt 4)

| Punkt | Stand |
|---|---|
| 1. Bau in GitHub Actions, ohne `sorry` und `native_decide` | offen; bisher nur lokaler Bau des abstrakten Teils |
| 2. Nur die drei erlaubten Axiome | für den abstrakten Teil erfüllt, für den vollständigen Satz offen |
| 3. Lean-Aussage gleich Klartext und Fischer, Beispiel vorhanden | nicht erfüllt, weil keine Bäume vorkommen |
| 4. Prüfer hat nicht mitgeschrieben | für dieses Urteil erfüllt |

Für den Lean-Beweis nötig sind mindestens:

1. Definitionen von ungewurzeltem binärem Baum mit benannten Blättern, Gleichheit bei festen Blattnamen und l(f, T) als
   Minimum über Fortsetzungen;
2. die fünf Baum-Tatsachen: Schritt 5, Schritt 12 (über 6 bis 10), Schritt 2, Schritt 3 und Schritt 4;
3. der Endsatz für Bäume, der daraus `Pair` baut und `globalBound` anwendet, samt Beispiel.

Schritt 11 und die Split-Trennung (`separate`, `fromSplits`) braucht dieser Fall nicht, sie dienen nur k = 2.

## Einschränkung

Dieses Urteil stammt von einer einzelnen KI-Sitzung. Das Manuskript selbst nennt KI-Agenten als Werkzeug. Ein
gemeinsamer blinder Fleck ist unwahrscheinlich, aber erst der vollständige Lean-Beweis schließt ihn aus.
