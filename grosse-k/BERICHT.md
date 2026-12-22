# Der Rand n = 3k + 3 für große k

Stand 22.12.2026, Claude Opus 5.6, Rolle Gegenspieler, Runde 3. Kein Mathematiker hat geprüft. Alles hier ist Rechnung oder eine
Herleitung ohne Prüfurteil, also kein Beleg nach Abschnitt 4 des Protokolls.

## Ergebnis

1. **Kein Gegenbeispiel, und kein Anzeichen für eines bei großem k.** Unterscheiden sich T und T' nur in einem begrenzten Teil des Baums, geht
   der relative Vorsprung von T gegen einen festen positiven Wert, nicht gegen null. Der knappste gefundene Fall ist ein Nachbarbaum.
2. **P_k > D·c_(k−1) ≥ N_k mit einem gemeinsamen D ist am Rand falsch.** Bei (n, k) = (210, 69) passt kein D für alle Baumpaare zugleich. Zwei
   getrennt geschriebene Programme zählen dasselbe. T gewinnt dort trotzdem klar, die Vermutung ist nicht berührt.
3. **Folge für die Beweiswege:** Der Weg über ein gemeinsames D kommt nicht bis zum Rand 3k + 3. Der Weg über Nachbarbäume ist nicht
   widerlegt, hat aber wenig Spielraum: Der beste Nicht-Nachbar liegt im Grenzwert nur um den Faktor 9/7 hinter dem besten Nachbarn.

*Abstand* E_k = Σ l(f, T') − Σ l(f, T) über A_k(T). Positiv heißt: T ist besser. P_k, c_(k−1), N_k wie in `schranke-5k/BEWEIS.md`, Abschnitt 4,
also E_k = P_k − N_k.

## 1. Der Grenzwert

**Aufbau.** T und T' entstehen aus zwei Bäumen t, t' auf m Blöcken (gemeinsamen Teilbäumen). Einige Blöcke haben feste Größe, mindestens
einer wächst mit n („unendlich“, ∞). Dann gilt bei n = 3k + 3 für k → ∞

  n · E_k / |A_k| → G,

und G ist ein Bruch, den `limit.py` exakt ausrechnet.

**Herleitung.** Ein Block mit b Blättern hat zwei erzeugende Funktionen: U_b(z) für den Fitch-Zustand {0} und B_b(z) für {0,1}. z zählt die
Änderungen. Es gilt U_(b+1) = U_b + B_b und B_(b+1) = 2z·U_b. Mit S = √(1 + 8z) und L = (1 + S)/2 ist für große b bis auf einen
exponentiell kleineren Teil U_b = L^b/S und B_b = (L − 1)·L^b/S. Also ist Σ_k E_k z^k = f(z)·L(z)^N, mit N = n minus Summe der festen Größen und f(1) = 0.
Die Verteilung zu L^N hat Mittelwert N/3, Varianz 2N/27 und dritte Kumulante −2N/81, ihr Gipfel liegt bei N/3 + 1/6. Mit f(e^x) = f1·x + f2·x² + … folgt
G = (27/2)·(f1·(k − Gipfel) − f2)/2^(Summe der festen Größen). Die Restglieder habe ich nicht abgeschätzt.

**Spielraum.** E_k wechselt das Vorzeichen bei k* = Gipfel + f2/f1. *Spielraum* = k* − k: So weit könnte k noch wachsen, bis T' gewinnt.
Ein Paar mit Spielraum unter 0 würde die Vermutung für große k widerlegen.

**Unabhängige Umbauten addieren sich.** Liegen zwei Umbauten in getrennten Teilen, addieren sich ihre f1 und f2. Der Spielraum der Summe liegt
also zwischen denen der Teile. Kritisch sind nur Umbauten, die sich nicht zerlegen lassen.

**Kontrollen** (`ergebnisse/limit.txt`). Exakte Zahlen für n·E_k/|A_k| gegen den Grenzwert:

| Paar | n = 30 | n = 90 | n = 300 | n = 900 | Grenzwert |
|---|---|---|---|---|---|
| Nachbar mit Teilgrößen (2, 2, 2, ∞) | 0,0464 | 0,0357 | 0,0325 | 0,0317 | 1/32 = 0,03125 |
| 5 Blöcke (∞, 2, ∞, 1, 2) | 0,4366 | 0,3952 | 0,3811 | 0,3770 | 3/8 = 0,375 |

Positivkontrolle: Ein Blatt weniger, n = 3k + 2, verliert T gegen den Nachbarn (2, 2, 2, ∞). Die Formel zeigt das (G = −1/64), die exakten Zahlen auch (n = 899: −0,0158).

## 2. Suche nach kleinem Spielraum

**Vollständig** (`scan_limit.py`): alle t, alle t', alle genannten Größen mit mindestens einem ∞. In Fließkomma, die Minima exakt nachgerechnet.

| Blöcke | Größen | Paare | G ≤ 0 | kleinster Spielraum, Nachbarn | kleinster Spielraum, übrige |
|---|---|---|---|---|---|
| 4 | 1 bis 14, ∞ | 3.390 | keins | 2/9 | – |
| 5 | 1 bis 8, ∞ | 55.818 | keins | 2/9 | 8/27 = 0,2963 |
| 6 | 1 bis 4, ∞ | 258.960 | keins | 2/9 | 8/27 = 0,2963 |
| 7 | 1 bis 4, ∞ | 16.774.880 | keins | 2/9 | 44/189 = 0,2328 |
| 8 | 1, 2, ∞ | 37.854.948 | keins | 2/9 | 517/2286 = 0,2262 |

2/9 = 0,2222 gehört immer zum Nachbarn (2, 2, 2, ∞). Auch bei 2.264 Nachbar-Mustern mit Größen bis 30 ist das der kleinste Wert
(`neighbours_limit.py`), der nächste ist 16/45.

**Der Trend der Nicht-Nachbarn fällt, aber gegen 2/9, nicht gegen 0.** Raupen aus Kirschen mit einem ∞-Block dazwischen geben 0,2328 (6 Kirschen), 0,2282 (7),
0,2252 (8), 0,2233 (9), gesucht mit `limit_search`. Dabei geht G gegen 2/32. Meine Deutung: Das sind zwei fast unabhängige Nachbar-Umbauten an beiden Enden, deshalb G ≈ 2 · 1/32
und Spielraum knapp über 2/9. Bewiesen ist das nicht.

**Stichprobe mit größeren Umbauten** (`limit_search.cpp`, `run_sample.sh`): Zufallsformen, Abstieg durch Umhängen von Teilbäumen.

| Blöcke | Größen | Nachbarn als Ziel | Muster | Abstiege | G ≤ 0 | kleinster Spielraum |
|---|---|---|---|---|---|---|
| 10 | 1, 2, 3, ∞ | erlaubt | 70 | 6187 | keins | 0,2222 |
| 10 | 1, 2, 3, ∞ | verboten | 70 | 5664 | keins | 0,3596 |
| 10 | 2, ∞ | verboten | 70 | 5951 | keins | 0,2963 |
| 11 | 2, ∞ | verboten | 28 | 1344 | keins | 0,2224 |

Das ist eine dünne Stichprobe. Kontrolle: Das Suchprogramm findet das vollständig bestimmte Minimum bei 7 Blöcken (0,232804) wieder.

**Weit verschiedene Bäume** fasst der Grenzwert nicht. Eine Kette aus einem 7-blättrigen Umbau (Abschnitt 4) hat exakt
E_k/|A_k| = 0,5949 bei n = 84 und 0,5956 bei n = 420. Hier wächst der Vorsprung also sogar mit n, gemessen an |A_k|/n.

## 3. Verhältnis zum besten Nachbarn

`ratio_limit.py` vergleicht im Grenzwert den besten Nicht-Nachbarn mit dem besten Nachbarn, die Nachbarn innerhalb der Blöcke eingeschlossen. Durchsucht sind 5 Blöcke
(Größen bis 8, ∞), 6 (bis 6, ∞) und 7 (bis 4, ∞). Das kleinste Verhältnis ist überall **9/7 = 1,286**, bei
t = ((((A,2),B),1),2'), t' = ((A,1),(2,(B,2'))), A und B unendlich, 2 und 2' Kirschen: G = 3/8 gegen 7/24. Bei endlichem n sind es exakt 1,334 (n = 30), 1,317 (45),
1,309 (60) und 1,301 (90), jeweils für die günstigste Form von A und B.

## 4. Kein gemeinsames D am Rand

**Untere Grenze für D.** Für Nachbarbäume ist N_k = c_(k−1): Die Längen auf T und T' unterscheiden sich um höchstens 1, also zählt N_k die Merkmale mit
Längen (k, k − 1) und c_(k−1) die mit (k − 1, k). Weil beide Bäume gleich viele Merkmale jeder Länge haben, sind das gleich viele. Aus D·c_(k−1) ≥ N_k folgt D ≥ 1.

**Obere Grenze für D.** Nimm die Kette aus M Kopien des Umbaus g → h auf je 7 Blättern,
g = ((5,(3,4)),(2,((6,0),1))), h = ((3,1),((5,0),(6,(2,4)))). T ist die Raupe (((g,g),g),…), T' dieselbe mit h. Exakt gezählt, gerundet gezeigt:

| n | P_k/c_(k−1) bei n = 3k + 3 | bei n = 3k + 6 | bei n = 3k + 9 | N_k/c_(k−1) bei n = 3k + 3 |
|---|---|---|---|---|
| 84 | 1,1966 | 1,7927 | 2,5753 | 0,6252 |
| 168 | 1,0333 | 1,3619 | 1,7627 | 0,6538 |
| 189 | 1,0140 | 1,3136 | 1,6751 | 0,6587 |
| **210** | **0,9983** | 1,2746 | 1,6049 | 0,6631 |
| 252 | 0,9739 | 1,2150 | 1,4989 | 0,6705 |
| 420 | 0,9211 | 1,0891 | 1,2799 | 0,6899 |

Bei (210, 69) müsste D also unter 0,9983 und zugleich mindestens 1 sein. **Damit ist auch (U), P_k > c_(k−1), am Rand falsch.** In Runde 2 hatte (U) überall gehalten, aber nur
bei viel kleinerem n.

**Nachbarn auszunehmen hilft nicht.** Bei (252, 83) haben zwei getrennte Nachbar-Umbauten zusammen N_k/c_(k−1) = 0,9932, die Kette hat P_k/c_(k−1) = 0,9739.
**Ein eigenes D je Baumpaar** gibt es immer, wenn T gewinnt. Das hilft aber nicht, denn es sagt dasselbe wie P_k > N_k.

**Gegenprobe.** `verify_chain.py` zählt mit anderer Methode: Kosten als Minimum über alle Färbungen der inneren Knoten, Kette vom anderen Ende her, Rechnung modulo
Primzahlen. Beide Programme stimmen bei (14, 3), (42, 13), (210, 69), (252, 83) und bei beiden Nachbar-Paaren exakt überein.

**Wie weit reicht der Schaden? Nur eine Schätzung.** Nähert man die beiden Längen durch eine zweidimensionale Normalverteilung, versagt (U) für n unter etwa
3k + 0,31·√n. Für das Paar oben sagt sie n ≈ 206 voraus, exakt ist es 210. Danach wäre n ≥ (3 + ε)k für jedes feste ε und großes k **nicht** von diesem Hindernis
betroffen. Jeder feste Zuschlag wie 3k + 6 reicht
danach aber nicht. Bei n = 3k + 6 gibt die Kette 1,0194 für (630, 208) und 0,9906 für (777, 257), hier nur mit einem Programm gezählt (`ergebnisse/u_failure_3k6.txt`).

## Was offen bleibt

- Umbauten mit 9 und mehr Blöcken sind nur als Stichprobe erfasst, unzerlegbare Umbauten beliebiger Größe gar nicht.
- Der Grenzwert sagt nichts über ein bestimmtes endliches k.
- Ein Beweis, dass 2/9 für alle Umbauten die untere Grenze ist, gäbe zusammen mit Restabschätzungen den Rand für große k und begrenzte Umbauten.

## Nachrechnen

Python 3 mit numpy, g++ mit AVX-512 oder ohne `-march=native`. `limit.py` benutzt `../gegensuche/blocks.py`.

```
cd grosse-k
python3 limit.py                                  # Grenzwerte und Kontrollen, 1 s
python3 scan_limit.py 7 0,1,2,3,4                 # Abschnitt 2, 0 steht fuer unendlich, 10 s
python3 neighbours_limit.py
python3 ratio_limit.py 5 0,1,2,3,4,5,6,7,8        # Abschnitt 3
python3 ratio_finite.py
python3 u_failure.py                              # Abschnitt 4 mit Gegenprobe, 80 s
python3 u_failure.py plus6                        # dieselbe Kette bei n = 3k + 6, 6 min
./run_sample.sh                                   # Stichprobe, rund 5 min
python3 cherry_chain.py 8 | ./limit_search 20 1 far   # Raupen aus Kirschen, limit_search vorher uebersetzen
```
Ausgaben in `ergebnisse/`.
