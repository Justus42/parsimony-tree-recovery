# Gegensuche zu P\*: kein Gegenbeispiel

Stand 23.12.2026, Claude Opus 5.6, Rolle Gegenspieler, Runde 6. **Alles hier ist Rechnung, also Hinweis und kein Beleg** nach Abschnitt 4 des Protokolls. Kein Mathematiker hat geprüft. Eigene Programme, aus `kleine-bloecke/` ist kein Code übernommen.
Gelesen habe ich `kleine-bloecke/BEWEIS.md`, `pruefungen/pr-078.md`, `versuche/m-stern.md` und `gegensuche/BERICHT.md`. Mit dem Thread, der P\* beweisen will, gab es keinen Austausch.

T, S, t = l(x,T), s = l(x,S), W = s − t, Δ(z) = Σ_x z^t(s − t) = (1 − z)H, *Block* = größter gemeinsamer Teilbaum, wie in `kleine-bloecke/BEWEIS.md`.
**P\*:** [z^k](1+2z)^a·Δ > 0 für alle a ≥ 0, k ≥ 1 mit n + 2a ≥ 3k + 3. **Überschuss** e = H'(1)/H(1) − (n − 5)/3. **M** sagt e ≥ 0.

## 1. Ergebnis

1. **Kein Gegenbeispiel zu P\*,** auch keins zur Vermutung selbst (a = 0). Die einzige Ausnahme bleibt die bekannte: vier Kirschen, Größen (2,2,2,2).
2. **Alle Baumpaare mit 8 bis 13 Blättern** erfüllen P\* für alle a und k (außer der Ausnahme), ganz ohne Rückführung auf Blöcke. Für P\* waren Paare aus 10 bis 13 Blöcken bisher nicht vollständig gerechnet.
3. **Viele Blöcke machen es nicht knapper.** Knapp sind nur Paare, bei denen ein Nachbarschritt an drei Kirschen gemacht wird, oder viele solche Schritte weit verstreut. Dichte Umbauten sind weit weg von der Grenze.
4. **Eng wird P\* bei großem a, nicht bei a = 0.** Der enge Fall von P\* ist also M (Abschnitt 4).
5. Der kleinste Überschuss, den ich bei großen Paaren finde, ist **0,2009**, weit über 0. Er wird erst bei Millionen Blättern erreicht.

## 2. Wie knapp ein Paar ist: der Abstand

Mit V = (2n + 6a)/27 sei

    Abstand(a, k) = V · [z^k](1+2z)^aΔ / [z^{k−1}](1+2z)^aH.

P\* verlangt, dass er positiv ist. V ist für große n die Varianz des Exponenten. Dadurch liegen alle Abstände auf derselben Skala wie e, und für a → ∞ mit n + 2a = 3k + 3 geht der Abstand gegen e.

## 3. Was abgesucht ist

### Vollständig: alle Paare, alle a und k (`exhaust.cpp`)

Für jede Form von T alle Bäume S, bis auf Symmetrien von T. Alle Merkmale werden gezählt. P\* für alle a und k auf einmal: endlich viele Linearformen in den Koeffizienten von Δ (`forms.py`, eigene Herleitung im Kopf der Datei).

| n | Formen von T | Bäume S je Form | nicht erfüllt | kleinster Abstand a = 0 | kleinster Überschuss e |
|---|---|---|---|---|---|
| 8 | 4 | 10.395 | nur (2,2,2,2) | – | 0 |
| 9 | 6 | 135.135 | 0 | 0,667 (k = 2) | 1/3 |
| 10 | 11 | 2.027.025 | 0 | 2,037 (k = 2) | 2/15 |
| 11 | 18 | 34.459.425 | 0 | 3,056 (k = 2) | 3/11 |
| 12 | 37 | 654.729.075 | 0 | 0,444 (k = 3) | 4/21 |
| 13 | 66 | 13.749.310.575 | 0 | 1,341 (k = 3) | 31/129 |

Die Werte für e bis n = 11 stimmen mit `versuche/m-stern.md` überein. Die Linearformen werden in Gleitkomma ausgewertet, alles unter 10⁻⁷ wird gemeldet und exakt nachgerechnet. Gemeldet wurde nur (2,2,2,2).

### Gezielte Suche mit mindestens zehn Blöcken (`climb.cpp`)

Für jedes T Abstieg über alle Umhängungen (TBR) von S. Zugelassen sind nur Paare mit **mindestens zehn** Blöcken, denn bis neun ist P\* nachgerechnet. Drei Ziele: Abstand bei a = 0, bei mittlerem a, und e. Starts: zufällige Bäume und zufällig gestörtes T.

| n | Formen von T | verglichene Bäume S | kleinstes e | kleinster Abstand a = 0 | bei mittlerem a |
|---|---|---|---|---|---|
| 14 | alle 135 | 34 Mio. | 0,560 | 2,224 | 0,613 |
| 15 | alle 265 | 42 Mio. | 0,444 | 0,741 | 0,497 |
| 16 | alle 552 | 89 Mio. | 0,219 | 1,267 | 0,245 |
| 17 | alle 1132 | 118 Mio. | 0,224 | 1,912 | 0,250 |
| 18 | 748 zufällige | 94 Mio. | 0,302 | 0,629 | 0,344 |
| 20 | 262 zufällige | 32 Mio. | 0,273 | 1,773 | 0,302 |
| 30 (Stichprobe der Merkmale) | 51 zufällige | 18 Mio. | 0,373 | 0,495 | 0,401 |

Kein Wert ≤ 0. Ab n = 18 ist die Suche dünn: Sie übersieht dort zum Beispiel das Paar mit e = 0,2211 aus dem nächsten Abschnitt.

Bei n = 16 findet die Suche von allein das Paar mit e = 149/681 = 0,2188 aus `versuche/m-stern.md` wieder. Bei n ≤ 12 trifft sie ohne Blockgrenze die vollständigen Werte.

### Zusammengesetzte Paare beliebiger Größe

- `beam.cpp`: baut Paare Blatt für Blatt aus gemeinsamen Verknüpfungen und Nachbarschritten ((P,Q),R) → ((P,R),Q), beliebig geschachtelt, bis 68 Blätter. Ab n = 16 liegt der kleinste Überschuss unter dem des Nachbarbaums und fällt langsam bis 0,2186 (n = 68). 57 beste Paare mit 9 bis 60 Blättern sind exakt nachgerechnet, bei allen gilt P\* für alle a und k.
- `generations.cpp`: dasselbe von 100 bis 10¹² Blättern. Kleinster Wert 0,2014.
- `beam` mit wiederholtem Verdoppeln: der Baustein (c,(c,((c,c),c))) mit Kirschen c, inneres ((c₁,c₂),c₃) → ((c₁,c₃),c₂), gibt im Grenzwert **0,2009**. Nach 45 Verdopplungen ändert sich der Wert nicht mehr (sechs Stellen).
- `edge_beam.cpp`: dieselben Bausteine bis 59 Blätter, aber mit den Abständen bei a = 0, kleinem und mittlerem a. 3,0 Millionen Verknüpfungen, kein Wert ≤ 0. Die 72 knappsten Paare für n ≤ 24, 36 und 48 sind exakt nachgerechnet, bei allen gilt P\* für alle a und k.

`edge_beam` behält weniger Zwischenstände als `beam` und verpasst die etwas knapperen Paare ab n = 16.

Diese Programme decken nur geschachtelte Nachbarschritte ab. Umbauten, die sich verschränken, erfasst nur die Suche davor.

### Große, sehr verschiedene Bäume (`families.py`, Stichprobe)

| Paar (T gegen S), n = 96 | e (Schätzung) |
|---|---|
| Raupe gegen balanciert, und umgekehrt | 0,96 |
| zwei zufällige Bäume | 0,82 |
| gleiche Form, Blätter zufällig vertauscht | 0,79 bis 0,83 |
| zwei weit entfernte Blätter vertauscht | 0,88 bis 0,89 |
| eine Kirsche weit umgehängt | 0,47 |
| an jeder Dreiergruppe einzelner Blätter ein Nachbarschritt | 1,10 bis 1,11 |
| an jeder Dreiergruppe von Kirschen ein Nachbarschritt | 0,23 bis 0,25 |

Sind s und t fast unabhängig, erwartet man 17/18 − 1/6 = 7/9 (Skizze). **Lauter einzelne Blätter sind also der bequeme Fall, Kirschen der knappe.**

## 4. Was das für den Beweis heißt

1. **Der Grundbaustein des knappsten Falls ist immer derselbe:** T = ((c₁,c₂),(c₃,Rest)), S = ((c₁,c₃),(c₂,Rest)) mit drei Kirschen, also der Nachbarbaum (2,2,2,n−6). Er hat bei n = 9 bis 13 den kleinsten Überschuss, bei n = 9 und 12 auch den kleinsten Abstand bei a = 0.
   Am Rand n = 3k + 3 ist für ihn h_k/h_{k−1} = **k/(k − 1)**, exakt gerechnet für k = 2 bis 15 und k = 25. Sein Abstand bei a = 0 ist dort also (2/9)·(k + 1)/(k − 1) und fällt gegen 2/9.
   **Ab zwei solchen Bausteinen wird es etwas knapper,** und zwar auch bei der Vermutung selbst (a = 0), schon ab n = 18. Bisher war das erst bei n = 768 notiert (`versuche/m-stern.md`):

   | n, k (Rand) | Abstand a = 0, Nachbarbaum | Abstand a = 0, bestes zusammengesetztes Paar | dessen e |
   |---|---|---|---|
   | 18, 5 | 0,3333 | 0,3319 | 0,2211 |
   | 36, 11 | 0,2667 | 0,2611 | 0,2204 |
   | 60, 19 | 0,2469 | 0,2411 | 0,2189 |

   Das ist der *relative* Abstand. Der absolute Vorsprung von T ist bei diesen Paaren größer als 2^(k−1)·Cat(k−1), bei n = 18 fast genau doppelt so groß (446 statt 224). Vermutung A aus `rand-ab-k5/BERICHT.md` ist also nicht berührt.
2. **Neue Nachbarschritte brauchen Platz.** Mit mindestens zehn Blöcken ist der kleinste gefundene Überschuss 0,62 (n = 12), 0,56 (n = 14), 0,44 (n = 15), und erst ab n = 16 rund 0,22. Bei 16 passen zum ersten Mal zwei getrennte Nachbarschritte an je drei Kirschen in das Paar.
3. **Fast additiv.** Der Überschuss vieler getrennter Schritte ist fast das gewichtete Mittel der einzelnen. Er sinkt nur durch schwache Kopplung, von 0,2222 auf höchstens 0,2009.
4. **P\* hängt praktisch an M.** Für wachsendes a (bei n + 2a = 3k + 3) fällt der Abstand bei fast allen Paaren ständig und nähert sich e von oben. Bei allen Paaren mit 9 bis 11 Blättern liegen die ersten sieben Werte über e.
   **Als allgemeiner Satz ist das falsch:** Bei n = 12 gibt es ein Paar mit e = 0,78607, dessen Abstand für große a bis 0,78561 fällt (`monotone.py undershoot`). Bei 14 Blättern fand ich Unterschreitungen bis 0,0023. Sie kommen nur bei Paaren mit großem e vor.
   Vorschlag für den Beweis, nur vermutet: erst eine feste Schranke e ≥ δ zeigen, dann den Schritt von e zu endlichem a mit einem Fehler der Ordnung 1/(n + 2a).
5. **Wo ein Gegenbeispiel noch stecken könnte:** ab 14 Blättern bei Umbauten, die sich verschränken und nicht aus Nachbarschritten bestehen. Dort gibt es nur Stichproben. Nach allem, was gerechnet ist, müsste e dafür von 0,20 auf unter 0 fallen.

## 5. Kontrollen

- **Positivkontrolle:** Bei n = 8 meldet `exhaust` genau das Paar (2,2,2,2), zum Beispiel [z³](1+2z)²Δ = 0.
- **Falscher Bereich** n + 2a ≥ 3k + 2: `exhaust` meldet 2, 6 und 11 Paare bei n = 9, 10, 11. Die 4 verschiedenen Δ bei n = 9 und 10 haben alle einen echten Verstoß.
- **Zweiter Weg:** `exact.py` zählt alle Merkmale mit Sankoffs Algorithmus und ganzen Zahlen, `glue_exact.py` rechnet Δ über Teilbäume. Beide stimmen an 60 Zufallspaaren überein. Der kleinste Überschuss 2/15 bei n = 10 und die 72 Paare aus `edge_beam` stimmen mit den schnellen Programmen überein.
- Alle Programme stammen von derselben Sitzung.

## 6. Wiederholen

```
cd gegenbeispiel-p-stern
./run.sh small                # Kontrollen, alle Paare bis 11 Blätter, 20 s
./run.sh all 12               # 1 Minute;  ./run.sh all 13: etwa 45 min in zwei Teilen, 4 Kerne, AVX-512 nötig
F="-O3 -march=native -fopenmp"
python3 shapes.py 16 3 > /tmp/j16; g++ $F climb.cpp -o /tmp/climb;      /tmp/climb 16 0 7 240 10 8 /tmp/j16
g++ $F beam.cpp -o /tmp/beam;                                           /tmp/beam 68 6 160 60
g++ $F -DLONG beam.cpp -o /tmp/beaml;                                   /tmp/beaml 20 6 100 40 45     # Verdoppeln
g++ $F generations.cpp -o /tmp/gen;                                     /tmp/gen 160 12 40 50 1
g++ $F -ffast-math edge_beam.cpp -o /tmp/eb;                            /tmp/eb 60 4 70 60 1 > /tmp/eb60; python3 glue_exact.py pairs /tmp/eb60      # ebenso mit der Ausgabe von beam
python3 families.py 96 5 1;  python3 monotone.py random 1 400;  python3 monotone.py undershoot
```
Ausgaben in `ergebnisse/`.
