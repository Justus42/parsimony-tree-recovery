# Gegensuche zu Behauptung D: Hilft immer ein Umhängen?

Stand 22.12.2026, Claude Opus 5.6, Rolle Gegenspieler, Runde 4. Kein Mathematiker hat geprüft. Alles hier ist Rechnung, also Hinweis und kein
Beleg nach Abschnitt 4 des Protokolls.

**Behauptung D** (`versuche/nachbarweg.md`, Pull Request 23): Für n ≥ 3k + 3 hat jeder Baum S ≠ T durch einmaliges Umhängen eines Teilbaums einen echt
besseren Baum. Gemessen wird E(S) = Σ s − t über A_k(T). Aus D folgt die ganze Vermutung.

## Ergebnis

1. **D ist nicht gefallen.** Kein Gegenbeispiel, weder in den vollständigen Durchläufen noch in der gezielten Suche mit 9 bis 12 Blöcken.
2. **D ist knapp, auch weit weg von T.** Bei (18, 5) gibt es ein S mit E(S) = 2592, das jedes Umhängen höchstens um 32 verbessert.
3. **Regel R hält überall:** Man fasst die größten gemeinsamen Teilbäume von T und S zu Blöcken zusammen. Dann reicht es, **einen einzigen Block** umzuhängen.
   Es gibt dabei in allen vollständig geprüften Fällen auch eine Wahl, die keinen gemeinsamen Split verliert, und eine, die mehr Quartette mit T gemeinsam hat.
4. **Im Grenzfall k → ∞** bei n = 3k + 3 hielt D ebenfalls. In der knappsten gefundenen Familie sinkt der Gewinn mit der Größe, die Abnahmen werden aber schnell kleiner.

*Block*: gemeinsamer Teilbaum von T und S. *Gewinn* von S: E(S) minus dem kleinsten E nach einem Umhängen. Ein Gewinn ≤ 0 widerlegt D. *Normiert* heißt: mal n/|A_k|, damit
verschiedene k vergleichbar sind. Zum Vergleich: Der knappste Nachbarbaum hat normiert im Grenzfall E = 1/32 = 0,031 (`grosse-k/BERICHT.md`).

## 1. Vollständige Durchläufe

`exhaust.cpp` geht für jede Form von T auf m Blöcken und jedes Größenmuster **alle** Bäume S auf den Blöcken und alle ihre Umhängungen durch, in ganzen Zahlen.

**Kontrollen.** Jeder Baum muss genau 2(m − 3)(2m − 7) verschiedene Umhängungen haben, die bekannte Anzahl. Bei n = 3k + 2 findet das Programm genau die
Anzahlen des getrennt geschriebenen Programms aus Pull Request 23: 16 bei 5 Blöcken (11, 3), 76 bei 6 Blöcken (14, 4), 66 bei 7 Blöcken (11, 3).

| Blöcke | (n, k) am Rand | Paare ohne verbesserndes Umhängen |
|---|---|---|
| 5 | (12, 3) | 0 |
| 6 | (15, 4) | 0 |
| 7 | (12, 3), (15, 4), (18, 5) | 0 |
| 8 | (12, 3), (15, 4) | 0 |
| 9 | (12, 3); (18, 5) nur mit neun Zweierblöcken | 0 |
| 6 bis 8, Grenzfall k → ∞ | 6 Blöcke: Größen 1 bis 6, ∞; 7: 1 bis 4, ∞; 8: 1, 2, ∞ | 0 |

Der Grenzfall benutzt die Formel aus `grosse-k/limit.py` und rechnet in Fließkomma. Nicht erfasst sind Umhängungen, die einen Block zerschneiden. Für die Frage „fällt D?“
ist das die sichere Seite: Mehr erlaubte Züge machen D nur leichter.

## 2. Gezielte Suche mit 9 bis 12 Blöcken

`anneal.cpp` sucht zu zufälligem T den Baum S mit dem kleinsten Gewinn. `improve.py` verändert danach T, S und die Größen gemeinsam, solange der Gewinn sinkt.
Bäume S, deren bestes Umhängen direkt T ergibt, sind dabei ausgenommen, sie sind uninteressant. Je Zeile stehen die besten 12 von 12 bis 40 Startmustern.

| Blöcke | (n, k) | kleinster normierter Gewinn | E dieses S, normiert |
|---|---|---|---|
| 9 | (18, 5) | 0,0087 | 0,70 |
| 10 | (18, 5) | 0,0087 (dasselbe Paar, ein Block geteilt) | 0,70 |
| 11 | (21, 6) | 0,0370 | 1,16 |
| 12 | (24, 7) | 0,0339 | 1,05 |
| 9 | k → ∞ | 0,0314 | 0,06 |
| 10 | k → ∞ | 0,0311 | 0,06 |
| 11 | k → ∞ | 0,0368 | 0,99 |

Die Suche ist eine Stichprobe. Bei 11 Blöcken und k → ∞ hat sie die 0,0284 aus Abschnitt 3 nicht gefunden, sie übersieht also knappe Fälle.
Bei (21, 6) hat ein getrennter Lauf (`grow.py`, von `ergebnisse/start9.txt` ausgehend) 0,0321 gefunden.

**Kontrollen.** Die Suche findet die vollständig bestimmten Minima bei (12, 3), (15, 4) und (18, 5) mit 7 und 8 Blöcken wieder. Außerhalb des Bereichs, bei (20, 6), findet sie ein S,
gegen das T gewinnt (E normiert 0,068) und das trotzdem kein Umhängen verbessert. D fällt dort also auch an Stellen, an denen die Vermutung nicht fällt.

**Das knappste Paar**, (18, 5), neun Kirschen:
T = ((5,8),((6,2),(4,((0,1),(3,7))))), S = (0,(((((3,5),(7,8)),4),(1,6)),2)). E(S) = 2592, Gewinn 32. `exhaust.cpp`, `anneal.cpp` und das getrennt geschriebene
`rules_pairs.py` (Python, exakt) stimmen überein.

## 3. Eine Familie, die immer knapper wird

„Leiter“: T ist die Raupe a_1 … a_j X b_j … b_1, S die Raupe aus den Kirschen (a_i b_i) und X. Alle a_i, b_i haben zwei Blätter.

| j | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| Gewinn für k → ∞, X unendlich | 0,0703 | 0,0466 | 0,0316 | 0,0284 | 0,0265 | 0,0254 |

E(S) wächst dabei etwa gleichmäßig um 0,25 je Sprosse. S entfernt sich also immer weiter von T, das beste Umhängen hilft aber kaum. Die Abnahmen zuletzt (0,0032, 0,0019, 0,0011)
sprechen für einen positiven Grenzwert um 0,024. Das ist aus sechs Werten hochgerechnet, nicht bewiesen. Bei endlichem k ist (30, 9) mit j = 7 und X = Kirsche bei 0,0280.

## 4. Welches Umhängen hilft?

`rules.py` zählt für jede Regel die S, bei denen **kein** erlaubtes Umhängen E senkt. „Reduziert“ heißt: T und S haben keine gemeinsame Kirsche aus Blöcken, die Blöcke sind also die
größten gemeinsamen Teilbäume. „Quartett“: vier Blöcke, die in T und im neuen Baum gleich angeordnet sind.

| Regel | 7 Blöcke, (12, 3) | 8 Blöcke, (12, 3) |
|---|---|---|
| irgendein Umhängen (D) | 0 | 0 |
| höchstens zwei Blöcke umhängen | 0 | 0 |
| kein gemeinsamer Split geht verloren | 0 | 0 |
| Zahl der gemeinsamen Quartette steigt | 0 | 0 |
| **R: reduziert, ein Block** | **0** | **0** |
| **R, und kein gemeinsamer Split geht verloren** | **0** | **0** |
| **R, und mehr gemeinsame Quartette** | **0** | **0** |
| ein Block, ohne Reduzieren | 0 | 46 |
| höchstens drei Kanten weit | 0 | 4 |
| neuer gemeinsamer Split | 20 | 100 |
| Umhängen mit den **meisten** gemeinsamen Quartetten | 112 | 2716 |
| R mit den meisten gemeinsamen Quartetten | 148 | 2672 |
| neue gemeinsame Kirsche | 1708 | 11424 |

Bei 6 Blöcken (12, 3), (15, 4) und 7 Blöcken (15, 4), (18, 5) hielten die obere Hälfte und die drei fetten Regeln ebenfalls ohne Ausnahme.

**Regel R weiter geprüft** (`exhaust.cpp` mit `leaf`, vollständig, keine Ausnahme): 5 und 6 Blöcke bis (21, 6), 7 bis (18, 5), 8 bei (12, 3) und (15, 4), 9 bei (12, 3) und bei (18, 5) mit neun Zweierblöcken, Grenzfall k → ∞ mit 6 bis 8 Blöcken wie in Abschnitt 1.
Dazu Stichproben mit 8 bis 10 Blöcken, meist im Grenzfall, ohne Fund. Die Kontrolle bei (11, 3) mit 5 Blöcken gibt 8 Ausnahmen.

**Nutzen für einen Beweis.** Ein einzelner Block ist für die Rechnung ein einzelnes Blatt mit bekannten Zählpolynomen. Aus R folgt D und daraus die Vermutung. Offen ist, *welchen* Block man nimmt und wohin er kommt.
Auf den Zuwachs an Quartetten allein kann man sich nicht stützen, denn der größte Zuwachs hilft oft nicht. Und wegen Abschnitt 3 reicht keine grobe Abschätzung.

## Nachrechnen

Python 3 mit numpy, g++ mit OpenMP. Benutzt `../gegensuche/blocks.py`.

```
cd umhaengen-suche
./run_exhaust.sh all "7 3 n=11" "7 3 n=12" "8 3 n=12"     # Abschnitt 1; letzter Teil: Größen; k = inf:0 ist der Grenzfall
./run_exhaust.sh leaf "7 4 n=15"                          # Regel R
python3 rules.py 7 3 12                                    # Abschnitt 4: Blöcke, k, n
g++ -O3 -march=native -fopenmp-simd -std=c++17 anneal.cpp -o /tmp/anneal
python3 family.py 7 | /tmp/anneal eval                     # Abschnitt 3
./hunt.sh /tmp/anneal                                      # Abschnitt 2, rund 15 min
```
Ausgaben in `ergebnisse/`.
