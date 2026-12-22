# Nachrechnung der Vorarbeit aus `ZIEL.md`

Stand 22.12.2026, Claude Opus 5.6. Neu geschrieben, ohne `vorarbeit/tests.py` zu öffnen. `vorarbeit/ergebnis.txt` wurde erst nach
dem Commit der eigenen Ergebnisse (ba6e41d) gelesen. Kein Mathematiker hat geprüft. Nichts hier hat den Status „geprüft“ nach
Abschnitt 4 des Protokolls: Es sind Rechnungen, keine Lean-Beweise.

## Ergebnis

| Behauptung aus `ZIEL.md` | Befund | Umfang |
|---|---|---|
| 1. Polynomformel für Nachbarbäume | **bestätigt** | Direkt ausgezählt: alle Baumformen, inneren Kanten, beide NNI-Schritte und alle k für n = 4 bis 13, 14.670 Vergleiche, 0 Abweichungen. Exakt über Zustandszählung: alle Größenmuster und k bis n = 60, 590.501 Fälle, 0 Abweichungen |
| 2a. 24.735 Größenmuster bis n = 60, T gewinnt im ganzen Bereich | **bestätigt** | Alle 24.735 Muster, 364.849 Fälle (Muster, k), exakte ganze Zahlen, ohne die Formel vorauszusetzen |
| 2b. Für jedes n von 6 bis 60 scheitert ein Muster bei k = ⌊(n − 3)/3⌋ + 1 | **bestätigt** | Für jedes dieser n ist mindestens ein Nachbarbaum sogar echt besser, nicht nur gleich gut |
| 3. Kein mindestens so guter Baum bei (9, 2), (12, 3), (13, 3), (15, 4), wohl aber bei (8, 2) | **bestätigt**, für die ersten drei Paare stärker als behauptet | (9, 2), (12, 3), (13, 3): vollständige Suche über alle T und alle T'. (15, 4): nur Stichprobe |

**Kein Gegenbeispiel gefunden.** Die Vermutung stimmt laut vollständiger Suche für alle n von 6 bis 14 und alle k ≤ (n − 3)/3.

**Nicht nachgeprüft:** die Herkunft der Formel aus Fischers Beweis von Satz 3 und die genauen Stichprobenzahlen der Vorarbeit
(219 Fälle, rund 175.000 Vergleiche). Letztere stehen so in `ergebnis.txt`, hängen aber von deren Zufallsauswahl ab.

## Definitionen

- Ungewurzelte binäre Bäume mit festen Blattnamen. Gleichheit wird über die Menge der Splits entschieden.
- A_k(T): alle Abbildungen X → {0, 1} mit **genau** k Änderungen, jede einmal. f und das vertauschte Merkmal zählen beide. Nur so
  stimmt der Faktor 2 in der Formel. Zählt man beide als eines, halbieren sich alle Summen, und der Vergleich bleibt gleich.
- T läuft über alle Baumformen, T' über alle beschrifteten Bäume. Das genügt, weil Umbenennen der Blätter nichts ändert.

## Verfahren und Positivkontrollen

1. `check_counting.py`: Die Änderungszahl nach Fitch stimmt mit der Definition (Minimum über alle Fortsetzungen) und mit der größten
   Zahl kantendisjunkter Wege (Menger) überein, für alle Baumformen und Merkmale mit n = 4 bis 8. Auch |A_k| und die Zahl der Bäume
   stimmen mit den bekannten Formeln.
2. `check_nni_formula.py`: Formel gegen direktes Auszählen.
3. `check_nni_range.py`: zählt für Teilbäume mit m Blättern, wie viele Merkmale welchen Fitch-Zustand und welche Änderungszahl haben.
   Für jede Aufteilung m = i + (m − i) kommt dasselbe heraus, also hängt es nur von m ab, nicht von der Form (Induktion, bis m = 57
   gerechnet). Daraus folgt der exakte Vergleich an jeder inneren Kante.
4. `check_all_trees_small.py`: jedes T gegen jeden Baum, n = 6 bis 9. Findet bei (8, 2) zwei bessere Bäume für die Form mit vier
   Kirschen.
5. `bnb.cpp`, `run_bnb.py`: vollständige Suche mit Abschneiden. Ein angefangener Baum wird nur verworfen, wenn jede Vervollständigung
   schlechter als T sein muss. Kontrollen: findet bei (8, 2) die zwei besseren Bäume, liefert für n = 6 bis 9 in allen 46 Fällen
   dieselben Anzahlen wie Punkt 4, und trifft in jedem Lauf T selbst genau einmal.
6. `local_search.cpp`, `run_local_search.py`: Stichprobe mit Abstieg über das Umhängen von Teilbäumen. Kontrollen: findet Bäume bei
   (8, 2) und (14, 4).

## Suche über alle Bäume, im Bereich k ≤ (n − 3)/3

| (n, k) | Art | Baumformen T | Mindestens so gute T' |
|---|---|---|---|
| n = 6 bis 11, alle k im Bereich | vollständig | alle | 0 |
| (12, 1), (12, 2), (12, 3) | vollständig | alle 37 | 0 |
| (13, 1), (13, 2), (13, 3) | vollständig | alle 66 | 0 |
| (14, 1), (14, 2), (14, 3) | vollständig | alle 135 | 0 |
| (15, 4) | Stichprobe, 2,4 Mrd. bewertete Bäume (mit Wiederholungen) | alle 265 | 0 |
| (16, 4) | Stichprobe, 0,5 Mrd. | 48 von 552 | 0 |
| (18, 5) | Stichprobe, 0,3 Mrd. | 40 von 2.410 | 0 |

Einschränkung: Für n = 10 bis 14 stützt sich „vollständig“ auf ein einziges Programm (`bnb.cpp`), das nur bis n = 9 gegen ein zweites
abgeglichen ist.

## Beobachtung, nur ein Hinweis

Im Bereich der Vermutung war der beste Baum ungleich T immer genau so gut wie der beste **Nachbarbaum**: sicher für n = 6 bis 9
(vollständig), in der Stichprobe für alle untersuchten T bei (12, 3), (15, 4), (16, 4) und (18, 5). Träfe das immer zu, folgte die
ganze Vermutung aus dem Fall der Nachbarbäume. Außerhalb des Bereichs ist es falsch, zum Beispiel bei (7, 2): Dort gewinnt eine
Baumform gegen alle Nachbarn und hat trotzdem 12 gleich gute Konkurrenten.

## Wiederholen

Python ab 3.10, g++ mit C++17, 4 Kerne. Ausgaben liegen in `ergebnisse/`.

```
python3 check_counting.py
python3 check_nni_formula.py 13
python3 check_nni_range.py 60
python3 check_all_trees_small.py 9
g++ -O3 -march=native -std=c++17 -o /tmp/bnb bnb.cpp
python3 check_bnb_against_enumeration.py /tmp/bnb
python3 run_bnb.py /tmp/bnb 13 3                     # 1 min; 14 3: 6,5 min
g++ -O3 -march=native -std=c++17 -o /tmp/ls local_search.cpp
python3 run_local_search.py /tmp/ls 8 2 0 1 1        # n k Formen(0 = alle) Sekunden Startwert
python3 run_local_search.py /tmp/ls 14 4 20 3 1
python3 run_local_search.py /tmp/ls 12 3 0 1 1
python3 run_local_search.py /tmp/ls 15 4 0 2 1
python3 run_local_search.py /tmp/ls 16 4 48 3 2
python3 run_local_search.py /tmp/ls 18 5 40 9 3
```
