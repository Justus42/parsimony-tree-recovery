# Gegensuche in der Lücke 3k + 3 ≤ n < (25k + 1)/3

Stand 22.12.2026, Claude Opus 5.6, Rolle Gegenspieler. Kein Mathematiker hat geprüft. Alles hier ist Rechnung, also Hinweis und kein
Beleg nach Abschnitt 4 des Protokolls. Aus dem Repo sparklesviii23/solved-conjectures wurde nichts gelesen oder übernommen.

## Ergebnis

1. **Frage 1, Gegenbeispiel zur Vermutung:** keins gefunden.
2. **Frage 2, Baum im Bereich n ≥ 3k + 3, der echt besser ist als der beste Nachbarbaum:** keiner gefunden. Der Weg über
   Nachbarbäume ist damit nicht widerlegt.
3. **Knapp außerhalb ist Frage 2 mit ja beantwortet.** Bei (14, 4) und (17, 5), also n = 3k + 2, gibt es ein T, das alle Nachbarn schlägt
   und trotzdem gegen einen nicht benachbarten Baum verliert. Ein Beweis über Nachbarbäume muss n ≥ 3k + 3 also wirklich benutzen.
4. **Zusatzauftrag:** Die Ungleichung (L), c_(k−1) ≥ N_k, aus `schranke-5k/BEWEIS.md` (Pull Request 10), Abschnitt 4, ist bei (12, 3), (15, 4) und
   (16, 4) **falsch**. (U), P_k > c_(k−1), hielt überall. Satz 1 dort (n ≥ 5k + 3) ist davon nicht berührt.

*Abstand* heißt im Folgenden Σ l(f, T') − Σ l(f, T) über A_k(T). Positiv heißt: T ist besser.

## Verfahren: Blockmuster

Haben T und T' m gemeinsame Teilbäume („Blöcke“) mit n_1, …, n_m Blättern, hängt der Abstand nur ab von den zwei Bäumen auf den
m Blöcken, den Größen und k. Grund: Wie viele Merkmale auf einem Teilbaum welchen Fitch-Zustand und welche Änderungszahl haben, hängt nur
von seiner Größe ab. So lässt sich auch bei großem n exakt zählen. Nachbarbäume sind der Fall m = 4, alle Baumpaare der Fall m = n.

`scan_blocks.py` geht für festes m **alle** Formen von T auf m Blöcken, **alle** Größen mit Summe n und **alle** Bäume T' auf den Blöcken durch. Bei Frage 2
wird für die Form der Blöcke die für ein Gegenbeispiel günstigste genommen: die mit dem größten Abstand zum besten Nachbarn.

## Was durchsucht wurde

### Vollständig

| Bereich | Umfang | Frage 1 | Frage 2 |
|---|---|---|---|
| 5 Blöcke, n = 3k + 3 bis n = 45 | alle Muster | kein Fund | kein Fund |
| 6 Blöcke, n = 9 bis 32, alle k ≥ 2 mit n ≥ 3k + 3, dazu n = 33 und 36 am Rand | alle Muster | kein Fund | kein Fund |
| 7 Blöcke, n = 9 bis 24, alle solchen k, dazu n = 27 und 30 am Rand | alle Muster | kein Fund | kein Fund |
| 8 Blöcke, n = 3k + 3 bis n = 21; k = 4 bei n = 16 bis 18; n = 19 und 20 mit allen solchen k | alle Muster | kein Fund | kein Fund |
| 9 Blöcke, (12, 3) und (15, 4) | alle Muster | kein Fund | kein Fund |
| (12, 3), alle Bäume, ohne Abschneiden | alle 37 Formen, je 654.729.074 Bäume | kein Fund | kein Fund |
| (13, 3), alle Bäume | alle 66 Formen | kein Fund | kein Fund |
| (14, 3), alle Bäume | alle 135 Formen | kein Fund | kein Fund |
| **(15, 4), alle Bäume** | **48 von 265 Formen**, die mit den meisten Symmetrien (mindestens 256), darunter 21 der 45 Formen mit dem knappsten Nachbarn (Abstand 40) | kein Fund | kein Fund |

„Vollständig“ bei m Blöcken heißt: Alle Baumpaare, die sich auf höchstens m gemeinsame Blöcke zurückführen lassen. Paare ohne so viele
Gemeinsamkeiten sind dort nicht erfasst. Für k ≥ 4 sind alle Bäume T' nur bei den genannten Formen von (15, 4) abgedeckt.

### Stichprobe

`far_driver.py`: 60 Muster je Zeile (Raupen, ausgeglichene und zufällige Bäume, meist kleine und ein bis drei große Blöcke), Abstieg über
das Umhängen von Teilbäumen. T und seine Nachbarn sind als Ziel verboten, gesucht ist also der beste **nicht benachbarte** Baum.

| Blöcke | n (immer n = 3k + 3) | Abstiege | Frage 1 und 2 | kleinstes Verhältnis |
|---|---|---|---|---|
| 10 | 15, 18, 21, 30, 45, 60 | je rund 3.000 | kein Fund | 1,38 bis 1,63 |
| 11 | 24, 36 | je rund 670 | kein Fund | 1,50 |

Das sind nur rund 50 Abstiege je Muster bei 10 Blöcken und 11 bei 11 Blöcken, also eine dünne Stichprobe.

`scan_large.py`: 5 Blöcke bei n = 60, 150, 300 und 6 Blöcke bei n = 150, alle Bäume T', aber nur ausgewählte Größen, in Fließkomma. Kein Fund.

## Wie knapp ist es?

- **Frage 2:** *Verhältnis* = Abstand des besten nicht benachbarten Baums durch Abstand des besten Nachbarn. Unter 1 wäre ein Fund. Am Rand
  n = 3k + 3 war das kleinste Verhältnis über alle Blockmuster:

  | n | 9 | 12 | 15 | 18 | 21 | 24 | 27 | 30 | 36 | 45 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | Verhältnis | 1,333 | 1,500 | 1,385 | 1,370 | 1,356 | 1,347 | 1,340 | 1,334 | 1,325 | 1,317 |

  Ab n = 15 kommt es immer vom selben Muster mit 5 Blöcken: T = ((((A,2),1),2'),B), T' = ((A,2'),(2,(B,1))) mit A und B etwa gleich groß.
  6 bis 9 Blöcke ergaben, soweit gerechnet, nichts Knapperes (n = 45 nur mit 5 Blöcken). Für dieses Muster ist das Verhältnis zu den Nachbarn zwischen den Blöcken 1,295 bei n = 150 und 1,288 bei
  n = 600. Der Grenzwert ist vermutlich 9/7, das ist nur abgelesen.
- **Frage 1:** Der kleinste Abstand am Rand gehörte in den großen Fällen zu Nachbarbäumen mit Größen (2, 2, 2, n − 6). n · Abstand / |A_k| war dort 0,038 bei
  n = 60, 0,034 bei n = 150 und 0,033 bei n = 300. Der Abstand bleibt also positiv, wird aber relativ zu |A_k| klein wie 1/n.

## Die zwei Ungleichungen aus Pull Request 10

P_k = Σ (s − k)_+ und N_k = Σ (k − s)_+ über t = k, c_(k−1) = #{t ≤ k − 1, s ≥ k}, mit t = l(f, T), s = l(f, S).

**(L) c_(k−1) ≥ N_k ist falsch**, mit Fitch und mit Menger gleich ausgezählt (`verify_ul.py`):

| (n, k) | T | S | P | c | N |
|---|---|---|---|---|---|
| (12, 3) | ((((((0,1),(2,3)),(6,7)),(8,9)),(10,11)),(4,5)) | (((8,9),(10,11)),((2,3),((4,5),((0,1),(6,7))))) | 80 | 46 | 48 |
| (15, 4) | wie oben, eine Kirsche durch eine Raupe mit 5 Blättern ersetzt | ebenso | 568 | 364 | 368 |
| (16, 4) | Raupe aus acht Kirschen, siehe `ergebnisse/ul_gegenbeispiel.txt` | dort | 1000 | 492 | 496 |

- (12, 3) **vollständig, alle T und S:** (U) gilt immer. (L) fällt bei 2 der 37 Formen, beide aus sechs Kirschen.
- Blockmuster am Rand n = 3k + 3: (L) fällt für k = 3 bis 7 (6 Blöcke), das kleinste c/N steigt von 0,958 auf 0,997. (U) hält für k = 2 bis 9.
- n = 3k + 4: (L) fällt mit 8 Blöcken bei (16, 4). Mit 6 und 7 Blöcken gab es ab n = 3k + 4 keine Verletzung. Mit 8 Blöcken hielt (L) bei
  (17, 4), also n = 3k + 5. Größere k sind dort mit 8 Blöcken nicht gerechnet.
- Das kleinste P/c am Rand war k/(k − 1) für k = 3 bis 9, und zwar bei Nachbarbäumen. Eine abgeschwächte Fassung P > D·c und D·c ≥ N mit einer
  Zahl D zwischen 1 und k/(k − 1) ist nach diesen Zahlen möglich.
- 560 weit entfernte Paare bei n = 18, 20, 21 verletzen nichts (`sample_ul.py`). Die Verletzungen sind selten und stark strukturiert.

## Kontrollen

| Kontrolle | Ergebnis |
|---|---|
| Blockformel gegen direktes Auszählen (Programm aus `nachrechnung/`) | 1.404 zufällige Fälle, n = 6 bis 12, keine Abweichung |
| Bester Nachbar bei günstigster Blockform gegen direktes Auszählen | 324 Fälle, keine Abweichung |
| Positivkontrolle Frage 1: (8, 2), (11, 3), (14, 4), (17, 5) | bessere Bäume werden gefunden |
| Positivkontrolle Frage 2 mit k ≥ 4, knapp außerhalb: (14, 4), (17, 5) | nicht benachbarter Baum mit Abstand −8 gegen +8 beim besten Nachbarn, −48 gegen +32; Fitch und Menger gleich |
| Positivkontrolle (U): (8, 2) | Verletzung wird gefunden |
| `gapsearch.cpp` gegen Aufzählung aller Bäume, n = 7 bis 9 | 138 Läufe, gleiche Anzahlen |
| `gapsearch.cpp` gegen `ul_exhaustive.cpp` (ohne Abschneiden, ohne Symmetrie), (12, 3) | in allen 37 Formen gleicher kleinster Abstand und gleich viele Bäume damit |

`gapsearch.cpp` bricht außerdem ab, wenn T nicht genau mit Abstand 0 oder ein bester Nachbar nicht gefunden wird. Es verwirft einen
angefangenen Baum nur, wenn jede Vervollständigung schlechter als der beste Nachbar sein muss, und nutzt die Symmetrien von T.

**Grenze:** Für (13, 3), (14, 3) und (15, 4) stützt sich „alle Bäume“ auf dieses eine Programm.

## Was offen bleibt

- (15, 4) für die übrigen 217 Formen. Hochgerechnet aus den fertigen Formen sind das grob 10 bis 20 Stunden auf dieser Maschine, weil Formen mit wenig Symmetrie
  länger dauern.
- (18, 5) und größer über alle Bäume: mit diesem Verfahren nicht machbar.

## Wiederholen

Python ab 3.10 mit numpy, g++ mit C++17. Ausgaben in `ergebnisse/`.

```
python3 check_blocks.py
python3 verify_pair.py                          # Positivkontrollen mit Menger
python3 scan_blocks.py 8 14 17 2                # Blöcke, n von, n bis, n − 3k; Kontrolle außerhalb
python3 scan_blocks.py 7 9 24                   # ohne vierte Zahl: alle k ab 2 mit n ≥ 3k + 3
python3 limit_ratio.py
python3 scan_large.py 5 150 1,2,3,4,5,6,7,8,20,21,50
g++ -O3 -march=native -mprefer-vector-width=512 -ffast-math -fopenmp-simd -std=c++17 -o /tmp/far far_search.cpp
python3 far_driver.py /tmp/far 2 2 30 60 10 30  # Prozesse, Sekunden, Startwert, Muster, Blöcke, n
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/gs gapsearch.cpp
python3 check_gapsearch.py /tmp/gs
./run_gapsearch.sh /tmp/gs 13 3 8 4             # (15, 4): je Form 1 bis 2 Minuten bei hoher Symmetrie, sonst länger
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/ul ul_exhaustive.cpp
python3 ../nachrechnung/shapes.py 12 3 | /tmp/ul 4
python3 scan_ul.py 6 9 24 3 ; python3 verify_ul.py ; python3 sample_ul.py 18 400 1
```
