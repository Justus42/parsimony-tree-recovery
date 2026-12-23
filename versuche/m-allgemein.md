# M für alle Paare: Ansatz ohne S, kein Beweis

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. **M ist nicht bewiesen, die Vermutung auch nicht.** Abschnitt 1 ist behauptet (kurzer Handbeweis). Die Tabellen sind Gleitkomma, also Hinweise. Nichts ist gegengelesen, kein Mathematiker hat geprüft. Programme in `../m-ohne-s/`.
**Die Arbeit ist nicht zu Ende geführt.** Bei der Frage, ob der Ansatz für sehr große Bäume reicht, hat ein Sicherheitsfilter einen Schritt gestoppt. Ich habe ihn nicht wiederholt. Der Rest hier war vorher gerechnet.

Auftrag: M streng, 3R'(1) > (n − 8)R(1), für alle Paare T ≠ S außer (2,2,2,2), ohne Sonderklassen. Bezeichnungen wie in `../ideen-andere-gebiete/BERICHT.md`: t = l(x,T), s = l(x,S), W = s − t, Summen über alle 2^n Merkmale.
**Zum Zweck:** Der Schluss von M und V auf die ganze Vermutung fällt weg, falls V falsch ist. Das meldet Pull Request 145 mit einem Gegenbeispiel bei n = 20 (von mir nicht nachgerechnet). M mit festem Abstand bleibt nützlich für große k (`../ohne-glattheit/BEWEIS.md`).

## 1. Eine kürzere Form von M

> 4·(3R'(1) − (n − 8)R(1)) = Σ (2t + s)·W² − (n − 7/2)·Σ W² = Σ (−3t² + (2n − 7)t)·W.

*Beweis.* In der symmetrischen Form aus dem Bericht ist m·W² − W³/6 = W²·((s+t)/2 − (s−t)/6) = W²(2t + s)/3. Das gibt die erste Gleichung. Aus Σt²W = −Σ m·W² + ⅙ΣW³ folgt −3Σt²W = Σ(2t + s)W², und ΣtW = −½ΣW². ∎

M heißt also: **Gewichtet man Merkmale mit W², dann ist das Mittel von 2t + s größer als n − 7/2.** Mit der rechten Seite heißt M: Für das feste Gewicht −3t² + (2n − 7)t auf den Merkmalen hat T unter allen Bäumen die kleinste gewichtete Länge. An 40 Zufallspaaren exakt nachgerechnet (`check.py`).

## 2. Der Ansatz: S vergessen

Die rechte Seite ist linear in W. Man kann sie nach unten abschätzen, indem man von S nur Eigenschaften benutzt, die für **jeden** Baum gelten. Die Idee stammt aus `../neuer-zugang/`, dort für festes k. Benutzt werden:

1. ΣW = 0 und ΣtW ≤ 0. Außerdem W ≥ 0, wo t = 1 ist.
2. s ist submodular. Wo die Ungleichung für T mit Gleichheit gilt, erbt W sie.
3. Lässt man ein Blatt i weg, ist die Länge das Minimum über seine zwei Farben, und ihr Mittel ist für alle Bäume gleich.
4. Ein Blatt ändert die Länge höchstens um 1.

Das lineare Programm liefert eine Zahl e. **Wäre e ≥ 0 für alle Formen von T bewiesen, folgte M mit ≥, und mit e > 0 das strenge M.** Genauer gilt dann (3R'(1) − (n − 8)R(1))/R(1) ≥ e/2 für jedes S ≠ T.

| n | Formen von T | kleinstes e |
|---|---|---|
| 8 | alle 4 | 0 (vier Kirschen, dort ist M wirklich mit Gleichheit erfüllt) |
| 9 | alle 6 | 2,0 |
| 10 | alle 11 | 0,286 |
| 11 | alle 18 | 1,636 |
| 12 | 4 von 37, die mit den meisten Kirschen | 0,337 |
| 14, 16, 18, 20, 24 | 1, 2, 1, 2, 1, alle nur aus Kirschen | 0,349, 0,264, 0,248, 0,288, 0,205 |

- Ein Verstoß kam nicht vor. Neue Paare sind das bis n = 11 nicht, dort ist M schon ausgezählt. Neu ist, dass so wenige Eigenschaften reichen.
- **Der Spielraum schrumpft** bei Bäumen aus lauter Kirschen. Ob er positiv bleibt, ist offen. n = 32 wurde begonnen, aber nicht fertig.
- Ohne Eigenschaft 2 scheitert es ab n = 10. Weglassen von zwei Blättern statt einem verbessert den knappsten Fall bei n = 10 nicht.

## 3. Woran ein Beweis hängt

**Gesucht wäre eine Formel für die Gewichte der Ungleichungen.** Drei Versuche:

1. *Gewichte, die nur vom örtlichen Bild um zwei Blätter abhängen* (Nachrichten, Abstand, Änderungszahl): In einer ersten Fassung ab n = 6 keine Lösung. Diese Fassung war strenger als nötig, sie nutzte W ≥ 0 bei t = 1 nicht. Kein Gegenbeleg (`tie.py`).
2. *Eine Annahme für kleinere Bäume und nur örtliche Submodularität:* Die Induktionsannahme bringt fast nichts. Auf Blattpaare im Abstand 1 oder 2 beschränkt, wird e bei n = 10 negativ (−2,0). Man braucht Paare von **weit entfernten** Blättern.
3. *Kirsche für Kirsche:* Man zerlegt nach „beide Blätter gleich gefärbt“ und „verschieden gefärbt“ und koppelt nur an der Kirsche. Ein Schritt geht für alle Formen bis n = 10. Alle Schritte hintereinander gehen bis n = 8, bei n = 9 bleiben nach drei Schritten 0,4 bis 0,8 übrig. Hängen die Gewichte nur von der Änderungszahl und der Nachricht an der Kirsche ab, wird e bei Raupen schon ab n = 9 negativ und fällt weiter (−8,3 bei n = 13, Programm nicht im Repo).
   Grund: An einer Kirsche ist die Submodularität für T nie mit Gleichheit erfüllt. Dieses Schema benutzt sie also gar nicht, und ohne sie geht es ab n = 10 nicht.

**Warum entfernte Blätter nötig sind (Überlegung, kein Beweis).** −3t² enthält Produkte weit entfernter Stellen von T. Submodularität liefert solche Produkte, dazu aber immer einen Rest, der wie das Quadrat von (Zahl der einen Farbe minus Zahl der anderen) aussieht. Ihn auszugleichen ist die eigentliche Schwierigkeit.

**Für sehr große n bin ich skeptisch.** Eine Überschlagsrechnung spricht dafür, dass es Funktionen mit den Eigenschaften 1 bis 4 gibt, die keine Bäume sind und die Ungleichung verletzen. Gefunden ist keine: Unter allen W, die nur von t und der Farbverteilung abhängen, ist der kleinste Wert bei n = 32, 64, 128 noch 4,3, 3,9, 3,4 (`macro.py`). Er fällt langsam. Falls der Überschlag stimmt, müsste ein Beweis von M mehr über S benutzen als diese vier Eigenschaften.

## 4. Empfehlung

- Als Beweisweg für alle n so nicht weiterverfolgen, solange die Frage nach großen n offen ist.
- Die Form in Abschnitt 1 behalten. Sie ist exakt und kürzer als die bisherige.
- Für einzelne Formen von T ist das Programm ein schneller Test gegen alle S zugleich. Zu einem Beleg fehlt die exakte Schlussrechnung in ganzen Zahlen.

## 5. Wiederholen

Python 3 mit numpy, scipy, highspy, alles in `../m-ohne-s/`, Ausgaben in `ergebnisse/`.
```
python3 check.py                      # Abschnitt 1 und Eigenschaften 1 bis 4, exakt, wenige Sekunden
python3 one.py 10 1 "" all            # Tabelle, n = 10; n = 11 etwa 2 min
python3 orb.py ; python3 gen.py       # große symmetrische Formen
python3 elim_depth.py 8 6             # Kirsche für Kirsche
python3 macro.py b5 b6 b7             # W nur aus t und Farbverteilung
```
