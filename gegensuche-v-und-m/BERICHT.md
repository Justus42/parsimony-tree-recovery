# Gegensuche zu V und M: V ist falsch, M hält

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 8. Auftrag: V aus `../ideen-andere-gebiete/BERICHT.md` widerlegen, dann vor allem M angreifen.
Nicht gegengelesen, kein Mathematiker hat geprüft, nichts steht in Lean. **Für die Hauptvermutung ist das kein Gegenbeispiel.** P⁺ und M gelten bei allen Paaren hier.

## 0. Kurz

| Frage | Ergebnis | Status, Art |
|---|---|---|
| V, also Exponent n − 2 | **falsch** ab n = 20, Stelle K = 1 | widerlegt, exakt mit drei Verfahren gezählt (alle aus dieser Sitzung) |
| V mit Exponent 2n | **falsch** ab n = 28 | widerlegt, exakt gezählt |
| V mit Exponent θ·n, θ fest | **falsch** für jedes θ, sobald n groß ist | behauptet, Formel mit Rechnerbeweis (Abschnitt 1) |
| V mit Exponent n²/4 | kein Verstoß | Stichprobe |
| M | kein Gegenbeispiel, einzige Gleichheit (2,2,2,2) | alle Paare n = 9 bis 11 exakt, darüber Stichproben bis etwa 10⁸ Blätter |
| Geht der Abstand in M mit n gegen 0? | **Als Differenz sieht es nicht so aus.** Kleinster Wert für großes n etwa 0,6017 | vermutet, Rechnung |
| Geht das Verhältnis 3R'(1)/((n−8)R(1)) gegen 1? | **Ja, immer etwa wie 1 + Konstante/n** in allen gerechneten Familien | Rechnung |
| Welche Paare sind am knappsten? | Tausche zwischen drei Kirschen am selben Fleck, für riesige n viele davon dicht verteilt | Rechnung |

**Folge für `../ordnungsprinzip/BERICHT.md`:** Dort steht „V bleibt als Beobachtung richtig und ohne Gegenbeispiel“. Das ist überholt. Die Entscheidung, den Weg über V aufzugeben, wird dadurch nur bestätigt.
In `../ideen-andere-gebiete/BERICHT.md` ist Bemerkung 2 mit einem Exponenten um 2n ebenfalls überholt. Satz 1 dort bleibt als Wenn-dann-Satz richtig, mit V hat er aber eine falsche Voraussetzung.

**Bezeichnungen.** t = l(x,T), s = l(x,S), W = s − t. Δ = Σ_x z^t W = 2z(1−z)R, R = Σ r_j z^j. u² = 1 + 2wu³, z = wu³, F = R·u^{8−n} = Σ F_K w^K.
V(e) heißt: F_K/[w^K]u^e wächst nie mit K. V ist V(n − 2). P⁺ heißt: alle F_K > 0. M heißt: 3R'(1) > (n−8)R(1).
Gemessen wird M mit dem **Abstand**

    M' = (3R'(1) − (n−8)R(1)) / R(1),    also 3R'(1)/((n−8)R(1)) = 1 + M'/(n−8).

M' ist das Dreifache des „Überschusses“ aus `../versuche/m-stern.md` und `../ohne-glattheit/BEWEIS.md`. Der Wert 2/15 dort ist hier 2/5.

## 1. V ist falsch: die wandernde Kirsche

T ist eine Raupe mit den Kirschen {0,1} und {2,3} an den Enden. In S hängt {2,3} am Blatt 0 statt am anderen Ende:

    T = (((((0,1),4),5),…,n−1),(2,3))
    S = ((((0,(2,3)),1),4),5,…,n−1)

**n = 20.** R beginnt mit 16, 224, 1624, 6720, F mit 16, 32, 376. An den Stellen 1 und 2 sind die Quotienten

    F_1/[w^1]u^18 = 32/18 = 16/9 = 1,778    <    F_2/[w^2]u^18 = 376/198 = 188/99 = 1,899.

V verlangt das Gegenteil. Drei Zählungen geben dasselbe:
1. Fitch-Nachrichten von den Blättern her (`vlib.py`),
2. Sankoffs Algorithmus über alle 2^19 Färbungen (`sankoff.py`),
3. größte Zahl kantenfremder Wege zwischen den Farben, für alle Färbungen mit t ≤ 3 (`menger.py`). Es gibt 37, 578 und 4960 Färbungen mit t = 1, 2, 3 und halbe Summen von W von 16, 208, 1400.

**Alle n.** Exakt gerechnet für 9 ≤ n ≤ 250:

    F_0 = n − 4,    F_1 = 2(n − 4),    F_2 = (n³ − 24n² + 224n − 624)/6.

*Warum das für alle n ≥ 9 gilt.* Gleichwertig dazu ist

    r_0 = n − 4,    r_1 = (n − 4)(n − 6),    r_2 = (2n³ − 39n² + 250n − 528)/3.

Jedes weitere Raupenblatt wirkt als feste Matrix auf 27 Zustände (in T die Nachrichten der Raupe und der Kirsche {2,3}, in S die der Raupe, je drei Werte), mal zwei für Anzahl und Summe von W, mal vier für die Potenzen z⁰ bis z³. r_0, r_1, r_2 erfüllen also eine feste lineare Rekursion der Ordnung höchstens 216. Zieht man ein Polynom vom Grad höchstens 3 ab, ist die Ordnung höchstens 220. Ist eine solche Folge 220-mal hintereinander null, bleibt sie null, und geprüft sind 242 Werte.

Es ist [w^2]u^e/[w^1]u^e = (e+4)/2. V(e) bricht deshalb bei K = 1 genau dann, wenn

    e < (n² − 20n + 120)/6 − 8/(n − 4).

Mit e = n − 2 ist das ab n = 20 so, mit e = 2n ab n = 28, mit e = θn für jedes feste θ, sobald n groß ist.

| n | 20 | 30 | 40 | 60 | 90 | 130 |
|---|---|---|---|---|---|---|
| nötiger Exponent (alle K < 40) | 20 | 70 | 154 | 420 | 1070 | 2404 |

Für größere n bricht V auch bei K = 3, 5, …, nie zuerst bei geraden K. P⁺ und M gelten in der Familie (2 ≤ M' ≤ 20/9 für die geprüften n).

*Warum es passiert (Überschlag, kein Beweis).* Hier ist r_j/r_0 etwa (2n)^j/(j+1)!. Dann benimmt sich F_K/[w^K]u^e bei e ~ n wie das K-te Moment einer auf [−1, 1] gleichverteilten Größe: null für ungerade K, 1/(K+1) für gerade. Das kann nicht fallen.

**Wie selten ist das?** (`big.py`, exakt, n = 16 bis 69, K ≤ 30, zwei Läufe)

| Paare | V verletzt | 2n verletzt | n²/4, n²/2, n² | P⁺ oder M verletzt |
|---|---|---|---|---|
| ein Block wandert weit, n ≤ 25 | 200 bis 250 von etwa 6000 | 0 | 0 | 0 |
| ein Block wandert weit, n > 25 | etwa 670 von 4000 | etwa 430 | 0 | 0 |
| stark verschieden, n ≤ 25 | 0 oder 1 von 6700 | 0 | 0 | 0 |
| stark verschieden, n > 25 | 4 bis 7 von 4400 | 0 | 0 | 0 |

Unter n = 20 fand die gezielte Suche keinen Verstoß (`vlow.cpp`). Bei n = 19 ist sie nah dran: F_2/F_1 = 10,26, die Grenze ist 10,5. Dass 20 das kleinste n ist, ist also nur ein Suchbefund.

**Was bleibt.** Ein Exponent der Ordnung n² ist nicht ausgeschlossen. Nach Satz A in `../ordnungsprinzip/BERICHT.md` ist „irgendein Exponent“ unter M aber gleichwertig zu P⁺. Ich sehe darin keinen Gewinn.

## 2. M: vollständige Rechnung

Alle Paare aus einzelnen Blättern, exakt (`allm.cpp`), 643 Millionen zusammen. Kein Verstoß.
Kleinstes M', geordnet nach der Zahl der Kanten von T, deren Aufteilung S nicht hat:

| fehlende Kanten | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| n = 9 | 1,00 | 1,25 | 2,00 | 2,11 | 2,15 | 2,37 | | |
| n = 10 | **0,40** | **0,40** | 1,73 | 1,87 | 1,92 | 1,89 | 1,99 | |
| n = 11 | 0,82 | 1,15 | 1,28 | 1,75 | 1,91 | 1,97 | 1,97 | 2,14 |

Bei n = 8 ist M' = 0 für (2,2,2,2), sonst mindestens 21/11.
Dass M für n ≤ 11 hält, stand schon in `../versuche/m-stern.md`. Das hier ist eine zweite Zählung mit eigenem Programm. Neu ist die Aufteilung nach fehlenden Kanten: **Viele Unterschiede machen M leichter.**

## 3. M: ein einzelner Nachbartausch (exakt)

Für Nachbarbäume mit Blockgrößen d_1, …, d_4 ist

    M' = c(d_1) + c(d_2) + c(d_3) + c(d_4),    c(d) = 2/3 − (−1)^d·d/(2^d − (−1)^d).

| d | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | ∞ |
|---|---|---|---|---|---|---|---|---|---|
| c(d) | 1 | **0** | 1 | 2/5 | 9/11 | 4/7 | 31/43 | 54/85 | 2/3 |

*Herleitung.* R ist ein Produkt X_{d_1}·…·X_{d_4} mit X_{d+1} = X_d + 2zX_{d−1} (`../nachbarweg/BEWEIS.md`). Also ist M' die Summe von c(d) = 2 − d + 3X_d'(1)/X_d(1), und die Rekursion bei z = 1 gibt die Formel. Geprüft für d ≤ 300 und 355 Tausche.

c(d) ist nie negativ und nur für d = 2 null. **Nur Kirschen kosten nichts.** Das erklärt die Ausnahme (2,2,2,2). Der kleinste Wert ab n = 9 ist **2/5** bei (2,2,2,4), n = 10. Für (2,2,2,n−6) geht M' gegen 2/3.

## 4. M: gezielte Suche für größere n

**Wenige kleine Umbauten** (`vex.cpp`, jeder Wert exakt, die Suche ist eine Stichprobe):

| n | 12 | 14 | 16 | 18 | 20 | 24 | 36 | 54 |
|---|---|---|---|---|---|---|---|---|
| kleinstes M' | 0,571 | 0,635 | 0,656 | 0,663 | 0,665 | 0,664 | 0,665 | 0,665 |
| Verhältnis 1 + M'/(n−8) | 1,143 | 1,106 | 1,082 | 1,066 | 1,055 | 1,042 | 1,024 | 1,014 |

Der Wert bei n = 16 ist genau das Paar aus `../versuche/m-stern.md` (3 · 149/681), unabhängig wiedergefunden.

**Sehr viele Umbauten in riesigen Bäumen** (`dense.cpp`, Suche in Gleitkomma). `m-stern.md` fand hier 0,2013 als kleinsten Überschuss, das ist M' = 0,604. **Es geht etwas tiefer.** C sei die Stelle mit drei Kirschen, an der getauscht wird, und einer vierten Kirsche darüber (zusammen 8 Blätter). P = ((C, Kirsche), C) hat 18 Blätter und wird immer wieder verdoppelt:

| n | 36 | 144 | 576 | 2304 | 9216 | 36864 | 147456 | etwa 10⁸ |
|---|---|---|---|---|---|---|---|---|
| M' | 0,6707 | 0,6522 | 0,6319 | 0,6165 | 0,6077 | 0,60379 | 0,60236 | 0,60174 |
| Überschuss M'/3 | 0,2236 | 0,2174 | 0,2106 | 0,2055 | 0,2026 | 0,20126 | 0,20079 | 0,20058 |

Bis n = 147456 ist das mit ganzen Zahlen nachgerechnet (`dense_exact.py`), bei n = 36 zusätzlich durch volle Auszählung von R. Die letzte Spalte ist Gleitkomma.
Suchen mit Bausteinen bis 60 Blätter und sechs Sorten von Umbau endeten viermal zwischen 0,6017 und 0,6033. Das spricht dafür, dass die Zahl sich bei etwa 0,60 einpendelt. **Ein Beweis ist es nicht.** Ein geschickterer Baukasten könnte tiefer kommen.

**Stark verschiedene Bäume** sind nirgends knapp:

| Paare | M' |
|---|---|
| fast keine gemeinsame Kante, gezielt gesucht, n = 12 / 18 / 24 / 32 / 45 (`vmc.cpp`, Stichprobe von 2²¹ Färbungen) | 1,97 / 1,94 / 2,03 / 2,12 / 2,33 |
| n = 24, mindestens 8 bzw. 15 fehlende Kanten | 1,53 / 1,65 |
| zwei unabhängige Zufallsbäume, n = 20 / 60 / 200 / 1000 (`rnd.cpp`, Stichprobe) | 2,74 / 2,48 / 2,37 / 2,33 |

Der Überschlag für unabhängige Bäume ist 7/3. Er passt zu den 7/9 in `../stark-verschieden/BEWEIS.md` (dort als Überschuss).

## 5. Was das für den Beweis von M heißt

1. **Kein Beweis über das Verhältnis.** 3R'(1)/((n−8)R(1)) geht gegen 1. Abschätzungen, die einen festen Faktor verlieren, reichen nicht. Der Schwerpunkt muss bis auf eine Konstante genau getroffen werden.
2. **Als Differenz ist Platz**, etwa 0,6 für großes n. Das ist die Voraussetzung „Überschuss mindestens δ“ in `../ohne-glattheit/BEWEIS.md`. Sie ist hier nicht widerlegt, jedes δ über 0,2005 aber schon.
3. **Der Vorschlag aus `m-stern.md` hält:** M' ≥ 2/5 für alle T ≠ S mit n ≥ 9, Gleichheit nur bei n = 10 (vermutet).
4. **Ein Beweis muss Kirschen genau behandeln.** Nur bei (2,2,2,·) wird es eng. Paare mit vielen fehlenden Kanten auf engem Raum haben M' über 1,5.
5. **Tausche verstärken sich.** Viele Stellen zusammen sind knapper als jede für sich (0,602 gegen 0,667). Eine Zerlegung in einzelne Stellen braucht also eine Schranke für die Wechselwirkung. Hier macht sie höchstens etwa ein Zehntel aus.

## 6. Grenzen

- Über n = 11 ist nichts vollständig. Zwischen „eine Stelle“ und „alles verschieden“ gibt es viele Paare, die keine Suche besucht hat.
- `dense.cpp` kennt nur Bäume, die durch Zusammensetzen und Verdoppeln entstehen, und Umbauten mit drei oder vier Teilen.
- Alle Programme stammen aus einer Sitzung. `allm.cpp` und die Suchen benutzen `trees.h` aus `../kirsche-gegensuche/`. Vom Autor von V ist nichts übernommen.

## 7. Wiederholen

```
cd gegensuche-v-und-m
python3 sankoff.py 20       # Gegenbeispiel zu V, Zählung über alle Färbungen, Sekunden
python3 menger.py           # dasselbe über kantenfremde Wege
python3 theory.py           # Formeln aus Abschnitt 1 und 3, Sekunden
python3 expo.py             # nötige Exponenten
python3 dense_exact.py 13   # Abschnitt 4, exakt, Sekunden
bash run.sh                 # alle Suchen, etwa 6 Minuten auf 4 Kernen mit AVX-512
```
Die Rechnung n = 11 aus Abschnitt 2 läuft nicht in `run.sh`: viermal zehn Minuten mit `allm.cpp`. Ausgaben liegen in `ergebnisse/`.

## 8. Was ein Prüfer ansehen sollte

1. Das Gegenbeispiel n = 20 mit einem eigenen Programm. Es genügt, die Färbungen mit t ≤ 3 zu zählen.
2. Den Schluss von 242 geprüften Werten auf alle n: Stimmt die Ordnung 216?
3. Die Formel für c(d) in Abschnitt 3.
4. Die Zeile n = 36864 in Abschnitt 4 (Überschuss unter 0,2013).
