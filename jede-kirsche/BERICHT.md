# Der Kirschenschritt hält im gebrauchten Bereich für jede Kirsche

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. **Die Vermutung ist damit nicht bewiesen, auch für kein neues Paar.** Der neue Schritt J★ ist vermutet. Kein Mathematiker hat geprüft, nichts steht in Lean.
Satz 1, die Rückführungen in Abschnitt 1 und 2, Lemma 1 und Lemma 2 hat eine frische Sitzung gegengelesen und nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-140.md`). Ihre drei Berichtigungen sind eingearbeitet. Der Rest ist nicht gegengelesen, J★ selbst bleibt vermutet.
Auftrag: ein Beweisschritt für alle Ordnungen zugleich, aus dem P⁺ oder die ganze Vermutung folgt.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| **J★** | Entfernt man eine **beliebige** Kirsche von T aus beiden Bäumen, sinkt der Vorsprung im Bereich n + 2a ≥ 3k + 3 nicht (Formel in Abschnitt 1) | **vermutet, offen.** Kein Gegenbeispiel: alle Paare mit 5 bis 10 Blättern (k ≤ 40 ab n = 7), darüber Suchen bis n ≈ 240 |
| Satz 1 | Aus J★ folgen P\* und die ganze Vermutung für alle k | behauptet (Handbeweis, stützt sich auf `../viele-tausche/` und `../gemeinsame-kirsche/`) |
| Bereich scharf | Bei n + 2a = 3k + 2 ist J★ falsch | widerlegt durch Rechnung (n = 8, k = 2) |
| M★ | Dasselbe für ein einzelnes Blatt, Bereich n + 2a ≥ 3k + 2 | vermutet, kein Gegenbeispiel. Genügt allein nicht |
| Winkelform | Der Vorsprung ist für jedes k ein Integral über einen reellen Winkel | behauptet (Handbeweis), an fünf Paaren nachgerechnet |
| „Der Integrand ist ≥ 0“ | stimmt bis 45° für alle Paare mit 5 bis 9 Blättern, für sehr große Bäume nicht | Rechnung, für große Bäume nur Gleitkomma |
| Beweis von J★ | nicht gelungen, Gründe in Abschnitt 5 | offen |

**Was neu ist.** Bisher hieß es: Der Schritt gilt nicht für jede Kirsche (Gegenbeispiele bei n = 15, 18, 22), man muss eine passende **wählen**. Diese Gegenbeispiele liegen alle in niedrigen Ordnungen bei großem n, also dort, wo die Induktion sie nicht braucht. Beschränkt man den Schritt auf den Bereich, den die Vermutung selbst hat, fällt die Wahl nach allem, was gerechnet ist, weg. Und die Grenze 3k + 3 ist dann für den Schritt genau dieselbe wie für die Vermutung.
Für ein festes Paar und eine feste Kirsche verlangt J★ **weniger** als die Aussage J in `../gemeinsame-kirsche/BERICHT.md`.

## 1. Die Vermutung J★

t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t(s − t) = Σ_k D_k z^k über alle 2ⁿ Färbungen, D_k ist der Vorsprung auf Stufe k. T − ij ist T ohne i, j. F, u, w, P⁺ und P\* wie in `../viele-tausche/BEWEIS.md`.

> **J★.** Für jedes Paar T ≠ S, **jede** Kirsche {i, j} von T, alle k ≥ 1 und a ≥ 0 mit **n + 2a ≥ 3k + 3** ist
>
>     [z^k] (1+2z)^a · ( Δ(T,S) − (1+2z)·Δ(T−ij, S−ij) ) ≥ 0.

Für a = 0 steht da

    D_k(T,S) ≥ D_k(T−ij, S−ij) + 2·D_{k−1}(T−ij, S−ij)      für n ≥ 3k + 3.

In S dürfen i und j beliebig weit auseinander hängen, sie dürfen auch in einem gemeinsamen Block liegen.

**In w.** Nach Formel (1) aus `../viele-tausche/` heißt J★: [w^j] (F(T,S) − F(T−ij, S−ij))·u^e ≥ 0 für j = k − 1 und e = n + 2a − 3k − 3 ≥ 0. Weil u^{e+2} = u^e(1 + 2wu³) ist und (e + 3, j − 1) wieder im Bereich liegt, genügt das kleinste a, **wenn man alle k zugleich betrachtet**: Gilt J★ mit dem kleinsten a bei k und bei allen kleineren k, dann bei k für alle a (Induktion nach k, denn (k − 1, a) ist dort meist nicht das kleinste a).
Gilt J für {i,j}, also F(T,S) − F(T−ij, S−ij) ⪰ 0, dann gilt J★ für {i,j}, denn u^e ⪰ 0. Umgekehrt nicht.

## 2. Satz 1: J★ genügt

> **Satz 1.** Gilt J★, dann gilt P\* für alle T ≠ S außer (2,2,2,2), und damit Fischers Vermutung für alle k.

*Beweis.* Sei A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S). P\* heißt: A > 0 für k ≥ 1, a ≥ 0, n + 2a ≥ 3k + 3. J★ heißt

    A(T,S; k, a) ≥ A(T−ij, S−ij; k, a+1),

und (n − 2) + 2(a + 1) = n + 2a: **Der Bereich bleibt genau erhalten.** Induktion nach n. Paare mit höchstens acht gemeinsamen Blöcken außer (2,2,2,2) erfüllen P⁺ und damit P\* (`../viele-tausche/`, behauptet, gegengelesen). Sonst gibt es eine Kirsche mit T−ij ≠ S−ij und (T−ij, S−ij) ≠ (2,2,2,2) (Satz 1a in `../gemeinsame-kirsche/`, behauptet, gegengelesen). Für sie ist die rechte Seite nach Annahme positiv. Die Vermutung ist P\* mit a = 0. Bei (2,2,2,2) liegt nur k = 1 im Bereich, dort ist D₁ = 2. ∎

- Damit entfällt der Einwand in `../gemeinsame-kirsche/BERICHT.md`, Abschnitt 1: Die Form ohne Potenzreihen reichte dort nicht, weil n − 2 ≥ 3k + 3 am Rand verletzt ist. Der Parameter a fängt genau das auf.
- Satz 1 braucht J★ nur für **eine** passende Kirsche je Paar, ab neun gemeinsamen Blöcken.
- *Rückführung auf kleine Blöcke:* F(d) = F(d−2) + 2wF(d−3) für gemeinsame Blöcke mit d ≥ 3 Blättern. Liegt {i,j} nicht in diesem Block, gehen (n, k, a) in (n − 2, k, a + 1) und (n − 3, k − 1, a) über, beide im Bereich. Es genügen also Blöcke mit einem oder zwei Blättern. Liegt {i,j} in einem gemeinsamen Block mit d ≥ 3 Blättern, ist die Differenz 2w·F(d−3). Dass sie im Bereich ≥ 0 ist, ist P\* für ein kleineres Paar und keine reine Rechenregel. Man führt deshalb J★ und P\* in **einer** Induktion nach n. Bei (2,2,2,2) ist F = 1, bei gleichen Bäumen ist F = 0. Satz 1 braucht diesen Fall nicht.
- Bis acht Blöcke folgt J★ aus der exakten Rechnung zu J (`../gemeinsame-kirsche/step.py`, alle Ordnungen).

## 3. Rechnung

**Vollständig, exakte ganze Zahlen** (`exhaustive.cpp`: alle Formen von T, alle S, jede Kirsche, kleinstes a, k ≤ 40):

| n | Paare | geprüfte Kirschen | Verstöße |
|---|---|---|---|
| 7 | 1.888 | 4.720 | 0 |
| 8 | 41.576 | 124.728 | 0 |
| 9 | 810.804 | 2.567.546 | 0 |
| 10 | 22.297.264 | 79.053.936 | 0 |

**Gegenprobe außerhalb des Bereichs** (dasselbe Programm, `ergebnisse/control_outside_range.txt`):

| Bereich | n = 7 | n = 8 |
|---|---|---|
| n + 2a ≥ 3k + 3 | 0 | 0 |
| ≥ 3k + 2 | 0 | **120** |
| ≥ 3k + 1 | 334 | 2.808 |
| ≥ 3k | 17.106 | 1.316.952 |

Das Programm findet also Verstöße, wenn es welche gibt, und 3k + 3 lässt sich nicht verbessern.

**Suchen im Bereich** (Hinweis, kein Beleg):

| Suche | Umfang | Verstöße |
|---|---|---|
| Zufallspaare mit Abstieg, n = 11, 13, 15, 16, 17, 18 (`search.cpp`, Gleitkomma, k ≤ 41) | 2,0 Mio. Paare | 0, kleinster Gewinn ab k = 2 in den ausgegebenen Stufen 5,4 % des Vorsprungs |
| lange gemeinsame Kette mit 3 bis 40 Blättern, 5 bis 7 weitere Blätter an wechselnden Enden (`chain.cpp`, exakt, k ≤ 11) | 3,5 Mio. Paare | 0 für Kirschen und 0 für Blätter |
| viele kleine Umbauten in einem gemeinsamen Baum, n bis etwa 240 (`composite.cpp`, Gleitkomma, k bis n/2 + 4) | 5,3 Mio. Paare | 0 |
| die bekannten Gegenbeispiele zu „J für jede Kirsche“, n = 15, 18, 22, jede Kirsche, k ≤ 40 (`check.py`, exakt) | 3 Paare | 0, Gewinn mindestens 21 %, 24 %, 28 % |
| das 26-Blätter-Paar aus `../ordnung-eins/`, auch mit gemeinsamer Kette bis n = 50 (`check.py`, exakt, k ≤ 4) | je 2 Kirschen | 0 |

„Gewinn“ ist linke Seite von J★ durch A(T,S; k,a). Bei k = 1 kann er 0 sein, ebenso, wenn {i,j} in einem gemeinsamen Block mit drei Blättern liegt und die Bäume ohne diesen Block gleich sind. Für n > 10 sind alle Suchen dünn. **„Jede Kirsche“ fiel bei J auch erst bei n = 15.** Ein Gegenspieler sollte zuerst ran.

`check.py` ist ein zweites Verfahren (Sankoff, ganze Zahlen, kein gemeinsamer Code mit den C++-Programmen, n ≤ 7 vollständig), aber aus derselben Sitzung.

## 4. Die Fassung für ein Blatt

> **M★ (vermutet).** Für jedes Blatt i und n + 2a ≥ **3k + 2** ist [z^k](1+2z)^a(Δ(T,S) − Δ(T−i, S−i)) ≥ 0.

Kein Verstoß für n = 5 bis 7 vollständig und in 11,6 Mio. Zufallsfällen mit n = 7 bis 14 (`leaf.cpp`), dazu die Kettensuche. Ist {i,j} auch in S eine Kirsche, dann ist J★ für {i,j} genau M★ für das Paar ohne j. M★ allein trägt keine Induktion, weil der Bereich je Blatt um eins schrumpft.

> **Lemma 1.** Für eine Färbung y der Blätter außer i seien t⁺, t⁻ der größere und der kleinere Wert von l(·,T) über die zwei Farben von i, ebenso s⁺, s⁻. O sei die Summe von z^{t⁻} über die y, bei denen T und S an i verschiedene Farben bevorzugen. Dann ist
>
>     Δ(T,S) = Δ(T−i, S−i) + Σ_y z^{t⁺}(s⁺ − t⁺) + (1 − z)·O.

*Beweis.* t⁻ = l(y, T−i) und s⁻ = l(y, S−i), die zwei Werte unterscheiden sich höchstens um 1. Außer im Fall O kann man die zwei Farben so nennen, dass t⁺ und s⁺ zusammengehören. Im Fall O sind sie vertauscht, das ändert die Summe um (s⁺ − s⁻)(z^{t⁻} − z^{t⁺}) = z^{t⁻}(1 − z). ∎ (`check.py`, Teil 2, 150 Zufallspaare exakt.)

M★ heißt also: Σ z^{t⁺}(s⁺ − t⁺) + (1 − z)·O ist im Bereich ≥ 0.

## 5. Woran der Beweis hängt

Versucht und **gefallen**:

1. **Zwischenschritt „j in S neben i hängen“.** Man möchte Δ(T,S) erst mit dem Baum vergleichen, in dem {i,j} auch in S eine Kirsche ist, und dann M★ anwenden. Hält für n = 7, 9, 11 in der Suche, falsch bei n = 13, und zwar für beide Richtungen zugleich (`leaf.cpp`, „regraft“; Kirsche {3,8}):
   T = (0,(((((1,((3,8),12)),2),7),5),(4,(((6,9),11),10)))), S = (0,(((((1,((3,(8,(6,9))),12)),2),7),5),(4,(11,10)))).
2. **Zweite Differenzen.** Wäre auch der Gewinn selbst monoton, trüge sich J★ selbst. Entfernt man eine zweite Kirsche, stimmt das nicht immer, und schon bei n = 9 gibt es Paare, bei denen keine zweite Kirsche passt (`second_order.cpp`).
3. **Vorsprung als Summe über ein festes, vom Baum unabhängiges System von Schwellen.** Gesucht waren kanonische nichtnegative Bausteine. Es gibt sie so nicht: Die Vektoren hängen schon bei vier Blättern vom Baum ab.
4. **Die Ungleichung je Winkel** (Abschnitt 6).

**Der Grund.** Schreibt man die Differenz in J★ als Summe über Färbungen der übrigen Blätter, bleibt neben harmlosen Gliedern eines, das die beiden Stellen von i und j in S **koppelt**. Es kommt in keinem kleineren Paar vor, also liefert die Annahme nichts darüber. Färbung für Färbung ist die Ungleichung falsch, sie stimmt erst in der Summe.

**Was noch trägt.** In allen 0,7 Mio. geprüften Fällen (n = 9 und 12, k ≤ 20) gab es ein weiteres **Blatt** l, dessen Entfernen den Gewinn im ganzen Bereich nicht vergrößert. Damit ließe sich J★ auf den Rand n + 2a = 3k + 3 zurückführen, den Rand selbst erledigt es nicht. Nur Suche.

## 6. Winkelform

Zum Hinweis auf die Momentenmethode (Młotkowski, Penson, Życzkowski, arXiv 1211.7259, siehe `../literatur/2026-12-23-literaturwache-runde-8.md`, Abschnitt 3a). Für 0 < φ < 60° setze

    2z = q + q²  mit q = e^{2iφ},   u = √(1 + 2cos 2φ)·e^{iφ},   w = cos φ·(1 + 2cos 2φ)^{−3/2}.

Dann ist u² = 1 + 2z, z = wu³, und w ist **reell** und läuft von 1/(3√3) bis ∞. Das ist der Schnitt, auf dem u zwei konjugierte Werte hat.

> **Lemma 2.** Für jedes Paar, jedes n ≥ 4 und jedes k ≥ 1 ist
>
>     D_k = (2/π) ∫ Im( F·u^{n−3k−3} ) · w^{−k} dw,     w von 1/(3√3) bis ∞.

*Beweis.* D_k = 2[w^{k−1}]F·u^{n−3k−3} als Cauchy-Integral um 0, den Weg auf den Schnitt zusammenziehen. Verzweigen können die Lösungen von u² = 1 + 2wu³ nur bei u² = 3, also w = ±1/(3√3). Auf der negativen Achse läuft der Hauptzweig (u = 1 bei w = 0) glatt von 1 nach 0, dort ist kein Schnitt. Bei w = 1/(3√3) ist es eine Quadratwurzel, der Integrand bleibt beschränkt. Der große Kreis verschwindet: Es ist F·u^{n−3k−3} = R·u^{5−3k}. Für w → ∞ geht u → 0 wie w^{−1/3} und z → −½, also bleibt das Polynom R beschränkt, und der Integrand samt w^{−k} hat die Größe w^{k−5/3}·w^{−k} = w^{−5/3}. ∎ (`check.py`, Teil 6: fünf Paare, auf vier Nachkommastellen gleich.)

Am Rand n = 3k + 3 steht dort Im F(φ). **Wäre Im F(φ) ≥ 0 für alle φ, wäre die Vermutung für n = 3k + 3 fertig, aber nur dort.** Für n > 3k + 3 steht Im(F·u^{n−3k−3}) im Integral, und der zusätzliche Faktor dreht den Winkel weiter. Im F ist aber ohnehin nicht immer ≥ 0:
- Für alle Paare mit n = 5 bis 9 ist Im F(φ) ≥ 0 bis 45° (`angle.cpp`, Raster 0,5°). Der erste negative Wert kommt bei 45,5° (n = 6 und 8), 47,5° (n = 9), 49,5° (n = 7).
- Bei großen Bäumen mit vielen Umbauten wird Im F auch bei kleineren Winkeln negativ, etwa bei n = 3072 und 35° (Gleitkomma, Programm nicht im Repo). Das Gewicht dort ist winzig, aber eine einfache Betragsschranke reicht nicht.

Die Form ersetzt „für alle k“ durch „für alle Winkel“, macht den Induktionsschritt aber nicht leichter. Zur Frage des Koordinators: **Eine Ungleichung, die an jeder Stelle x gilt, lässt sich nicht für alle Paare durch Induktion tragen, weil sie für große Paare falsch ist.** Diese Aussage stützt sich auf die Gleitkommarechnung.

## 7. Zu Ungleichung (E) aus Pull Request 134

(E) ist nicht widerlegt. Falsch ist dagegen die Vermutung dort, ab Ordnung 2 sei viel Luft und man dürfe 3/2 statt 2 nehmen. In der dortigen Familie (T eine Raupe mit den Kirschen {0,1} und {2,3} an den Enden, in S hängt {2,3} am Blatt 0) ist das Verhältnis Br₃/F₃ in **Ordnung 3** (`check.py`, Teil 5, exakt):

| n | 10 | 60 | 100 |
|---|---|---|---|
| Br₃ / F₃ | 0,02 | −0,72 | **−0,84** |

Es gibt dort nur ein passendes Ende, das Mittel ist also dieser Wert. Mit 3/2 müsste er mindestens −0,5 sein. Die beiden Lücken in „(E) ⇒ P⁺“ (passendes Ende, Fall (2,2,2,2)) habe ich nicht bearbeitet, weil J★ sie nicht braucht.

## 8. Empfehlung

1. **Gegenspieler für J★ und M★**, n = 11 vollständig, n = 12 bis 20 gezielt am Rand n = 3k + 3 und bei kleinem a. J★ ist leicht zu widerlegen, wenn es falsch ist: ein Paar, eine Kirsche, ein k.
2. **Prüfer für Satz 1** (Abschnitt 2). Er ist kurz und eignet sich für Lean, als Wenn-dann-Satz wie bei P\*. Offen bliebe dort die Basis bis acht Blöcke.
3. Hält J★, ist das Ziel für Beweiser: der Kopplungsterm aus Abschnitt 5, zuerst M★ über Lemma 1.

## 9. Wiederholen

```
cd jede-kirsche                                   # Python 3 mit numpy, g++
python3 check.py                                  # 3 min, einzelne Teile: python3 check.py 3
for p in exhaustive search chain composite leaf second_order angle; do g++ -O3 -march=native -std=c++17 -o /tmp/$p $p.cpp; done
/tmp/exhaustive 9 0 1 40                          # 1 min;  n = 10: drei Teile „10 0 3 40“ usw., je 4 bis 10 min
/tmp/exhaustive 8 0 1 30 2                        # Gegenprobe außerhalb des Bereichs
/tmp/search 15 60 15 ; /tmp/chain 60 15 5 ; /tmp/composite 60 13 240 ; /tmp/leaf 13 60 3 ; /tmp/second_order 9 40 7 ; /tmp/angle 9
```
Ausgaben in `ergebnisse/`. Die Datei zu n = 10 stammt vom selben Programm vor dem Umformatieren. Suchen mit Zeitgrenze liefern je nach Rechner etwas andere Umfänge.

## 10. Was ein Prüfer besonders ansehen sollte

1. Satz 1: dass (n − 2) + 2(a + 1) = n + 2a wirklich alle k im Bereich abdeckt, und die Induktionsbasis.
2. Dass „kleinstes a genügt“ (Abschnitt 1) auch für die Parität stimmt.
3. Lemma 2: der große Kreis und der negative Schnitt.
4. `exhaustive.cpp`: die Zahl der Formen von T (2, 4, 6, 11 für n = 7 bis 10) ist fest eingetragen.

**KI-Nutzung:** Text, Beweise und Programme stammen von Claude Opus 5.6. **Quellen:** Pull Request 134 für (E), `../literatur/` für arXiv 1211.7259, sonst die genannten Ordner. Aus dem Repo von Pomirleanu wurde nichts benutzt. Ob J★ anderswo steht, wurde nicht gesucht.
