# Beliebig dichte Umbauten entlang eines Weges, für große k

**Status: behauptet, gegengelesen, ohne Lean.** Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Rechnergestützt (exakt, mit ganzen Zahlen). Kein Mathematiker hat geprüft.
Eine frische, unbeteiligte Sitzung hat Text und Rechnung geprüft und keine Lücke gefunden (`../pruefungen/pr-099.md`). Ihre Befunde sind unten eingearbeitet, an den Programmen ist nichts geändert.
**Die ganze Vermutung ist nicht bewiesen,** auch nicht für große k. Satz 1 zeigt die offene Voraussetzung e ≥ δ aus `../ohne-glattheit/BEWEIS.md` für eine unendliche Klasse von Paaren. Verzweigte Baupläne ohne Abstand fehlen weiter.

## 1. Aussagen

t = l(x,T), s = l(x,S), W = s − t, Σ_x z^t(s − t) = (1 − z)H(z). Der *Überschuss* ist e = H'(1)/H(1) − (n − 5)/3. *Block* heißt ein gemeinsamer gewurzelter Teilbaum.

**Paare entlang eines Weges.** Wie in `../gruppen/BEWEIS.md` schneidet man T und S an gemeinsamen inneren Kanten in Stücke: *Gruppen* (m ≥ 4 Arme, in T und S verschieden verbunden) und *freie Ecken* (drei Arme, gleich). Das Paar heißt hier **entlang eines Weges umgebaut (≤ 6 Arme)**, wenn man so schneiden kann, dass
- jede Gruppe höchstens **sechs** Arme hat, und
- alle Gruppen auf einem Weg von Stücken liegen, an dem sonst nur Blöcke hängen. Jede Gruppe hat also höchstens zwei Arme, hinter denen noch weiter umgebaut ist.

Abstände werden **nicht** verlangt: Zwischen zwei Gruppen darf keine einzige freie Ecke liegen. Zahl der Gruppen und Größe der Blöcke sind beliebig. Innerhalb einer Gruppe darf beliebig umgebaut werden.

Zwischen zwei Gruppen bleibt aber immer die gemeinsame innere Kante, an der man schneidet. „Kein Abstand“ heißt also nicht, dass an jeder Kante getauscht werden darf: Einzelne Nachbartausche sind höchstens an jeder **zweiten** inneren Kante des Weges erlaubt. Tauscht man an lauter aufeinanderfolgenden Kanten, bleibt in der Regel keine gemeinsame Kante, und alles ist eine einzige Gruppe. Ab vier Kanten in Folge hat sie sieben oder mehr Arme und ist nicht erfasst.

Beispiele: beliebig viele Nachbartausche entlang eines Weges, an jeder zweiten inneren Kante. Auch Tausche in Seitenästen mit drei Blöcken, die direkt am Weg hängen (Wegecke und Tausch zusammen haben fünf Arme). Das Umhängen von Ästen über bis zu drei Kanten, beliebig oft, mit je einer gemeinsamen Kante dazwischen.

> **Satz 1.** Ist (T,S), T ≠ S, entlang eines Weges umgebaut (≤ 6 Arme) und n ≥ 9, so ist **e(T,S) ≥ 1/100**.

> **Satz 2 (Folgerung).** Es gibt K, so dass T gegen jedes solche S gewinnt, für alle k ≥ K und n ≥ 3k + 3.

> **Satz 3 (Folgerung, mit Verzweigungen).** Zu jedem G gibt es D und K: Satz C in `../ohne-glattheit/BEWEIS.md` gilt mit e ≥ 1/200, wenn jede Umbaustelle mit höchstens G Beinen für sich genommen entlang eines Weges umgebaut ist (≤ 6 Arme). T gewinnt dann für k ≥ K, n ≥ 3k + 3.

In Satz 3 darf der Bauplan als Ganzes also verzweigt sein. Zwischen den Stellen müssen gemeinsame Ketten mit D Blöcken liegen, innerhalb einer Stelle kein Abstand.

**Vergleich.** `../gruppen/` (Satz C und D dort) gilt für alle k, braucht aber mindestens eine freie Ecke zwischen einfachen Tauschen und 79 zwischen größeren Gruppen. Hier fällt der Abstand ganz weg, dafür gilt es nur ab einem unbekannten, riesigen K. `../ohne-glattheit/` Satz C braucht Ketten um jede Stelle.

**Benutzt aus dem Repo:** für Satz 1 `../kleine-bloecke/BEWEIS.md` Satz 2 und 3. Für Satz 2 und 3 zusätzlich `../ohne-glattheit/BEWEIS.md` Satz A und C mit allem, worauf sie ruhen. Alles davon ist behauptet und gegengelesen.
Ob die Aussagen anderswo stehen, wurde nicht gesucht.

## 2. Formel für e

E ist das Mittel über alle 2^n Merkmale. Sei θ = t − n/3. Aus Σ z^t W = (1 − z)H folgt durch Ableiten bei z = 1: H(1) = −Σ tW und 2H'(1) = −Σ t(t−1)W. Weil t und s gleich verteilt sind, ist ΣW = 0, also H(1) = −ΣθW = ½ΣW² > 0. Mit t² = θ² + (2n/3)θ + n²/9 wird

    e·H(1) = −½·Σθ²W − (7/6)·ΣθW,                                                            (1)
    2^{−n}·(e − δ)·H(1) = F_δ := −½·E[θ²W] − (7/6 − δ)·E[θW].                                 (2)

Im Folgenden ist δ = 1/100. Zu zeigen ist F_δ ≥ 0.

## 3. Aufteilen entlang des Weges

**Glieder.** Der Weg beginnt mit einem Block und endet mit einem Block. Dazwischen stehen *Glieder* j = 1, …, L. Ein Glied hat einen linken und einen rechten Anschluss und w Blöcke:
- w = 1, unverändert (freie Ecke), oder
- w ∈ {2, 3, 4}, umgebaut: in T ein Binärbaum T_j auf {linker Anschluss, Blöcke}, gewurzelt am rechten Anschluss, in S ein anderer Baum S_j ≠ T_j.

Eine Gruppe mit zwei Armen am Weg und m ≤ 6 Armen ist ein Glied mit w = m − 2. Bei der ersten und letzten Gruppe wählt man einen ihrer Blöcke als Anfang bzw. Ende des Weges. Jedes Paar aus Abschnitt 1 hat also diese Form.

**Einzeln umbauen.** S_{(j)} entstehe aus T, indem man die Glieder 1, …, j wie in S umbaut. W = Σ_j W_j mit W_j = l(x, S_{(j)}) − l(x, S_{(j−1)}), und F_δ = Σ_j f_j mit

    f_j = −½·E[θ²W_j] − (7/6 − δ)·E[θW_j].

Unveränderte Glieder geben 0. W_j hängt nur ab von der Nachricht, die der linke Teil **in S** nach rechts schickt, von den Blöcken des Glieds und von der Nachricht des rechten Teils. Der rechte Teil ist in S_{(j)} und S_{(j−1)} noch unverändert, also **ein Block** mit d Blättern. θ hängt zusätzlich von der Nachricht des linken Teils **in T** ab.

**Zustand.** Der linke Teil habe n Blätter und schicke in T die Nachricht u, in S die Nachricht v (je +1, −1 oder 0 = unentschieden). Bis auf Vertauschen der Farben gibt es fünf Klassen (u,v): (1,1), (1,−1), (1,0), (0,1), (0,0). Mit θ_l = t_l − n/3 sei p_c = P(Klasse c) und A_c = E[θ_l; Klasse c].

> **Lemma 1.** f_j ist linear in (p, A). Zweite Momente E[θ_l²; c] kommen nicht vor.

*Beweis.* θ = θ_l + (Rest), und der Rest und W_j hängen bei gegebener Klasse nur von Größen ab, die von θ_l unabhängig sind. In E[θ²W_j] steht bei E[θ_l²; c] der Faktor E[W_j | c]. Das ist die Differenz der mittleren Längen zweier Bäume mit gleich vielen Blättern, bei denen ein Arm fest v meldet. Für v = ±1 ist dieser Arm ein Blatt, für v = 0 kann man ihn weglassen. Die mittlere Länge hängt nur von der Blattzahl ab, die Differenz ist 0. ∎

(p, A) wird von jedem Glied linear abgebildet, die Matrix hat nichtnegative p-Einträge und hängt nur von (T_j, S_j) und den Blockgrößen ab.

**Fünf Koordinaten genügen.** Die Verteilung von (u, t_l) hängt nur von n ab, ebenso die von v. Mit ε = (−1/2)^n ist

    P(u ≠ 0) = ⅔(1 − ε),   E θ_l = −(2/9)(1 − ε),   3·E[θ_l; u ≠ 0] = −8/9 + ε·(8/9 − (2/3)n).      (3)

*Begründung von (3):* Hängt man ein Blatt an, bildet das (P(u≠0), E[θ_l; u≠0], Eθ_l, 1) linear ab. Die Folgen liegen im Raum mit Basis 1, n, ε, nε, also genügen vier aufeinanderfolgende n. Das Programm vergleicht n = 1 bis 30. Die Verteilung von v ist dieselbe, also P(1,0) + P(1,±1) = P(0,1) + P(1,±1), das heißt p_(0,1) = p_(1,0).

Frei bleiben x = (p_(1,−1), p_(1,0), 3A_(1,−1), 3A_(1,0), 3A_(0,1)). Jedes Glied wirkt affin auf x, mit Zusatztermen in ε und nε.

## 4. Beweis von Satz 1

**Kleine Blöcke.** Nach Satz 2 in `../kleine-bloecke/BEWEIS.md` erfüllt F_δ·2^n als Funktion einer Blockgröße f(d) = 3f(d−2) + 2f(d−3), also F_δ(d) = ¾F_δ(d−2) + ¼F_δ(d−3) für d ≥ 4. Das gilt, wenn sonst alles fest bleibt, und der Bauplan ändert sich nicht. Es genügt also **F_δ > 0 für alle Blockgrößen aus {1, 2, 3}**, einschließlich Anfang und Ende. Vorher fasst man alles vor dem ersten umgebauten Glied zu einem Block zusammen, ebenso alles hinter dem letzten.
Kleine n sind dabei kein Problem, weil die Schranken unten für jedes n gelten.

**Ein umgebautes Glied.** Dann hat das Paar höchstens sechs Blöcke, und e ≥ 2/15 für n ≥ 9 ist Satz 3 in `../kleine-bloecke/BEWEIS.md`. (Diesen Fall verkleinert man nicht, denn (2,2,2,2) hat e = 0.)

**Zwei oder mehr umgebaute Glieder.** Das Programm zeigt für alle Glieder mit w ≤ 4 und alle erreichbaren Zustände links:

| Schranke | Fall | w ≤ 3 | w ≤ 4 |
|---|---|---|---|
| f_j ≥ FIRST | links ein Block mit 1 bis 3 Blättern, d ≥ 3 | 12,04·10⁻⁴ | 12,04·10⁻⁴ |
| f_j ≥ MID | beliebiger Zustand, d ≥ 3 | 2,27·10⁻⁴ | 0,89·10⁻⁴ |
| f_j ≥ LAST | beliebiger Zustand, d ∈ {1, 2} | −3,19·10⁻⁴ | −5,99·10⁻⁴ |

Hinter jedem umgebauten Glied außer dem letzten kommen noch mindestens zwei Blöcke und das Ende, also d ≥ 3. Nur das letzte kann negativ sein. Damit ist F_δ ≥ FIRST + (r − 2)·MID + LAST > 0 für r ≥ 2 umgebaute Glieder. ∎

Für d ≥ 6 ist f_j(d) = ¾f_j(d−2) + ¼f_j(d−3), deshalb genügen d = 3, 4, 5.

**Warum die Schranken für jede Länge gelten.** Es gibt einen beschränkten konvexen Bereich R im Raum der x (`region3.json`, `region4.json`, 70 bzw. 80 lineare Ungleichungen Dx ≤ s) mit:
(Die Buchstaben hier sind nicht die aus der Ausgabe von `certify.py`. Dort steht (a) für (a) und (b) hier, (b) für (c) hier und (c) für die Schranke FIRST.)
- **(a)** Alle Zustände mit n ≤ 8 werden einzeln aufgezählt. Jedes Glied, angewandt auf einen davon, gibt entweder wieder einen aufgezählten Zustand oder (ab n = 9) einen Punkt in R.
- **(b)** Jedes Glied führt R in R über, für alle n ≥ 9 zugleich. Dafür werden ε und nε als freie Zahlen mit |ε| ≤ 2^{−9} und |nε| ≤ 9·2^{−9} behandelt.
- **(c)** Die Schranken MID und LAST gelten auf R (wieder für alle erlaubten ε, nε) und auf allen aufgezählten Zuständen.

Aus (a) und (b) folgt durch Induktion nach der Zahl der Glieder, dass jeder erreichbare Zustand aufgezählt ist oder in R liegt.

**Wie das Programm (b) und (c) beweist.** Jede Aussage hat die Form c·x + c₅ε + c₆nε + c₇ ≤ r für alle x ∈ R. Gleitkommarechnung schlägt fünf der Ungleichungen D_i x ≤ s_i vor. Dann wird mit ganzen Zahlen c = Σλ_iD_i exakt gelöst, λ_i ≥ 0 geprüft und Σλ_is_i + (|c₅| + 9|c₆|)/2⁹ + c₇ ≤ r geprüft. Ein falscher Vorschlag kann nur dazu führen, dass der Beweis scheitert.

| | w ≤ 3 | w ≤ 4 |
|---|---|---|
| verschiedene Abbildungen | 657 | 23.702 |
| aufgezählte Zustände, n ≤ 8 | 1.199 | 4.693 |
| geprüfte Anfangspunkte in R | 740.534 | 106.467.504 |
| Ungleichungen für (b) | 45.990 | 1.896.160 |
| davon nicht bewiesen | 0 | 0 |

Für T_j genügt je ein Baum bis auf Umbenennen der Blöcke, weil alle S_j und alle Größen durchlaufen werden.

## 5. Beweis von Satz 2 und 3

**Satz 2.** Die Klasse ist unter Verkleinern abgeschlossen. Verkleinert werden in Satz A die *größten* gemeinsamen Blöcke. Ein solcher Block kann mehrere Blöcke des Weges umfassen, etwa den Anfang samt freien Ecken oder eine gemeinsame Kirsche in einer Gruppe. Dann ändert sich auch der Bauplan. Eine ganze Gruppe umfasst er nie, denn in ihr sind T und S verschieden. Die Gruppe verliert also höchstens Arme und behält mindestens vier, das Paar bleibt in der Klasse. Nach Satz 1 ist e ≥ 1/100 für (T,S) und für alle Verkleinerungen mit n' ≥ 9. Satz A in `../ohne-glattheit/BEWEIS.md` mit δ = 1/100 gibt K.
Verkleinerungen mit n' ≤ 8 kommen dort nur vor, wenn das Paar höchstens acht Blöcke hat. Dann gilt die Behauptung für alle k nach Satz 3 in `../kleine-bloecke/BEWEIS.md`. ∎

**Satz 3.** Satz C dort verlangt e(T',T'^{(j)}) ≥ δ für jede Stelle j einzeln, alles andere unverändert. Die Beine der Stelle sind dann Blöcke, und (T',T'^{(j)}) ist entlang eines Weges umgebaut. Hat T' mindestens neun Blätter, gibt Satz 1 δ = 1/100. Bei r ≥ 2 Stellen ist das wegen der Ketten so. Bei r = 1 ist es Satz 2. ∎

## 6. Gegenproben

- `selftest.py`: 60 zufällige Paare bis 12 Blätter, alle 2^n Merkmale direkt ausgezählt: Σ_j über die Glieder, H(1) = ½ΣW² und (1) stimmen exakt. Die Rekursion in d für 200 Glieder. `links.py` (schnell, für alle S_j zugleich) gegen `model.py` (langsam) für 585 Glieder.
- `certify.py` mit einem um 3 % verkleinerten Bereich wird abgelehnt.
- `examples.py` rechnet mit dem langsamen Modell e exakt für zufällige lange Paare, bis 40 Glieder und 214 Blätter. Kleinster Wert je Länge zwischen 0,13 und 0,95, bei 40 Gliedern um 0,9. Der Wert 0,1333 bei n = 10 passt zu 2/15 aus `../kleine-bloecke/`. Das sind Zufallspaare. Wiederholt man die ungünstigste Gruppe endlos, bleibt e nach der Suche des Prüfers bei etwa 0,22 (Hinweis, kein Beleg). Gemessen am kleinsten gefundenen Wert 2/15 ist die Schranke 1/100 etwa um den Faktor 13 vorsichtig. Dabei wird auch jeder Zustand gegen `region4.json` und jedes f_j gegen die Schranken aus Abschnitt 4 geprüft (9.903 Zustände, 8.710 Beiträge).

Alle Programme hier sind in derselben Sitzung entstanden. Der Prüfer hat Abbildungen, Zustände und Schranken mit eigenem Programm und anderem Verfahren (alle Ecken von R) bestätigt (`../pruefungen/pr-099/`). Seine Prüfung von (b) und der Schranken auf R nutzt gerundete Zahlen mit Sicherheitsabstand, exakt ist dort nur `certify.py`.

## 7. Was fehlt

- **Verzweigte Baupläne ohne Abstand.** Hängen drei oder mehr umgebaute Teile an einer Gruppe oder Ecke, sind einzelne f_j deutlich negativ. Siehe `../versuche/dicht-verzweigt.md`.
- **Gruppen mit sieben oder mehr Armen** (w ≥ 5) ohne gemeinsame innere Kante. Für jedes feste w ist es wieder eine endliche Rechnung. Ob sie aufgeht, ist offen: MID ist bei w = 4 schon klein.
- **Kleine k.** Satz 2 sagt nichts über k < K, und K ist riesig (`../pruefungen/pr-093.md`).

## 8. Nachrechnen

Python 3 mit numpy und scipy.
```
cd dicht-am-weg
python3 selftest.py        # 5 Sekunden
python3 certify.py 3       # 3 Sekunden
python3 certify.py 4       # 3 Minuten
python3 examples.py        # 5 Sekunden
python3 find_region.py 3   # sucht region3.json neu (nicht Teil des Beweises), mit 4 rund 2 Minuten
```
Ausgaben in `ergebnisse/`.

## 9. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 1 und 3: Hat jedes Paar der Klasse wirklich die Gliederform, auch die erste und letzte Gruppe und Seitenäste?
2. Abschnitt 3: In f_j kommt links v aus S für die Kosten und u aus T für θ vor, rechts nur ein unveränderter Block.
3. Lemma 1 und (3), vor allem p_(0,1) = p_(1,0).
4. Abschnitt 4: Reihenfolge der Verkleinerungen, und dass d ≥ 3 für jedes umgebaute Glied außer dem letzten gilt.
5. `certify.py`: Der Kasten für ε und nε gilt für alle n ≥ 9 (n·2^{−n} fällt). Sind alle Glieder mit w ≤ 4 in `links.py` erfasst?
6. Eigene Rechnung: Ein anderes Programm sollte Matrizen und Formen neu aufstellen und `region4.json` damit prüfen.
