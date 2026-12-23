# Neuer Zugang: T gegen alle Bäume auf einmal

Stand 23.12.2026, Claude Opus 5.6, Beweiser mit Sonderauftrag („Lohnt ein Moonshot mit einem anderen Ansatz?“).
**Status: alles hier ist behauptet, nichts ist geprüft.** Eine frische Sitzung hat Abschnitt 1 bis 3 gegengelesen und die exakten Ergebnisse mit eigenem Programm bestätigt, keine Lücke gefunden (`../pruefungen/pr-108.md`). Nicht geprüft hat sie die Suchen und Vermutungen in Abschnitt 4 bis 6. Kein Mathematiker hat etwas davon gesehen, nichts steht in Lean.
„Bewiesen“ im Auftrag heißt hier: Es steht ein Handbeweis da, den noch niemand gegengelesen hat.

## 0. Kurz

1. **Stellen wir die Frage richtig?** Ja, aber die Schwierigkeit steckt allein in „**genau** k Änderungen“. Mit „**höchstens** k“ ist T für jedes n und k nie
   schlechter als ein anderer Baum, das ist eine Zeile (Abschnitt 1) und im Kern bekannt.
2. **Neuer Zugang.** Bisher wird S mit T verglichen, indem man die Umbaustellen anschaut. Hier wird S vergessen. Von S bleiben nur Eigenschaften, die l(·,S) für
   **jeden** Baum S hat. Über alle Funktionen mit diesen Eigenschaften wird der Überschuss mit einem linearen Programm nach unten abgeschätzt.
   Ist das Ergebnis positiv, schlägt T **alle** anderen Bäume zugleich. Man braucht eine Rechnung je Form von T statt eine je Baumpaar.
3. **Gerechnet**, mit exakter Schlussrechnung in ganzen Zahlen: Das gelingt für alle Formen von T bei (n, k) = (6,1), (9,2), (10,2), (11,2), (12,3), (13,3), (14,3).
   Bei (15,4), dem ersten Paar in dem Bereich, der noch nicht geprüft ist, gelingt es für alle 265 Formen.
   Damit ist **behauptet**: T gewinnt bei n = 15, k = 4 gegen jeden anderen Baum. Das ist rechnergestützt, gegengelesen und ohne Lean. Auf anderem Weg steht es auch in `../kleine-k/BEWEIS.md`.
4. Bei (18,5) wurden nur zwei Formen gerechnet, beide aus neun Kirschen, also vom schwierigen Typ. Beide sind belegt, aber erst mit zusätzlichen Eigenschaften über das Weglassen von
   einem oder zwei Blättern. Die Methode bricht dort also nicht, sie braucht aber mehr Eigenschaften als bei kleinen n.
5. **Für alle n ist nichts bewiesen.** Der Zugang liefert bisher Belege je Form, keine allgemeine Formel. Das einzige Paar mit k ≥ 4, das ganz durchgerechnet ist, ist (15,4).

## 1. Die Frage und die Grenze 3k + 3

Bezeichnungen: t(x) = l(x,T), s(x) = l(x,S), A_k(T) = {x : t(x) = k}, D_k = Σ_{x ∈ A_k(T)} (s(x) − k). Vermutung: D_k > 0 für S ≠ T, k ≥ 1, n ≥ 3k + 3.
Die Zahl N_k(n) = |A_k(T)| hängt nicht von T ab (Steel). t und s nehmen also jeden Wert gleich oft an.

**„Höchstens k“ ist leicht (Handbeweis).** Die Mengen {t ≤ k} und {s ≤ k} sind gleich groß. Die zweite enthält die Merkmale mit den kleinsten Werten von s.
Also ist Σ_{t ≤ k} s ≥ Σ_{s ≤ k} s = Σ_{t ≤ k} t, für jedes n und k. Dass T dabei sogar allein gewinnt, sobald n ≥ 2k + 5 ist, folgt mit einem Satz aus der Literatur: Gleichstand gibt es nur bei A_≤k(T) = A_≤k(S),
und dann ist T = S nach Qian, Wu, Xie, Satz 1.2 (1) (Manuskript im Begutachtungsverfahren, siehe `../literatur/2026-12-22-literaturwache.md`). Die Vermutung sagt, dass dieser Vorsprung mit jedem k bis ⌊(n − 3)/3⌋ echt wächst.

**Warum gerade n/3.** Der Mittelwert von t über alle 2^n Merkmale ist ungefähr n/3 − 2/9. Merkmale mit t(x) = k unter dem Mittelwert haben in einem anderen Baum im
Schnitt einen Wert näher am Mittelwert, also einen größeren. Über dem Mittelwert kehrt sich das um. Das ist die bekannte Regression zur Mitte und nur eine Erklärung, kein Beweis.

## 2. Was für jeden Baum S gilt (Handbeweise)

Eine *Fortsetzung* von x ordnet auch den inneren Ecken a oder b zu. s(x) ist die kleinste Zahl von Kanten mit verschiedenen Enden, also ein kleinster Schnitt.
x^i ist x mit umgefärbtem Blatt i. Für eine Blattmenge A steht s(A) für das Merkmal, das auf A den Wert a und sonst b hat.

* **(a)** s(x) = s(x mit vertauschten Farben), s(konstant) = 0, sonst 1 ≤ s(x) ≤ min(#a, #b). Außerdem s(x) ≤ ⌊n/2⌋.
* **(b) Submodularität.** Sind i ≠ j Blätter und die übrigen Farben fest, dann ist s(aa) + s(bb) ≤ s(ab) + s(ba).
  *Beweis.* Nimm beste Fortsetzungen f, g zu ab und ba. Das eckenweise Minimum und Maximum von f und g setzt aa und bb fort und hat zusammen höchstens so viele Wechsel wie f und g.
* **(b2) Ein Blatt ändert höchstens 1.** |s(x) − s(x^i)| ≤ 1 (ergänzt nach dem Prüfurteil, die Stufe `levels` benutzt es).
  *Beweis.* Für i ∉ A ist nach (b) und (a) s(A∪{i}) ≤ s(A) + s({i}) ≤ s(A) + 1. Die andere Richtung folgt durch Farbtausch.
* **(c)** s nimmt den Wert j genau N_j(n)-mal an (Steel).
* **(d) Weglassen eines Blatts.** min(s(x), s(x^i)) = j gilt für genau 2·N_j(n−1) Merkmale x.
  *Beweis.* Das Minimum ist die Länge von x ohne Blatt i auf dem Baum S ohne Blatt i. Darauf (c) anwenden, jedes verkürzte Merkmal kommt zweimal vor.
* **(d2) Weglassen zweier Blätter.** Ebenso ist das Minimum über die vier Färbungen von i, j genau 4·N_v(n−2)-mal gleich v.
* **(e)** Für S ≠ T ist Σ_x t(x)(t(x) − s(x)) ≥ 2.
  *Beweis.* Nach (c) ist Σt² = Σs², also ist die Summe ½Σ(s − t)². Zu S ≠ T gibt es eine Aufteilung aus T, die S nicht hat, dort ist t = 1 < s. Mit vertauschten Farben sind das zwei
  Merkmale mit s ≠ t. Weil Σ(s − t) = 0 ist, gibt es auch zwei mit s < t. Also Σ(s − t)² ≥ 4.
* **(m) Vier Teile.** Für jede Zerlegung der Blätter in A, B, C, D ist s(A∪B) + s(A∪C) + s(A∪D) ≥ s(A) + s(B) + s(C) + s(D).
  *Beweis.* Nimm beste Fortsetzungen f₁, f₂, f₃ zu A∪B, A∪C, A∪D als 0/1-Färbungen. Jede Ecke trägt dann ein Wort (f₁, f₂, f₃). Blätter in A tragen 111, in B 100, in C 010, in D 001.
  Ordne 111, 100, 010, 001 die vier Einheitsvektoren der Länge 4 zu und den vier Wörtern mit gerader Quersumme den Nullvektor. Zwei verschiedene Wörter mit ungerader Quersumme unterscheiden sich
  an zwei Stellen, ihre Bilder auch. Ein gerades und ein ungerades Wort unterscheiden sich an mindestens einer Stelle, die Bilder an genau einer. Zwei gerade haben gleiche Bilder.
  Die Bilder unterscheiden sich also auf keiner Kante stärker als die Wörter. Ihre vier Stellen sind Fortsetzungen zu A, B, C, D. Summieren über alle Kanten gibt die Behauptung.

(m) ist in der Physik als „monogamy of mutual information“ für kleinste Schnitte bekannt, auch der Beweis über solche Zuordnungen („proof by contraction“) stammt von dort, siehe Abschnitt 2 und 3 von
[arXiv:2506.18086](https://arxiv.org/abs/2506.18086), wo er Bao u. a. 2015 zugeschrieben wird. Aussage (b) ist ein Spezialfall von Satz 3.2 in Steel und Faller 2008, „Markovian log-supermodularity, and its applications in phylogenetics“ ([arXiv:0805.2936](https://arxiv.org/abs/0805.2936)), siehe `../literatur/2026-12-23-literaturwache-runde-8.md`, Abschnitt 4. Die eine Suche zu (m) und eine zweite nach Submodularität bei Parsimonie waren kurz. Ob jemand (b) oder (m) schon für die Vermutung benutzt hat, ist damit nicht geklärt.

## 3. Der Beleg

Fest sind die Form von T und k. Gesucht ist das kleinste D_k(s) über alle Funktionen s mit den Eigenschaften aus Abschnitt 2, wobei man auch Mischungen (Wahrscheinlichkeiten für die Werte) zulässt.
Dann sind alle Bedingungen und D_k linear. Die Bedingungen und D_k ändern sich nicht, wenn man eine Symmetrie von T oder den Farbtausch anwendet. Man darf also mitteln und braucht je Bahn nur eine Unbekannte.

**Schluss (Handbeweis).** Ist das Minimum positiv, dann gilt D_k > 0 für **jeden** Baum S ≠ T, denn s = l(·,S) ist zugelassen. D_k ist gerade, also ist dann sogar D_k ≥ 2.

**Exakte Schlussrechnung.** Ein Gleitkommaprogramm liefert Gewichte für die Bedingungen. Sie werden auf Brüche mit Zweierpotenz im Nenner gerundet, Gewichte mit falschem Vorzeichen werden 0.
Danach wird die Schranke, die aus genau diesen Gewichten folgt, in ganzen Zahlen ausgerechnet. Ein Fehler des Gleitkommaprogramms kann die Schranke nur verschlechtern, nicht falsch machen.
Vertrauen muss man dem Aufbau der Bedingungen in `certify.py`.

Stufen: `mean` = (a), (b), (e) und nur der Mittelwert von s. `levels` = (a), (b), (b2), (c), (e). `edges` = (a) bis (e) mit gemeinsamen Verteilungen auf Kanten und Vierecken. `mmi` = `edges` und (m).
(d2) benutzt nur das Zusatzprogramm `nebenrechnungen/cutting.py`. Für `mmi` darf eine Form höchstens etwa 500 Bahnen haben.

## 4. Ergebnisse (gerechnet)

| n | k | Formen von T | belegt durch mean / levels / mmi | offen | kleinste exakte Schranke |
|---|---|---|---|---|---|
| 6 | 1 | 2 | 2 / 0 / 0 | 0 | 0,5000 |
| 9 | 2 | 6 | 5 / 1 / 0 | 0 | 0,2857 |
| 10 | 2 | 11 | 10 / 1 / 0 | 0 | 0,2345 |
| 11 | 2 | 18 | 18 / 0 / 0 | 0 | 0,1545 |
| 12 | 3 | 37 | 28 / 8 / 1 | 0 | 0,0238 |
| 13 | 3 | 66 | 52 / 14 / 0 | 0 | 0,2585 |
| 14 | 3 | 135 | 130 / 5 / 0 | 0 | 0,1289 |
| 15 | 4 | 265 | 178 / 87 / 0 | 0 | 0,0185 |

Die Zahl „kleinste Schranke“ hängt vom Maßstab in (e) ab. Wichtig ist nur, dass sie positiv ist. k = 1, 2, 3 sind keine neuen Ergebnisse über die Vermutung, neu ist der Weg.

**Kontrollen.** (1) Alle Eigenschaften (a) bis (e) und (m) wurden an 300 zufälligen Baumpaaren mit 9 Blättern ohne Verstoß nachgezählt. (2) Unterhalb der Grenze muss der Beleg scheitern:
Bei n = 8, k = 2 und vier Kirschen gibt es einen echten Baum S mit D_2 = −2. Das Programm liefert mit `levels` und `edges` genau −2. Die Methode ist dort also scharf.
(3) `check_certify.py` setzt 204 echte Baumpaare mit n = 9, 13, 15 in die Zeilen von `mean` und `levels` ein: Alle Zeilen sind erfüllt, die Zielgröße ist D_k (`ergebnisse/check.txt`).
Diese Prüfungen stammen aus derselben Sitzung wie das Programm. Eine unabhängige Nachrechnung gibt es inzwischen (`../pruefungen/pr-108.md`).

**Woran die schwierigen Formen zu erkennen sind.** Raupen sind leicht, dort genügt (soweit gerechnet, n = 9 bis 15, Gleitkomma) schon der Mittelwert. Schwer sind Bäume aus vielen Kirschen (Paaren benachbarter Blätter).
Die einzige Form bei n = 12, die alle Eigenschaften braucht, besteht aus sechs Kirschen. Ohne (m) ist ihr Minimum 0, mit (m) ist es rund 0,0238 (vermutlich 1/42).

**n = 18, k = 5.** Gerechnet sind nur zwei Formen aus neun Kirschen, mit `nebenrechnungen/cutting.py`. Dieses Programm ersetzt `edges` durch eine schlankere Fassung von (d) und kennt zusätzlich (d2) und (m).

| benutzt | Kirschen in drei Dreiergruppen (`schnee18`) | Kirschen möglichst balanciert (`bal18`) |
|---|---|---|
| nur Mittelwert | −3479 | −3504 |
| dazu (c) | −92,4 | −80,1 |
| dazu (d) | **+0,0175, belegt** | −6,06 |
| dazu (m), soweit verletzte Fälle gefunden wurden | nicht nötig | −0,97 |
| (d) und (d2), ohne (m) | nicht nötig (Lauf nach 300 s abgebrochen, kein Ergebnis) | **+0,0026, belegt** |

Fett sind exakte Schranken, die übrigen Zahlen sind Gleitkomma. Der Aufbau dieser Programme wurde mit je 20 zufälligen Bäumen S geprüft (`check_cutting.py`, für die Formen `zwoelf`, `elf`, `bal18`):
Jeder echte Baum erfüllt alle Zeilen, und die Zielgröße stimmt mit D_k überein. Bei n = 8, k = 2 liefert auch dieses Programm genau −2.
Zum Vergleich unterhalb der Grenze: Bei n = 11, k = 3 (fünf Kirschen und ein Blatt) ist das Minimum −8,4, obwohl alle Bäume im Abstand von ein oder zwei Nachbartauschen T unterliegen (kleinster Überschuss 4).
Der Zugang verlangt also echt mehr als die Vermutung.

**Suche nach Gegenbeispielen zur Methode.** Mit einem ganzzahligen Programm wurden Funktionen s gesucht, die auf Blöcken (a), (b) und die Verteilungen nach Weglassen beliebiger Blöcke erfüllen, aber kein Baum
sein müssen. In allen fertigen Fällen war das kleinste D_k genau das eines echten Baums: Blockgrößen (2,2,2,2,2,2) mit n = 12: 8 und 16 (je nach Form), (2,2,2,2,2,5) mit n = 15: 40 und 80,
(2,2,2,2,2,14) mit n = 24: 8448 und 16896, (2,2,2,2,2,2,3) mit n = 15: 40 und 80, (2,2,2,2,2,2,12) mit n = 24: 8448 und 16896.

## 5. Vermutet

* **S-freie Vermutung.** Für n ≥ 3k + 3 und k ≥ 1 hat jede ganzzahlige Funktion s ≠ t mit (a), (b), (m) und den richtigen Verteilungen nach Weglassen **jeder** Blattmenge D_k > 0.
  Sie wäre stärker als Fischers Vermutung. Gestützt nur durch Abschnitt 4.
* **Verschobene Fassung.** Auch s(x) = l(x ⊕ v, S) mit einem festen Merkmal v scheint nie besser zu sein als T. Eine Zufallssuche fand am Rand als Minimum immer den Wert eines echten Nachbarbaums ohne Verschiebung,
  nämlich 2, 2, 8, 28, 40 bei (6,1), (9,2), (12,3), (13,3), (15,4). Das wäre eine symmetrischere und stärkere Aussage.

## 6. Was für einen Beweis für alle n fehlt

1. Eine Formel für die Gewichte. Bei Raupen genügen (a), (b) und der Mittelwert, dort ist die Suche am aussichtsreichsten. Gefunden ist sie nicht. Bekannt ist nur: Die Gewichte sind nicht örtlich,
   Vierecke aus benachbarten Blättern allein reichen deutlich nicht.
2. Eine Induktion innerhalb der S-freien Klasse. Versucht wurde, eine Kirsche von T zu entfernen. Es fehlt eine obere Schranke für den Beitrag der Merkmale, bei denen die Kirsche zweifarbig ist.
3. Für viele Kirschen offenbar immer mehr Verteilungen aus (d), je größer n ist. Das ist die Hauptsorge: Die Klasse der nötigen Eigenschaften könnte mit n wachsen.

**Empfehlung.** Als Beweiswerkzeug für einzelne (n, k) ist der Zugang brauchbar und unabhängig von allen bisherigen Beweisen im Repo, also auch eine Gegenprobe für die laufende Arbeit an k = 4.
Als Weg zur ganzen Vermutung ist er offen: Ein nächster, klar begrenzter Auftrag wäre Punkt 1 für Raupen T gegen beliebige S.
Verworfene Ideen stehen in `../versuche/neuer-zugang.md`, die ersten Notizen in `IDEEN.md`.

## 7. Wiederholen

Python mit numpy, scipy, highspy. Je Aufruf höchstens 30 Minuten.

    python3 certify.py --control
    python3 certify.py 12 3
    python3 certify.py 14 3 0 4        # Teil 0 von 4, ebenso 1, 2, 3
    python3 certify.py 15 4 7 265 -v   # nur Form Nummer 7
    python3 nebenrechnungen/cutting.py zwoelf 3 25
    python3 nebenrechnungen/cutting.py schnee18 5 20 nopairs
    python3 nebenrechnungen/cutting.py bal18 5 20
    python3 nebenrechnungen/check_certify.py 15 4 6 4
    python3 nebenrechnungen/check_cutting.py 3 zwoelf 3
    python3 nebenrechnungen/adversary.py 3 25 2,2,2,2,2,2
    g++ -O3 -march=native -fopenmp nebenrechnungen/recoding.cpp -o recoding && ./recoding 9 2 50 1 1

Ausgaben in `ergebnisse/`. `n12.txt` ist am 23.12.2026 mit der jetzigen Fassung neu erzeugt. Die Läufe zu n = 10, 11, 13, 14 und ein Teil von n = 15 liefen mit einer gröberen Rundung (Nenner 2²²) als die jetzige Fassung, das macht die Schranken nur kleiner.
