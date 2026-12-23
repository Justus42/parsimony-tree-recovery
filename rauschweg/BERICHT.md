# J★ nicht bewiesen. Neu: der Vorsprung von T wächst, wenn man Rauschen wegnimmt

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. **J★ ist nicht bewiesen, die Vermutung auch nicht, auch für kein neues Paar.** Neu ist eine andere Aussage, der Rauschweg N. Er ist vermutet, bis neun Blätter exakt nachgerechnet. Aus ihm folgt die Vermutung ebenfalls. Nichts hier ist gegengelesen, kein Mathematiker hat geprüft, nichts steht in Lean.
Auftrag: J★ aus `../jede-kirsche/BERICHT.md` beweisen, auch nur für eine geschickt gewählte Kirsche.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| J★ | siehe `../jede-kirsche/` | **offen**, Beweis nicht gelungen |
| **N** (Rauschweg) | Verrauscht man alle Blattfarben gleich stark, wächst der Vorsprung von T, je weniger Rauschen bleibt | **vermutet** nahe am Rand n = 3k + 3. Alle Paare mit 6 bis 9 Blättern exakt, darüber Suchen |
| N ohne Bereichsgrenze nach oben | dasselbe für jedes n ≥ 3k + 3 | **widerlegt** (n = 15, k = 1 und n = 24, k = 2, exakt) |
| N ⇒ Vermutung | für dasselbe Paar und dasselbe k | behauptet, eine Zeile |
| Blattweg | Es gibt immer eine Reihenfolge der Blätter, in der jeder Schritt für T spricht | **widerlegt** (n = 8), bei n = 9, k = 2 aber für alle Paare richtig |
| Blattschritt | Das gilt für jedes Blatt als erstes | **widerlegt** (n = 9, 208 von 810.804 Paaren) |
| Formeln 1 bis 4 | Abschnitt 2 und 4 | behauptet, exakt nachgerechnet (`identities.py`) |

## 1. Der Rauschweg N

t = l(x,T), s = l(x,S), W = s − t über alle 2ⁿ Färbungen x mit Farben ±1. w(x) = [z^k](1+2z)^a z^{t(x)}. Für a = 0 ist w = 1 genau auf A_k(T). Der Vorsprung ist Σ_x w(x)·W(x).

Rauschen mit Stärke 1 − r heißt: Jedes Blatt behält seine Farbe mit Wahrscheinlichkeit r, sonst wird sie neu ausgewürfelt. x′ sei das verrauschte Merkmal und

    F(r) = Σ_x w(x) · E[ W(x′) ].

F(1) ist der Vorsprung aus der Vermutung. F(0) = 0, denn alle Bäume mit n Blättern haben dieselbe Längenverteilung.

> **N.** Für T ≠ S wächst F auf [0, 1], also F′(r) ≥ 0.

**N ⇒ Vermutung.** Das Integral von F′ über [0, 1] ist der Vorsprung. Er ist also ≥ 0, und er ist > 0, sobald das Polynom F nicht konstant ist, also schon wenn F′ an einer Stelle positiv ist. *Nachtrag des Schriftführers:* Dass F für T ≠ S nie konstant ist, ist hier nicht gezeigt. Aus N mit F′ ≥ 0 allein folgt nur „mindestens gleich gut“, für die Vermutung braucht man zusätzlich F′ > 0 an einer Stelle.

**Vorteile gegenüber J★.** S und T behalten alle Blätter, der Kopplungsterm aus `../jede-kirsche/BERICHT.md`, Abschnitt 5, tritt nicht auf. Man muss nichts auswählen. Die Aussage hat nahe am Rand spürbar Abstand.

**Was N nicht leistet.** N verlangt **mehr** als die Vermutung. Ein Beweisansatz für alle r fehlt.

### Bereich

Bei wenigen Änderungen und vielen Blättern ist N falsch: n = 15, k = 1 und n = 24, k = 2 (`identities.py`, Punkt 5 und 6). Der Grund: Ein fast einfarbiges, stark verrauschtes Merkmal misst nur die Form der Bäume, nicht ihre Verwandtschaft, und die Form kann S bevorzugen. Gebraucht wird N aber nur dort, wo die Vermutung offen ist, also ab k = 5 und unter den geprüften Schranken aus `../STATUS.md`. Dort fand die Suche nichts.

### Belege

- **Exakt, ganze Zahlen, T je Form einmal, S alle Bäume** (`exhaustive.py`): (n, k, a) = (6,1,0), (6,2,2), (7,1,0), (7,2,1), (7,3,3), (8,1,0), (8,2,1), (9,2,0). Bei n = 9 sind das 810.804 Paare. F′ ≥ 0 auf ganz [0, 1] in jedem Fall, bewiesen je Paar über Bernstein-Koeffizienten.
- **Gezielte Suche, Gleitkomma** (`search.py`, je 45 Sekunden) am Rand (12,3,0), (13,4,1), (15,4,0) und bei (14,3,0): kleinster normierter Anstieg 0,14, 0,18, 0,23 und 0,65. Bei n = 15 nur 3.102 Auswertungen, das ist wenig.
- **Große Bäume, nur r nahe 0, Gleitkomma** (`pair_level.py`): (18,5), (30,9), (24,3), (28,4), (33,5), (54,10) alle positiv, kleinster normierter Wert 0,07 bei (24,3), am Rand 0,29 und 0,35. Die Suche ist nur ein Hinweis: Bei (24,2) übersah sie in 40 Sekunden ein Gegenbeispiel, das ein früherer Lauf gefunden hatte.

## 2. Zerlegung nach Blattmengen

Für eine Blattmenge B sei ŵ(B) der Mittelwert von w(x)·Π_{i∈B} x_i, Ŵ(B) ebenso, c(B) = ŵ(B)·Ŵ(B) und C_d die Summe der c(B) über alle B mit d Blättern. Dann ist F(r) = 2ⁿ·Σ_d C_d r^d (Punkt 1 in `identities.py` für r = 1). N heißt Σ_d d·C_d r^{d−1} ≥ 0.

**Blattpaare (r nahe 0).** Für zwei Blätter i, j laufe v über die inneren Knoten auf dem Weg von i nach j, m_v sei die Blattzahl des Astes, der dort abzweigt. Mit g_m(z) = Zahl der Färbungen eines gewurzelten Baums mit m Blättern, deren Wurzelfarbe + oder unentschieden ist, nach Änderungen sortiert, gilt

    2ⁿ·ŵ({i,j}) = [z^k] (1+2z)^a · 2(1−z) · Π_v g_{m_v}(z)
    ŝ({i,j})    = −½ · Π_v ( 2/3 + (1/3)·(−1/2)^{m_v} ).

Die erste Formel ist im Kern schon in `../versuche/nachbarweg.md` erwähnt. C₂ ≥ 0 ist also eine Ungleichung über Weglängen in zwei Bäumen, ohne Färbungen. Nötig für N, reicht allein nicht. Für Mengen ab vier Blättern fehlt, wie schon in `../versuche/m-stern.md` vermerkt, eine Summation.

Einzelne C_d sind oft negativ, vor allem für große d. Stufe für Stufe geht es also nicht.

## 3. Der Blattweg und warum er fällt

g(A) = Σ_{B⊆A} c(B) ist das, was vom Vorsprung übrig bleibt, wenn man nur die Farben der Blätter in A kennt. Gäbe es immer eine Reihenfolge der Blätter, in der g beim Weglassen nie steigt, wäre die Vermutung bewiesen (g(∅) = 0).

- n = 6, 7 und 9: für alle Paare gibt es eine solche Reihenfolge. **n = 8: nein**, 96 von 41.576 Paaren bei k = 1 und 48 bei k = 2, a = 1. Beispiel k = 1: T = (0,(3,((((5,6),2),(4,1)),7))), S = (0,((((((1,5),2),6),3),7),4)).
- Eine Reihenfolge, die nur von T oder nur von S abhängt, gab es bei keinem der getesteten Bäume (n = 6 bis 9, Gleitkomma, S teils nur in Stichproben).
- **Erster Schritt.** r_i und ρ_i seien die Fitch-Zustände (+1, 0, −1) von T − i und S − i an der Stelle von i. Lässt man i als erstes weg, steigt g genau dann nicht, wenn

      [z^k] (1+2z)^a (1−z) Σ_y z^{l(y, T−i)} ( |r_i| − r_i ρ_i ) ≥ 0        (Punkt 2 in identities.py).

  Das gilt bis n = 8 für jedes Blatt, bei n = 9, k = 2 für 208 Paare nicht.
- **Beweisidee ohne S:** Jede Färbung mit m − 1 Änderungen und Wurzelfarbe + umkehrbar eindeutig auf eine mit m Änderungen abbilden, bei der nur + zu − wird. Für m = 1 geht das bei allen Bäumen mit 5 bis 8 Blättern, für m = 2 nicht (14 von 23 Formen bei 8 Blättern, 51 von 98 bei 10, `injection.py`).

## 4. Weitere gefallene Ansätze für J★

Gleitkomma, kleine Stichproben, Wegwerfprogramme, nicht im Repo. Kurzfassung in `../versuche/rauschweg.md`.

**Münzform.** Löst man die Kirschen von T nacheinander auf, ist jede mit Wahrscheinlichkeit ½ gleichfarbig (n sinkt um 1) oder verschieden (n sinkt um 2, eine Änderung). t ist also die Zahl der „verschieden“-Würfe, und

    |A_k(T)| = C(p+k, k)·2^{k+1} + C(q+k−1, k−1)·2^k,   p = n − 1 − 2k,  q = n − 2k

(Terme mit p < 0 oder q < 0 fallen weg, Punkt 4 in `identities.py`). Der Bereich n ≥ 3k + 3 heißt p ≥ k + 2: mindestens zwei „gleich“-Würfe mehr als „verschieden“-Würfe. Das erklärt die Grenze, ergab aber keinen Beweis. Diese Induktionsannahmen, die S als Funktion mitführen, sind gefallen:

1. Eine Reihenfolge der Kirschen, bei der jeder einzelne Schritt ≥ 0 ist (n = 5 bis 8: fällt für alle getesteten Paare).
2. Dieselbe Ungleichung für die verklebten Zwischenzustände (fällt bis n = 11).
3. Verteilung des Vorsprungs auf die Knoten von T (fällt für n = 5 bis 9), auch auf die Knoten von S.

**J★ enthält M.** Lässt man in J★ a gegen unendlich gehen, bleibt eine Ungleichung, aus der per Induktion M folgt (von Hand, nicht nachgerechnet). Jeder Beweis von J★ beweist also auch M, das in `../versuche/m-allgemein.md` nicht gelang.

## 5. Empfehlung

1. **Gegenspieler für N** im offenen Bereich (k ≥ 5, unter den geprüften Schranken), vor allem mittlere r und Paare mit wenigen Unterschieden. Fällt N dort, ist der Weg zu Ende.
2. Hält N: erst C₂ ≥ 0 für alle Bäume beweisen, das ist die einfachste notwendige Bedingung und kommt ohne Färbungen aus. Erst danach lohnt sich der Rest.

## 6. Wiederholen

```
cd rauschweg                                  # Python 3 mit numpy und scipy
python3 identities.py                         # 2 s, exakt
python3 exhaustive.py 8 1 0 0 1               # n k a Teil Teile; n = 9: „9 2 0 0 4“ bis „9 2 0 3 4“, je 3 min
python3 injection.py                          # 1 s
python3 search.py 15 4 0 45 11                # n k a Sekunden Startzahl
python3 pair_level.py 30 9 0 40 11
```
Ausgaben in `ergebnisse/`. Suchen mit Zeitgrenze liefern je nach Rechner andere Umfänge.

**KI-Nutzung:** Text, Rechnungen und Programme stammen von Claude Opus 5.6. **Quellen:** nur die genannten Ordner dieses Repos. Walsh-Zerlegung, Rauschoperator und Bernstein-Koeffizienten sind Standardwerkzeuge. Den Rauschoperator benutzt schon `../stark-verschieden/BEWEIS.md`, dort für einen anderen Zweck. Ob N anderswo steht, wurde nicht gesucht. Aus dem Repo von Pomirleanu wurde nichts benutzt.
