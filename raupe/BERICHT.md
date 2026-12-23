# Raupe: Gibt es eine allgemeine Formel für den neuen Zugang?

Stand 23.12.2026, Claude Opus 5.6, Beweiser mit Sonderauftrag. Baut auf `../neuer-zugang/BERICHT.md` (PR 108) auf. Der ist inzwischen gegengelesen, keine Lücke gefunden (`../pruefungen/pr-108.md`), aber ohne Lean.
**Status: alles hier ist behauptet, nichts ist geprüft.** Ein eigenes Prüfurteil gibt es nicht. Der Schriftführer hat den Bericht gelesen, das Lemma in Abschnitt 4 nachvollzogen und einen Teil der Programme neu laufen lassen. Kein Mathematiker hat etwas davon gesehen, nichts steht in Lean.

## 0. Kurz

1. **Eine Formel für alle k ist nicht gefunden.** Die Vermutung für Raupen T und alle S ist damit nicht bewiesen.
2. **Es werden bei der Raupe keine neuen Eigenschaften nötig, soweit gerechnet.** Drei genügen: Submodularität, Einzelblätter höchstens 1, richtiger Mittelwert.
   Gleitkomma: alle n von 6 bis 13 mit den jeweils zwei größten k mit n ≥ 3k + 1. Exakt mit etwas mehr Eigenschaften: Raupen bis n = 17 (k = 4).
3. **Gegenproben für große Bäume** (n bis 90, ganzzahlig gerechnet) finden kein Hindernis. Sie prüfen nur eine Auswahl von Funktionen und sind deshalb kein Beleg, dass der Zugang immer trägt.
4. **Ein Muster gibt es**, eine Ungleichung zwischen drei benachbarten Stufen (Abschnitt 3). Als Beweisweg ist sie für große k heikel: Bei n = 3k + 2 scheitert sie ab n = 26,
   bei n = 3k + 3 schrumpft ihr Spielraum mit wachsendem n gegen 0.

## 1. Bezeichnungen

T ist die Raupe mit n Blättern, t(x) = l(x,T). s ist eine Funktion auf den Merkmalen mit s(x) = s(x mit vertauschten Farben), s(konstant) = 0, submodular, s ≤ 1 auf jedem Merkmal, bei dem nur ein Blatt
abweicht, und mit demselben Mittelwert wie t. Jedes s = l(·,S) erfüllt das. S_j ist der Mittelwert von s über A_j(T), d_j = S_j − j, N_j = |A_j(T)|. Zu zeigen wäre d_k ≥ 0 (und > 0 für S ≠ T).

## 2. Reichen die Eigenschaften?

**Gleitkomma** (`minimum.py`). Das kleinste N_k·d_k über alle solchen s:

| (n, k) | Lage | Minimum |
|---|---|---|
| (6,1), (7,1), (8,1), (9,1), (9,2), (10,2), (11,2), (12,2), (12,3), (13,3) | n ≥ 3k + 3 | 0 |
| (8,2), (11,3) | n = 3k + 2 | 0 |
| (7,2), (10,3), (13,4) | n = 3k + 1 | −3, −18,0, −105,3 |

Den Wert 0 nimmt schon s = t an, mehr ist also nicht möglich. Die Raupe verhält sich damit eine Stufe besser als verlangt.
Ohne die Bedingung an Einzelblätter (nur s ≥ 1) wird es bei (12,3) negativ (−19,7). Diese Bedingung ist also nicht entbehrlich.

**Exakt** (`strict.py`, Schlussrechnung in ganzen Zahlen, Methode `mean` aus `certify.py`): Der Beleg gelingt für die Raupe bei (9,2), (10,2), (11,2), (12,3), (13,3), (14,3), (15,4), (16,4) und (17,4),
kleinste exakte Schranke 0,2468. Benutzt werden hier zusätzlich die oberen Grenzen und s ≥ 1 aus (a) und (e) aus PR 108. Behauptet ist damit: Bei n = 16 und 17, k = 4 gewinnt eine Raupe T gegen jeden anderen Baum S.
Für andere Formen von T sagt das nichts. (18,5) wurde nach etwa 12 Minuten abgebrochen, dort gibt es kein Ergebnis.

**Gegenproben für große n** (`tangents.py`, ganzzahlig). Man verändert t ein wenig: eine Kante der Raupe wird billiger (s wird kleiner) oder eine innere Kante teurer (s wird größer). Mischt man beide so, dass der Mittelwert stimmt,
darf d_k nicht negativ werden. Dafür muss das größte Verhältnis „Wirkung auf Stufe k durch Wirkung im Mittel“ bei den billigeren unter dem kleinsten bei den teureren liegen.

| n | k | billiger, höchstens | teurer, mindestens | Abstand |
|---|---|---|---|---|
| 12 | 3 | 0,9009 | 1,2474 | 0,3465 |
| 18 | 5 | 0,9524 | 1,1850 | 0,2326 |
| 30 | 9 | 0,9818 | 1,1195 | 0,1377 |
| 60 | 19 | 0,9952 | 1,0632 | 0,0679 |
| 90 | 29 | 0,9978 | 1,0429 | 0,0450 |

Der Abstand fällt ungefähr wie 4/n und bleibt in allen gerechneten Fällen positiv. **Das ist nur ein Hinweis:** Geprüft sind Änderungen an je einer Kante, nicht alle zulässigen s.

## 3. Das Muster: drei benachbarte Stufen

Für passende Zahlen θ_j zwischen 0 und 1 gilt auf der ganzen Klasse (Gleitkomma, n = 7 bis 10, `theta_lp.py`)

    d_{j+1} − d_j ≤ θ_j · (d_j − d_{j−1}).

Größtes θ_j: n = 8: 0,849 und 0,310; n = 9: 0,894 und 0,548; n = 10: 0,922, 0,692 und 0,254 (jeweils j = 1, 2, 3). Für j über etwa n/3 gibt es kein θ_j ≥ 0 mehr.
`coupling.py` findet dieselben Zahlen, wenn man nur Merkmale der Stufen j − 1, j, j + 1 benutzt und nur zusammenhängende Blattabschnitte umfärbt. Der Beleg ist also einfach gebaut, seine Gewichte habe ich aber
nicht als Formel in n und j lesen können.

**Was daraus folgen würde.** Ist d_k < 0, dann drückt die Kette alle höheren Stufen nach unten, und der Mittelwert könnte nicht stimmen. Das geht auf, wenn eine Zahl E(n,k), die nur von den θ_j und N_j abhängt, nicht negativ ist.
Für n = 7 bis 10 ist sie genau dann positiv, wenn n ≥ 3k + 2 ist: 0,036 bei (8,2), −0,208 bei (7,2), −0,193 bei (10,3). Für die obersten Stufen ist dabei vereinfachend d_{j+1} ≤ d_j angenommen.
Das ist dort nicht bewiesen und gilt nach der Rechnung ganz oben auch nicht immer.

**Wo es eng wird** (`chain.py`). Schon eine einzige Änderung, die Kante neben der Endkirsche billiger zu machen, begrenzt θ_j nach oben. Damit ergibt sich eine obere Schranke für E(n,k):

| n − 3k | n = 12 / 11 | 30 / 29 | 60 / 59 | 90 / 89 | 150 / 149 | 300 / 299 |
|---|---|---|---|---|---|---|
| 3 | 0,402 | 0,272 | 0,175 | 0,125 | 0,076 | 0,037 |
| 2 | 0,152 | −0,017 | −0,125 | −0,183 | −0,241 | −0,288 |

Bei n = 3k + 2 kann diese Kette also ab n = 26 (−0,005) nicht mehr funktionieren, obwohl die Gegenproben aus Abschnitt 2 dort kein Hindernis zeigen. Bei n = 3k + 3 ist sie nicht ausgeschlossen, hat aber kaum Spielraum.
Wer sie dort benutzen will, braucht fast die bestmöglichen θ_j. Das spricht dafür, die Stufen gemeinsam statt paarweise zu behandeln.

## 4. Ein bewiesener Baustein (Handbeweis, ungeprüft)

Eine Raupe liest man von links: Der *Bezug* ist die Farbe, die gerade fortgesetzt wird. Weicht ein Blatt i vom Bezug ab, kostet das eine Änderung, und das nächste Blatt i + 1 ist frei und legt den neuen Bezug fest.
A_j(T) zerfällt so nach der Menge P der j abweichenden Stellen, und zu festem P gehören alle Wahlen der freien Farben. S(P) sei der Mittelwert von s über diese Wahlen (und den Farbtausch).

> **Lemma.** Sind a < b die beiden **letzten** Stellen von P und ist b höchstens das vorletzte Blatt, dann ist S(P) + S(P∖{a,b}) ≤ S(P∖{a}) + S(P∖{b}).

*Beweis.* Der Anfang vor dem letzten Bezug sei fest. Dahinter liegen fünf Teile: Bezugsteil, Blatt a, die Blätter zwischen a und b, Blatt b, der Rest. Ein Wort aus fünf Zeichen gibt ihre Farben an.
Zu P gehören 01010, 01011, 01100, 01101 und die vier vertauschten, zu P∖{b} 01000 und 01111, zu P∖{a} 00010 und 00011, zu P∖{a,b} 00000, jeweils mit Vertauschung. Weil über die Farbe des letzten freien Blatts
gemittelt wird, kommen beide Vertauschungen bei gleichem Anfang gleich oft vor. Submodularität (Durchschnitt und Vereinigung der Stellen mit 1) gibt

    01010 + 00000 ≤ 01000 + 00010        01011 + 00000 ≤ 01000 + 00011
    01100 + 11111 ≤ 01111 + 11100        01101 + 11111 ≤ 01111 + 11101

und dieselben vier vertauscht. In der Summe steht links jedes Wort zu P einmal und 00000, 11111 je viermal, rechts jedes Wort zu P∖{b} und P∖{a} zweimal. Das ist die Behauptung, mit 8 multipliziert. ∎

Nachgerechnet für n = 8 und 9 (`matchings.py`, Gleitkomma): Für die letzten beiden Stellen ist die Ungleichung nie verletzt. Für andere Paare ist sie es oft, zum Beispiel P = {1,3,5} ohne 1 und 3.
Genau das verhindert, das Lemma einfach über alle Paare zu mitteln: Dabei kämen die Merkmale einer Stufe verschieden oft vor.

## 5. Bewertung

* **Kein Ende des Zugangs gefunden.** Bei der Raupe deutet nichts darauf hin, dass mit k immer neue Eigenschaften nötig werden. Das ist ein Hinweis, kein Beweis. Bei Bäumen mit vielen Kirschen war es anders (PR 108, Abschnitt 4).
* **Was fehlt:** eine Kopplung, die alle Stufen zugleich gleichmäßig trifft. Die Kette aus Abschnitt 3 ist dafür der naheliegende, aber zu enge Weg.
* **Reichweite:** Selbst ein Beweis hier gälte nur für Raupen T (gegen alle S), nicht für die ganze Vermutung.
* **Empfehlung:** Diesen Weg vorerst nicht als Hauptweg verfolgen. Als Rechenwerkzeug für einzelne (n, k) ist der Zugang weiter brauchbar.

## 6. Wiederholen

Python mit numpy, scipy, highspy, `certify.py` aus `../neuer-zugang/`. Ausgaben in `ergebnisse/`.

    python3 minimum.py
    python3 strict.py 16 4
    python3 tangents.py 12 18 30 60 90
    python3 theta_lp.py 10
    python3 coupling.py
    python3 chain.py 12 30 60 90 150 210 300
    python3 matchings.py 8
