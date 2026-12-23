# Ideenrunde, Thema 1: Mehrere Blätter zugleich umfärben

Stand 23.12.2026, Claude Opus 5.6, Ideenrunde (Runde 12), 1. Auftrag. **Status: höchstens vermutet.** Nichts ist gegengelesen, nichts steht in Lean, kein
Mathematiker hat geprüft. Alle Programme stammen aus derselben Sitzung. Text und Rechnung: KI.

## Kurz

- **Eine Idee bleibt: der Paarfluss (Idee 6).** Man färbt höchstens zwei Blätter zugleich um und schiebt damit den Vorsprung von Stufe k − 1 nach Stufe k.
  Gilt er für ein Paar, dann ist der Vorsprung auf Stufe k nicht negativ. Kein Verstoß im Bereich n ≥ 3k + 3: alle Paare mit n = 9 und 10 (k = 2), darüber Suchen bis n = 42.
  Mit einzelnen Blättern ist dieselbe Aussage schon bei n = 12 falsch.
- **Dazu passt eine Zahl:** Kann man den Wert eines Merkmals mit höchstens r umgefärbten Blättern nicht erhöhen, dann ist er mindestens n/4 für r = 1 und **n/3 für r = 2** (Rechnung für alle n, siehe unten). Bei n/3 liegt auch die Grenze der Vermutung.
- **Gefallen sind die Ideen 1 bis 5** aus Teil A, mit Gegenbeispielen in Teil B.
- Ein Beweis fehlt völlig. Die einfachste feste Regel für den Fluss ist falsch (Teil C).

## Teil A: Ideen vor dem Lesen von `versuche/`

Geschrieben am 23.12.2026, gelesen war nur `lageanalyse/BERICHT.md`, Abschnitt 5 (und CLAUDE.md, die automatisch geladen wird).

**Grundbaustein (Fitch-Bahnen).** Wurzele T an einer Kante. Ein Vereinigungsknoten ist ein Knoten, an dem der Fitch-Algorithmus
{0} und {1} zu {0,1} vereinigt. Ihre Zahl ist l(x,T). Kehrt man alle Blätter unter einem solchen Knoten um, bleiben alle
Vereinigungsknoten und l(x,T) erhalten. Die Schicht {l(·,T) = k} zerfällt so in Nebenklassen linearer Räume der Dimension k
(mit globaler Umkehr k oder k+1), je eine pro zulässiger Knotenmenge U. Je Vereinigungsknoten entsteht ein zweifarbiges Paar von Blattgruppen,
die Gruppen spannen knotendisjunkte Teilbäume auf. Das ist die Menger-Packung von T, und umgefärbt werden ganze Gruppen.

**Idee 1: Mittel je Bahn.** Für jede Bahn O in der Schicht k ist das Mittel von l(·,S) über O mindestens k, eventuell erst
nach Mittelung über alle Wurzeln. Umgeht: kein Vergleich je Färbung, die Klasse hängt nur von T ab. Test: alle Bahnen, kleine n.
Eigener Verdacht: falsch bei Viererblöcken ab|cd gegen ac|bd, dort ist das Mittel 1,5 statt 2.

**Idee 2: Driftungleichung.** Sei K ein umkehrbarer Zufallsschritt auf der Schicht l(·,T) = k (zufällige Wurzel, zufälliges Element der
Bahn, dazu Umkehren einer Kantenseite von T oder zweier zugleich, sofern l(·,T) gleich bleibt). Gibt es c > 0 mit
`K l_S(x) − l_S(x) ≥ c (k − l_S(x))` für jedes x der Schicht, so folgt durch Summieren `Mittel(l_S) ≥ k`. Umgeht: die Aussage
ist punktweise, aber über den Schritt, nicht über l_S gegen l_T, und die Mittelung leistet die Stationarität. Test: LP über die
Gewichte der Zugarten und c, für n = 3k+3 (soll gehen) und n = 3k+2 (muss scheitern).

**Idee 3: Beide Werte zugleich anheben.** N(i,j) = Zahl der x mit l(x,T) = i, l(x,S) = j. Durch Umfärben entlang d neuer, in beiden
Bäumen kantendisjunkter Wege soll `N(k−d,k) ≤ N(k,k+d)` folgen. Das gibt zunächst nur die Summe Δ(T,S)+Δ(S,T). Umgeht:
Verluste werden mit Gewinnen aus einer anderen Schicht verrechnet. Test: Tabelle N für viele Paare.

**Idee 4: Schicht in zwei Teile zerlegen.** Eine Kante von T teilt U in U₁, U₂. Gilt die Ungleichung schon bei festen (|U₁|, |U₂|),
wenn beide Teile dünn besetzt sind? Umgeht: Umfärben nur innerhalb eines Teils, passt zur Induktion. Test: alle Kanten, kleine n.

**Idee 5 (Nebenidee): Nur ein Gipfel.** Q(z) = Δ(T,S)(z)/(1−z) hat die Koeffizienten Σ_{l_T ≤ k}(l_S − l_T). Die Zählpolynome der
Bahnen sind Paarungspolynome von Wegen, also reellnullstellig. Hat Q nur reelle Nullstellen oder ist es wenigstens log-konkav,
so genügt der Rand k = ⌊(n−3)/3⌋. Umgeht: ersetzt zwei Parameter durch einen. Test: Q exakt ausrechnen, auch bei n bis 33.

## Teil B: Was gefallen ist

Bezeichnungen: t = l(x,T), s = l(x,S). Bäume sind an einem Blatt gewurzelt, gezählt ist je Merkmal bis auf Vertauschen der Farben.

**Idee 1, Mittel je Bahn: falsch,** auch gemittelt über alle Wurzeln. n = 9, k = 2, T = ((((0,1),(2,3)),(4,5)),(6,7)), S ebenso mit ((0,2),(1,3)), Wurzelblatt 8. Die Bahn 1010…, 0110…, 1001…, 0101…
(Rest 0) hat t = 2, 2, 2, 2 und s = 1, 2, 2, 1, Mittel 1,5. Über alle Wurzeln gemittelt bleibt 1,533. Bei allen 324 getesteten Paaren mit n = 9, 12, 15 gibt es solche Bahnen. Richtig bleibt nur der Baustein:
Die Schicht zerfällt in solche Bahnen, und t ist darauf konstant.

**Idee 2, Driftungleichung: falsch** für jede Mischung der Zugarten mit nichtnegativen Gewichten. Bei n = 9, k = 2 gibt es zu Nachbarbäumen ein Merkmal mit t = s = 2, an dem fünf der sechs Zugarten s im Mittel senken und die sechste
(ein Blatt) nichts ändert (`witnesses.py`). Diese allein reicht auch nicht (LP, 0 von 25 Nachbarpaaren). *Grund:* Das Mittel stimmt, aber nicht jeder einzelne Punkt. Mit s², Blattzahlen von S und Gewichten beliebigen Vorzeichens ging es bei n = 12, k = 3 für 0 von 8 Nachbarpaaren (Gleitkomma).

**Idee 3, N(k−d,k) ≤ N(k,k+d) in jeder Zelle: falsch** bei n = 12, k = 3, sechs Kirschen: N(1,3) = 1, N(3,5) = 0, der Vorsprung selbst ist +29 (Fitch und Menger, `cells.py`). Auch N(k,k−d) ≤ N(k,k+d) fällt dort.
Bis n = 10 (alle Paare, k = 2) hielten beide, und bei n = 8, k = 2 fielen sie bei genau so vielen Paaren (2) wie die Vermutung. Kleine n täuschen also. Die Suche nach einer solchen Einbettung steht schon in `../neuer-zugang/IDEEN.md`, Punkt 4, dort ohne Ergebnis.

**Idee 4, feste Zahl von Änderungen auf jeder Seite einer Kante: falsch,** dasselbe Paar wie bei Idee 1. Seite {0,1,2,3} mit 2 Änderungen: Mittel von s − k ist −0,5 über 4 Merkmale.

**Idee 5, Nullstellen und ein Gipfel:** war schon gefallen (`../versuche/ideen-andere-gebiete.md`, `../versuche/rand-3k3.md`). Log-Konkavität hält, legt den Gipfel aber nicht fest.

## Teil C: Was neu bleibt, Idee 6 (Paarfluss)

Entstanden nach dem Lesen von `versuche/`, aus dem Scheitern von Idee 3.

**Kernaussage (vermutet).** Ein Merkmal *überspannt* k, wenn genau einer der Werte t, s höchstens k ist. Sein Gewicht sei w_k(x) = |s − k − ½|, sonst 0. Dann ist

    Σ_{t ≤ k} (s − t) = Σ_x w_k(x) =: R_k,   also  Vorsprung auf Stufe k = R_k − R_{k−1}.

(Bekannt aus `../neuer-zugang/IDEEN.md`, Punkt 4. Grund: s und t sind gleich verteilt.) **Paarfluss:** Für S ≠ T, k ≥ 1, n ≥ 3k + 3 lässt sich das ganze Gewicht w_{k−1} auf Merkmale verteilen, die sich vom Ausgangspunkt
in höchstens zwei Blättern unterscheiden (Vertauschen aller Farben ist frei), ohne an einer Stelle w_k zu überschreiten. Daraus folgt R_{k−1} ≤ R_k. Für das strenge „>“ muss irgendwo Platz übrig bleiben, das ist eine Zusatzaussage.
Gleichwertig (Heiratssatz): Jede Menge von Merkmalen hat genug Gewicht in ihrer Zwei-Blatt-Umgebung.

**Warum das Hindernis umgangen wird.**
- *Kein Vergleich je Färbung und kein Umbauweg.* Verglichen werden zwei Stufen desselben Paars. Alle Gewichte sind positiv, es gibt keine negativen Teile wie bei (A) und (B).
- *Die Sperre bei 4k fällt weg.* In Viererblöcken 0011 erhöht kein einzelnes Blatt den Wert, zwei Blätter aus verschiedenen Kirschen aber schon. Allgemein: Erhöht keine Änderung von höchstens r Blättern den Wert t, dann gilt für jeden Baum und jedes n

  | r | 1 | 2 | 3 | 4 |
  |---|---|---|---|---|
  | Schranke | 4t ≥ n | **3t ≥ n** | 8t ≥ 3n − 1 | 5t ≥ 2n − 1 |

  Beleg ist eine endliche Tabelle, die der Rechner für alle Paare von Teilbaumtypen nachprüft (`localmax_all_n.py`, behauptet, nicht gegengelesen). Von Hand ist nichts bewiesen. Kontrolle direkt an zufälligen Bäumen mit n = 6 bis 10.
- *Siebe aus `../methodentransfer/BERICHT.md`:* B bestanden (bei n = 8, k = 2 fällt der Fluss, dort bei 34 Paaren, die Vermutung bei 2). C bestanden (genau k). D bestanden (zwei Blätter). A heißt hier: Ein Beweis muss benutzen, dass s von einem Baum kommt.

**Was gerechnet ist** (exakt in ganzen Zahlen, maximaler Fluss):

| Test | Paare | ohne Fluss |
|---|---|---|
| n = 9, k = 2, alle S, jede Form von T (6) | 810.804 | 0 |
| n = 10, k = 2, alle S, jede Form von T (11) | 22.297.264 | 0 |
| n = 12, k = 3, S in festen Abständen aus der Liste, alle 37 Formen | 9.693 | 0 |
| n = 12 bis 24, Zufall und gezieltes Klettern, viele Kirschen und Viererblöcke | über 100.000 Läufe, mit Wiederholungen | 0 |
| n = 27 bis 42, k bis 13, gemeinsame Blöcke bis 16 Blätter, meist Nachbartausch | über 1.500 Läufe, mit Wiederholungen | 0 |
| *Gegenprobe:* nur **ein** Blatt, n = 12, k = 3, sechs Kirschen | 30.721 Läufe | 28.998 |

Der kleinste Quotient λ (Platz in der Umgebung geteilt durch Gewicht, kleinster Wert über alle Mengen) war am Rand n = 3k + 3 immer mindestens k/(k − 1), etwa 1,5 bei k = 3 und 1,111 bei k = 10, angenommen bei Nachbarbäumen. Oft ist λ genau R_k/R_{k−1}: Dann ist keine
Teilmenge knapper als das Ganze. Als allgemeine Schranke taugt k/(k − 1) nicht, denn bei sehr großem n gibt es knappere Paare (`../versuche/rand-additivitaet.md`).

**Was dagegen spricht.**
1. Der Paarfluss verlangt mehr als die Vermutung. Er kann falsch sein, ohne dass sie fällt.
2. Ab n = 11 gibt es keine vollständige Rechnung. Bei n ≥ 24 sind es Bäume aus symmetrischen gemeinsamen Blöcken, stark verschiedene Bäume nur bis etwa n = 27. V fiel erst bei 20, N erst bei 33 Blättern, und die knappsten bekannten Paare haben Tausende Blätter.
3. Eine Formel fehlt. Die einfachste Regel (Gewicht im Verhältnis zum freien Platz auf alle Ziele in der Umgebung verteilen) geht bei allen 96 getesteten Nachbarpaaren, aber bei stark verschiedenen Bäumen nur für 3 von 30 (n = 12) und 0 von 6 (n = 15), Überlastung bis zum 3,0-Fachen (`rule.py`).
4. Blattpaare kommen auch in den Tabellen von `../kleine-k/BEWEIS.md` vor (dort η). Neu ist, dass die Verteilung in einem Schritt von k − 1 nach k geht und alle Gewichte positiv sind. Ob das für alle k leichter wird, ist offen.

**Schnellster nächster Test.** (a) Die knappen Familien mit Hunderten Blättern: Fluss zwischen Klassen von Merkmalen statt einzelnen. (b) Zuerst die kleinere Aussage „jedes Merkmal, das k − 1 überspannt, hat in höchstens zwei Blättern Abstand eines, das k überspannt“.
Sie ist nötig für den Paarfluss, hielt in allen Rechnungen und liegt nahe an der n/3-Schranke. (c) Eine feste Regel nur für Nachbarbäume, dort ist die Vermutung schon geprüft.

**Einschätzung.** Einen Beweisversuch nur wert, wenn (a) hält. Dann ist es der erste Weg hier, bei dem n/3 aus einer örtlichen Regel kommt.

## Wiederholen

```
cd ideenrunde/1-umfaerben                                   # Python 3 mit numpy, scipy; g++ mit OpenMP
python3 test1.py ; python3 witnesses.py ; python3 cells.py  # Ideen 1, 3, 4 und Zeugen
python3 drift.py 9 2 25 A 1 ; python3 drift.py 12 3 8 B 1   # Idee 2
g++ -O3 -march=native -fopenmp all_pairs.cpp -o /tmp/ap && /tmp/ap 10 2     # Idee 3, alle Paare
g++ -O3 -march=native blocks.cpp -o /tmp/bl && /tmp/bl 6 45 2 20            # Idee 3, Suche
python3 localmax.py ; python3 localmax_all_n.py             # Schranken n/4, n/3
g++ -O3 -march=native -fopenmp flow_all.cpp -o /tmp/fa && /tmp/fa 10 2 2    # Paarfluss, alle Paare, etwa 15 min
g++ -O3 -march=native lift.cpp -o /tmp/lift && /tmp/lift 15 4 2 0 4 6 0     # Paarfluss, einzelne Merkmale
g++ -O3 -march=native liftblocks.cpp -o /tmp/lb && /tmp/lb 10 2 3 30 1 16,8,2,2,2,3   # Paarfluss, große n
python3 rule.py                                             # einfache Regel
```
Ausgaben in `1-umfaerben/ergebnisse/`, nur in Auswahl. Suchen mit Zeitgrenze liefern je nach Rechner andere Umfänge. `radius.cpp` misst den Abstand aus (b).
