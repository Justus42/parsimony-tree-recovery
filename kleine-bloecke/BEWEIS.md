# Gemeinsame Teilbäume mit höchstens drei Blättern genügen, für jede Blockzahl

**Status: behauptet, nicht geprüft.** Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Satz 1 und 2 sind kurze Handbeweise, Satz 3 ist rechnergestützt. Kein Mathematiker hat geprüft.
Eine frische, unbeteiligte Sitzung hat Text und Rechnung geprüft und keine Lücke gefunden (`../pruefungen/pr-078.md`). Ihre drei kleinen Befunde sind unten eingearbeitet.
In Lean geprüft sind zwei Teile (`../pruefungen/pr-082.md`): Aus P\* folgt die ganze Vermutung, und T gewinnt bei höchstens **sechs** gemeinsamen Blöcken. Alles Übrige hier bleibt behauptet.
Nachträglich berichtigt ist die Voraussetzung von Satz 1. Vorher stand dort „in Blöcke mit höchstens drei Blättern zerlegen lässt“, und das trifft wörtlich auf jedes Paar zu. Am Beweis ändert es nichts.
**Die ganze Vermutung ist nicht bewiesen.** Satz 1 führt sie auf eine verschärfte Aussage über kleinere Bausteine zurück, und die ist offen (Abschnitt 6).

*Block* heißt ein gewurzelter Teilbaum, den T und S gemeinsam haben. Es sei t = l(x,T), s = l(x,S), Δ(z) = Σ_x z^t(s − t). Die Vermutung für S sagt [z^k]Δ > 0 für k ≥ 1, n ≥ 3k + 3.

## 1. Aussagen

> **P\*(T,S):** Für alle a ≥ 0 und k ≥ 1 mit **n + 2a ≥ 3k + 3** ist [z^k] (1 + 2z)^a·Δ(z) > 0.

a = 0 ist die Vermutung für dieses Paar. a > 0 ist eine Glättung: Statt nur A_k(T) werden A_k(T), A_{k−1}(T), … gemischt, und der Bereich wächst passend mit.

> **Satz 1 (Rückführung).** Gilt P\* für alle Paare T ≠ S, deren **größte** gemeinsame Blöcke höchstens **drei** Blätter haben (Baupläne ohne gemeinsame Kirsche mit Blockgrößen aus {1, 2, 3}), außer für Nachbarbäume mit Größen (2,2,2,2), dann gilt P\* für alle übrigen Paare. Die Vermutung gilt dann für **alle** Paare.
> Dasselbe gilt für jeden festen Bauplan: Sind T' ≠ S' zwei Bäume auf m Blöcken ohne gemeinsame Kirsche (sonst fasst man die Kirsche zu einem Block zusammen), genügen für alle Blockgrößen zusammen die höchstens 3^m Größen aus {1, 2, 3}^m.

Für (2,2,2,2) ist n = 8 und nur k = 1 im Bereich der Vermutung, dort gilt sie (Δ = 2z − 2z²). P\* ist dort falsch, zum Beispiel ist [z³](1+2z)²Δ = 0.

> **Satz 2 (Schwerpunkt).** Sei Δ = (1 − z)H und e = H'(1)/H(1) − (n − 5)/3 der *Überschuss* aus `../versuche/m-stern.md`. Vergrößert man einen Block von d − 2 bzw. d − 3 auf d ≥ 4 Blätter, ist der Überschuss bei d ein gewichtetes Mittel der Überschüsse bei d − 2 und d − 3.
> Für jeden Bauplan wird der kleinste Überschuss über alle Blockgrößen also schon bei Größen aus {1, 2, 3} angenommen.

> **Satz 3 (rechnergestützt).** Lässt sich die Blattmenge in höchstens **neun** gemeinsame Blöcke zerlegen, so gilt P\* (außer bei (2,2,2,2)), also gewinnt T gegen S im ganzen Bereich n ≥ 3k + 3. Außerdem ist für diese Paare der Überschuss bei n ≥ 9 mindestens 2/15.

Neu an Satz 3 ist der Fall mit neun Blöcken, für beliebige Paare. Bis acht Blöcke ist es ein zweiter, viel kürzerer Beweis von Satz D (`../verschmelzen/BEWEIS.md`): dort 559 Millionen Familien in 14 Minuten, hier 14,7 Millionen Fälle in Sekunden.
Die Folgerung in `../gemeinsamer-schnitt/BEWEIS.md` (neun Blöcke mit gemeinsamem Schnitt) ist damit enthalten.

**Übernommen:** die Zählung mit X_d, Y_d (`../nachbarweg/BEWEIS.md`, dort die Quellen, vor allem Vu-Le) und die Paarliste `../sieben-bloecke/pairs.py`. Ob die Rückführung anderswo steht, wurde nicht gesucht.

## 2. Beweis von Satz 1

Ein Block mit d Blättern sendet seine Nachrichten a, b, ∗ mit Gewicht w_d = (X_d, X_d, Y_d), und w_d = w_{d−1} + 2z·w_{d−2} für d ≥ 3. Δ ist linear in w_d, wenn alles andere fest bleibt. Schreibe Δ(d) für das Paar, bei dem ein bestimmter Block d Blätter hat. Für d ≥ 4 setzt man die Rekursion einmal in sich ein:

    Δ(d) = Δ(d−1) + 2zΔ(d−2) = Δ(d−2) + 2zΔ(d−3) + 2zΔ(d−2) = (1 + 2z)·Δ(d−2) + 2z·Δ(d−3).             (1)

Multipliziert mit (1 + 2z)^a, Koeffizient bei z^k:

    [z^k](1+2z)^a Δ(d) = [z^k](1+2z)^{a+1} Δ(d−2) + 2·[z^{k−1}](1+2z)^a Δ(d−3).                            (2)

**Beide Terme liegen genau im Bereich,** wenn n + 2a ≥ 3k + 3 ist: links (n − 2) + 2(a + 1) = n + 2a ≥ 3k + 3, rechts (n − 3) + 2a ≥ 3(k − 1) + 3. Es geht nichts verloren und nichts wird verschenkt. Der erste Term ist nach Annahme > 0, der zweite auch, oder k − 1 = 0 und er ist 0 (kein Merkmal mit t = 0 hat s ≠ 0).
Die Paare rechts haben denselben Bauplan T' ≠ S', sind also wieder verschieden. Induktion nach n führt auf Blöcke mit höchstens drei Blättern.

Die Ausnahme (2,2,2,2) kommt nur aus (2,2,2,4) und (2,2,2,5), in jeder Reihenfolge. Dort genügt in (2), dass ihr Term **nicht negativ** ist (Hinweis des Prüfers). Mit Δ = 2z − 2z² ist

    [z^k](1+2z)^a Δ = 2^{k−1}·(2·C(a, k−1) − C(a, k−2)) ≥ 0      für 3k ≤ 2a + 5, also für 8 + 2a ≥ 3k + 3.

Bei (2,2,2,4) ist der zweite Term für k ≥ 2 positiv, und für k = 1 ist der erste gleich 2. Bei (2,2,2,5) ist der erste Term positiv. Satz 1 ist damit ein reiner Handbeweis. `check.py quick` rechnet beide Fälle zusätzlich nach. ∎

**Warum man (1+2z)^a braucht.** Mit der einfachen Rekursion fällt n − 1 am Rand aus dem Bereich, und n − 2 bei gleichem k auch. Der Faktor 1 + 2z mischt k und k − 1 im Verhältnis 1 : 2, das sind im Mittel 2/3 Änderungen für zwei Blätter, also genau der Kurs drei Blätter je Änderung.

## 3. Beweis von Satz 2

Aus (1) folgt H(d) = (1+2z)H(d−2) + 2zH(d−3). Bei z = 1 ist H(d) = 3H(d−2) + 2H(d−3) und H'(d) = 3H'(d−2) + 2H(d−2) + 2H'(d−3) + 2H(d−3). Für f = H'(1) − H(1)·((n−5)/3 + δ), mit dem jeweils passenden n, heben sich die Zusatzterme auf:

    f(d) = 3·f(d−2) + 2·f(d−3)      für jede Zahl δ.

Es ist H(1) = ½Σ_x(s − t)² > 0. Also ist e(d) das Mittel von e(d−2) und e(d−3) mit Gewichten 3H(d−2)(1) und 2H(d−3)(1). ∎

**Folge für große k.** Die offene Voraussetzung (S_δ) in `../grosse-k-aus-m/BEWEIS.md` und Vermutung M müssen nur noch für Paare gezeigt werden, deren größte gemeinsame Blöcke höchstens drei Blätter haben. (Bei einem Mindestabstand δ > 0 ab n ≥ 9 kommen die endlich vielen Paare mit 9 ≤ n ≤ 11 dazu.)

## 4. Beweis von Satz 3

**P\* für ein festes Paar ist eine endliche Rechnung.** Sei H = Σ_{i<L} h_iz^i. Schreibe *Spielraum* σ = n + 2a − 3k − 3 ≥ 0.

- a = 0: endlich viele k.
- a ≥ 1, σ ≥ 2: [z^k](1+2z)^aΔ = [z^k](1+2z)^{a−1}Δ + 2[z^{k−1}](1+2z)^{a−1}Δ, mit Spielraum σ − 2 und σ + 1. Induktion nach a.
- a ≥ 1, σ ∈ {0, 1}: Dann ist a = a₀ + 3b, k = k₀ + 2b. Für kleine b wird einzeln gerechnet. Ab k ≥ L und a ≥ k ist der Koeffizient, mal der positiven Zahl k!·(a−k+L)!·2^{L−k}/a!, gleich

      Σ_{i≤L} 2^{L−i}·k(k−1)…(k−i+1)·(a−k+i+1)…(a−k+L)·[z^i]Δ,

  ein Polynom in b vom Grad höchstens L. Sind sein Wert und alle Vorwärtsdifferenzen an einer Stelle > 0 (oder identisch 0), ist es ab dort > 0.

Alles sind Linearformen in den h_i, die nur von n und L abhängen (`rows.py`). Das Programm lässt Formen, die identisch 0 sind, still weg. Für die Differenzen ist das richtig, für den Wert selbst wäre es falsch. Das käme nur bei L = 1 vor, und L = 1 gibt es nicht. `small_blocks.cpp` setzt für jedes Paar auf m Blöcken und alle 3^m Größen die Zahlen h_i ein, **nur mit ganzen Zahlen**.

**Welche Paare?** Zwei Blöcke in einer gemeinsamen Kirsche sind zusammen ein Block. Danach können sie größer als 3 sein, dann greift Satz 1 für den Bauplan mit weniger Blöcken. Es genügen also Baupläne ohne gemeinsame Kirsche.

| Blöcke m | Baupläne | Fälle 3^m je Bauplan | vom Programm nicht bestätigt |
|---|---|---|---|
| 4 | 1 | 81 | 1, nämlich (2,2,2,2) |
| 5 | 2 | 486 | 0 |
| 6 | 18 | 13.122 | 0 |
| 7 | 146 | 319.302 | 0 |
| 8 | 2.237 | 14.676.957 | 0 |
| 9 | 41.038 | 807.750.954 | 0, zwei Minuten auf 4 Kernen |

*Überschuss.* Dasselbe Programm prüft für n ≥ 9 mit ganzen Zahlen e ≥ 2/15. Gleichheit gibt es bei 5 Blöcken einmal, nämlich (2,2,2,2,2). Für n ≥ 12 führt Satz 2 von einem Block mit ≥ 4 Blättern auf Paare mit n ≥ 9 zurück. Für 9 ≤ n ≤ 11 mit einem Block ≥ 4 ist direkt gerechnet (`check.py excess`, höchstens 8 Blöcke). ∎

## 5. Gegenproben

- (1) an 12 Zufallspaaren: alle drei Δ durch Auszählen aller Merkmale mit Sankoffs Algorithmus.
- `check.py exact` wiederholt m = 4 bis 8 in Python mit anderer Berechnung von Δ. **Die Linearformen kommen in beiden Programmen aus `rows.py`,** m = 9 lief nur in C++. Beide Programme stammen von mir.
- Kontrolle: Für n + 2a ≥ 3k + 2 ist die Aussage falsch, und das Programm beweist die verletzten Fälle nicht.

## 6. Was fehlt: P\* für beliebig viele kleine Blöcke

Offen ist P\* für alle Paare, deren größte gemeinsame Blöcke höchstens drei Blätter haben, vor allem für Paare aus lauter einzelnen Blättern. Satz 1 sagt nichts über die **Zahl** der Blöcke.

- **Suche.** `search.cpp` baut Paare aus vielen kleinen Umbauten bis 42 Blätter und prüft für jedes P\* für alle a und k auf einmal. 16 Millionen Paare, kein Gegenbeispiel ab n = 9. Mit dem falschen Bereich n + 2a ≥ 3k + 2 findet sie auf jeder Stufe welche. Gleitkomma, Stichprobe, nur ein Hinweis.
- **P\* steht zwischen zwei bekannten offenen Aussagen:** a = 0 ist die Vermutung, a → ∞ erzwingt Überschuss ≥ 0, also M. P\* verlangt damit mehr als die Vermutung. Fällt M, fällt P\*, die Vermutung aber nicht unbedingt.
- **Lange gemeinsame Ketten** (Blätter, die in T und S in derselben Reihenfolge an einem Weg hängen) lassen sich so nicht kürzen, siehe `../versuche/ketten-kuerzen.md`.
- **Noch kleinere Blöcke?** Für den Überschuss könnten Größen aus {1, 2} genügen: Bei allen Bauplänen mit 4 bis 6 Blöcken ist e(3) größer als der kleinere der Werte e(1), e(2) (`check.py three`). Das ist nur gerechnet. Es folgt nicht aus der Rekursion allein und sagt nichts über P\*.
- **Ein Block mehr** wäre rechenbar (zehn Blöcke, grob zwei Stunden), bringt die ganze Vermutung aber nicht näher.

## 7. Nachrechnen

```
cd kleine-bloecke
python3 check.py quick                        # 6 s
python3 check.py exact 7                      # 11 s; m = 8: exact 8 i 4 für i = 0..3, je 2,5 min
python3 check.py excess 7                     # ebenso 4, 5, 6 und 8
./run.sh 8 ; ./run.sh 9                       # Sekunden bzw. 2 Minuten, 4 Kerne, braucht g++ und numpy
g++ -O3 -march=native -fopenmp search.cpp -o /tmp/s; python3 rows.py 2 42 /tmp/r; /tmp/s 42 900 1 12000 5 /tmp/r
```
Ausgaben in `ergebnisse/`.

## 8. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 2: Stimmen die beiden Bereiche nach (2) genau, auch für k = 1? Ist die Ausnahme (2,2,2,2) vollständig behandelt?
2. Abschnitt 4: die Induktion bei σ ≥ 2 und die Restklassen von a modulo 3 für σ = 0, 1.
3. `rows.py`: Deckt `rows` alle (a, k) mit σ ∈ {0, 1} und a ≥ 1 ab? Eine eigene Fassung dieser Datei wäre die wichtigste unabhängige Probe.
4. `pairs.py` für m = 9: 41.038 Baupläne.
