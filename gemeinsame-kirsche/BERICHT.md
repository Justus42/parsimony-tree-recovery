# Ein gemeinsamer Induktionsschritt für T und S: Kirsche von T aus beiden Bäumen entfernen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. **P⁺ und die Vermutung sind damit für kein neues Paar bewiesen.** Kein Mathematiker hat geprüft, nichts steht in Lean.
Lemma 1, Satz 1, 1a und 2, „Ohne Potenzreihen“ und die Rechnung bis acht Blöcke hat eine frische Sitzung gegengelesen und nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-124.md`). Ihre drei Ergänzungen sind eingearbeitet. Der Rest ist nicht gegengelesen. J∃ selbst ist vermutet.
Auftrag: P⁺ (`../viele-tausche/BEWEIS.md`) für beliebige Paare, ohne Zerlegung in Umbaustellen und ohne gemeinsame Kante.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| J für **jede** Kirsche | Entfernt man eine beliebige Kirsche von T aus T **und** S, dann wird kein Koeffizient von F größer | stimmt exakt für alle Paare mit höchstens 8 gemeinsamen Blöcken, **falsch bei n = 15** (widerlegt durch Rechnung) |
| **Vermutung J∃** | Dasselbe für **mindestens eine** passende Kirsche von T | vermutet, **offen**, kein Gegenbeispiel in der Suche (n = 11 bis 17, bis n = 26 nur die Ordnung 1) |
| Satz 1 | Aus J∃ folgen P⁺ und die ganze Vermutung für alle k | behauptet, gegengelesen (Handbeweis, stützt sich auf `../viele-tausche/`) |
| Satz 2 | Exakte Zerlegung: Vorsprung = zwei kleinere Vorsprünge + Rest, und im Rest kommt der Vorsprung nicht mehr vor | behauptet, gegengelesen (Handbeweis) |
| „An mindestens einem Ende von T ist der Rest ≥ 0“ | stimmt für alle Paare aus 7 oder 8 einzelnen Blättern, **falsch bei n = 11** | widerlegt durch Rechnung |
| Beweis von J∃ | nicht gelungen, Gründe in Abschnitt 5 | offen |

Neu ist die Form des Schritts. Er braucht keine gemeinsame Kante und verkleinert beide Bäume zugleich, statt S an T anzugleichen. Die Regeln in `../versuche/kirschen-induktion.md` und Behauptung D sind andere Aussagen. Ob J∃ anderswo steht, wurde nicht gesucht.

**Bezeichnungen** wie in `../viele-tausche/BEWEIS.md`: t = l(x,T), s = l(x,S), Σ_x z^t(s − t) = 2z(1 − z)R, u² = 1 + 2wu³, z = wu³, F(T,S) = R·u^{8−n}, F = 0 für T = S. *Nichtnegativ* (⪰ 0) heißt: alle Koeffizienten in w sind ≥ 0. P⁺ sagt: Alle Koeffizienten von F sind > 0.
T − ij ist T ohne die Blätter i, j. Eine *Kirsche* sind hier zwei **einzelne** Blätter, die in T am selben Knoten hängen.

## 1. Die Vermutung J∃

Für ein Paar T ≠ S und eine Kirsche {i, j} von T heiße **J(i,j)** die Aussage

    F(T,S) − F(T−ij, S−ij) ⪰ 0.

In S dürfen i und j beliebig weit auseinander hängen. Eine Kirsche {i,j} von T heißt *passend*, wenn T−ij ≠ S−ij ist und (T−ij, S−ij) nicht das Paar (2,2,2,2).

> **Vermutung J∃.** Hat das Paar T ≠ S mindestens neun gemeinsame Blöcke, dann gilt J(i,j) für mindestens eine passende Kirsche von T.

**J(i,j) für jede Kirsche ist falsch.** n = 15 (von zwei Programmen dieser Sitzung gezählt, `check.py`, Punkt 8):

    T = (0,(3,((5,13),(((6,(9,(((((11,10),7),12),8),4))),1),(14,2)))))
    S = (0,(3,(((2,14),(12,(8,((9,(6,1)),4)))),(7,((11,10),(5,13))))))

Für {10,11} ist die Differenz 7, **−1**, 147/2, 172, …, für die drei anderen Kirschen {0,3}, {2,14}, {5,13} sind die Koeffizienten positiv (6, 19, … oder 8, 25, …). S hat alle vier Kirschen von T auch. Für Kirschen, die S **nicht** hat, fand eine kurze Suche bis n = 14 keinen Verstoß (Programm nicht im Repo).
Für P⁺ und für Fischers Vermutung ist das kein Gegenbeispiel.

**Ohne Potenzreihen.** Sei D_k(T,S) = Σ_{x∈A_k(T)} (l(x,S) − k), also der Vorsprung aus Fischers Vermutung. Aus J(i,j) folgt für n ≥ 3k + 3

    D_k(T,S) ≥ D_k(T−ij, S−ij) + 2·D_{k−1}(T−ij, S−ij).

*Beweis.* Formel (1) aus `../viele-tausche/BEWEIS.md`: [z^k]Δ = 2[w^{k−1}] F(T,S)·u^{n−3k−3}. Ebenso ist [z^k](1 + 2z)Δ(T−ij, S−ij) = 2[w^{k−1}] F(T−ij, S−ij)·u^{n−3k−3}, weil 1 + 2z = u² genau die zwei fehlenden Blätter ausgleicht. Für n ≥ 3k + 3 ist u^{n−3k−3} ⪰ 0. ∎
Diese Form allein reicht für eine Induktion nicht, denn n − 2 ≥ 3k + 3 ist am Rand verletzt. J(i,j) reicht, weil in F kein k vorkommt.

**Sonderfall gemeinsame Kirsche (L).** Sind i, j auch in S eine Kirsche, dann ist J(i,j) gleichwertig zu u^{7−n}·(R(T',S') − R(T'−i, S'−i)) ⪰ 0, wo T', S' nur eines der beiden Blätter haben und n ihre Blattzahl ist. (Zwei Blätter statt eines: R[2] = R[1] + 2zR[0].) Auch L ist also nicht immer wahr.

## 2. Satz 1: J∃ genügt

> **Satz 1.** Gilt J∃, dann gilt P⁺ für alle Paare T ≠ S außer (2,2,2,2) und damit die Vermutung für alle k.

*Beweis.* Induktion nach n. Paare mit höchstens acht gemeinsamen Blöcken sind in `../viele-tausche/` erledigt (behauptet, gegengelesen). Gerechnet ist dort für Blöcke mit einem oder zwei Blättern. Größere Blöcke führt die Rekursion F(d) = F(d−2) + 2wF(d−3) darauf zurück, und dabei wächst die Zahl der Blöcke nie: d → d−2 lässt sie gleich, ein fehlender Block macht sie kleiner. Sonst wähle {i,j} nach J∃. F(T−ij, S−ij) hat nach Annahme nur positive Koeffizienten, also auch F(T,S). Der Schluss auf die Vermutung ist Satz 1 aus `../viele-tausche/`. ∎

Passende Kirschen gibt es immer, J∃ scheitert also nicht schon daran:

> **Satz 1a.** Jedes Paar T ≠ S mit mindestens neun gemeinsamen Blöcken hat eine passende Kirsche.

> **Lemma 1.** Sei n ≥ 9 und T ≠ S. Dann hat T eine Kirsche {i, j} mit T−ij ≠ S−ij.

*Beweis von Lemma 1.* Nimm an, bei jeder Kirsche seien die Restbäume gleich. Wähle zwei disjunkte Kirschen {i,j}, {k,l} von T, Z sei die Menge der übrigen Blätter, |Z| ≥ 5. Es ist T|Z = S|Z.
In S−kl = T−kl ist {i,j} eine Kirsche, in S−ij = T−ij ist es {k,l}. Hingen beide in T an verschiedenen Kanten von T|Z, so wäre S an beiden Stellen festgelegt, also S = T. Also hängen alle vier Blätter in T und in S an derselben Kante e von T|Z, und T, S unterscheiden sich nur in der Anordnung von i, j, k, l an e.
T|Z hat zwei disjunkte Kirschen C₁, C₂. Nenne C schlecht, wenn e eine der beiden Kanten zu den Blättern von C oder die Kante über C ist. Wegen |Z| ≥ 5 haben C₁ und C₂ keine dieser Kanten gemeinsam, also ist eine der beiden nicht schlecht, etwa C = {g,h}. Dann ist {g,h} auch eine Kirsche von T, und nach dem Entfernen von g, h bleiben auf beiden Seiten von e Blätter von Z übrig. Dabei kann e mit einer Nachbarkante verschmelzen. Das schadet nicht, denn an der Nachbarkante hängt keines der vier Blätter. Die Anordnung an e bleibt damit in beiden Bäumen ablesbar, also T−gh ≠ S−gh. Widerspruch. ∎
(Bei n = 8 ist das Lemma falsch, bei n = 9 und 10 für alle Formen nachgezählt, `check.py`, Punkt 6.)

*Beweis von Satz 1a.* Es ist n ≥ 9. Wähle {i,j} nach Lemma 1. Ist (T−ij, S−ij) nicht (2,2,2,2), ist nichts zu tun. Sonst seien c₁, …, c₄ die vier gemeinsamen Kirschen des kleineren Paars, n = 10. {i,j} hängt in T an einer Stelle, i und j in S an je einer. Jede dieser drei Stellen zerlegt höchstens eines der c_a in zwei einzelne Blätter.
Mit i und j sind das höchstens 4 + 3 + 2 = 9 Blöcke, und neun nur, wenn drei verschiedene c_a zerlegt werden. Dann ist das vierte, etwa c₄, eine Kirsche von T und S. Im Paar (T−c₄, S−c₄) ist {i,j} Kirsche von T, aber nicht von S. Es ist also verschieden und nicht (2,2,2,2). ∎

## 3. Satz 2: exakte Zerlegung

{i,j} sei eine Kirsche von T, l das nächste Blatt, also ((i,j),l) ein Ende von T. T'' = T−ijl, S'' = S−ijl, y eine Färbung der übrigen Blätter, t'' = l(y,T''), s'' = l(y,S''), r ∈ {1, −1, 0} die Nachricht von T'' an der Stelle des Endes. s(a,b,c) ist die Änderungszahl von S mit den Farben a, b, c an i, j, l, ein Punkt heißt: Blatt fehlt.

> **Satz 2.** F(T,S) = F(T−ij, S−ij) + 2w·F(T−ijl, S−ijl) + Br mit
>
>     Br = u^{8−n}/(2z(1−z)) · Σ_y z^{t''} · Σ_{c=±1} { z^{[r=−c]}·[ s(c,c,c) − s(·,·,c) + z·( s(c,−c,c) + s(−c,c,c) − 2s(·,·,c) − 2 ) ]
>                                                       + z·[ s(c,c,−c) − s'' − 1 ] }.

*Beweis.* In T kosten die Farben (c,c,c) an i, j, l zusätzlich zu t'' genau [r=−c], (c,−c,c) und (−c,c,c) genau 1 + [r=−c], und (c,c,−c) genau 1. Damit ist Δ(T,S) eine Summe über y. Davon zieht man u²Δ(T−ij, S−ij) = (1 + 2z)·Σ_yΣ_c z^{t''+[r=−c]}(s(·,·,c) − t'' − [r=−c]) und 2zΔ(T'',S'') ab. Alle Glieder mit t'' heben sich weg. Die Potenzen von u passen, denn 2w·u^{8−(n−3)} = 2z·u^{8−n}. ∎

**Was das bringt.** In Br steht nirgends mehr s'' − t'', nur noch, wie S an drei Stellen auf ein neues Blatt reagiert. Die ersten beiden Summanden sind Vorsprünge kleinerer Paare. J(i,j) heißt: **Br ⪰ −2w·F(T−ijl, S−ijl).** Ist {i,j,l} ein gemeinsamer Block ((i,j),l), dann ist Br = 0, und Satz 2 ist die bekannte Rekursion (4) aus `../viele-tausche/`.
Für Enden aus zwei benachbarten Kirschen ((i,j),(l,m)) definiert man Br ebenso, l ist dann ein Blatt der Nachbarkirsche.

## 4. Rechnung

**Exakt, alle Ordnungen in w** (`step.py`, benutzt `../viele-tausche/nonneg.py`): J(i,j) gilt für **jede** Kirsche und alle Paare mit höchstens **acht** gemeinsamen Blöcken beliebiger Größe, L ebenso. Bei acht Blöcken sind das 1.902.102 Fälle für J und 6.610.584 für L, kein Verstoß.
Liegt {i,j} in einem größeren gemeinsamen Block mit d ≥ 3 Blättern, erfassen J und L das nicht. Auch dann stimmt es: Die Differenz ist 2w·F(d−3), und das ist ⪰ 0 nach P⁺ bis acht Blöcke, oder 0. Satz 1 braucht diesen Fall nicht.
*Warum Blöcke mit 1 und 2 Blättern genügen:* F(T,S) und F(T−ij, S−ij) sind linear in jedem anderen Block, beide erfüllen F(d) = F(d−2) + 2wF(d−3) ab d = 3, also auch ihre Differenz. Bei d − 3 = 0 fehlt der Block, und man hat einen Fall mit weniger Blöcken (oder T = S, dann ist alles 0).

Für P⁺ selbst ist das nichts Neues, dort waren acht Blöcke schon gerechnet.

**Suche** (Gleitkomma, Hinweis, kein Beleg):

| Suche | Umfang | kleinster Wert |
|---|---|---|
| jede Kirsche, (F(T,S) − F(T−ij,S−ij)) / 2wF(T−ijl,S−ijl) (`search.cpp`, Modus 0) | n = 12: 2,6 Mio., n = 15: 0,36 Mio., n = 17: 70.000 Paare | 0,375, **−0,125**, 0,2 |
| beste passende Kirsche, (F(T,S) − F(T−ij,S−ij)) / F(T,S) ab Ordnung 1 (Modus 2) | n = 11: 1,8 Mio., n = 13: 1,4 Mio., n = 15: 0,31 Mio., n = 17: 57.000 Paare | 0 (kleines Paar aus vier Blöcken, dort genau 0), 0,111, 0,091, 0,115 |
| beste Kirsche, nur Ordnung 1 (`low_orders.cpp`) | n = 16: 208.000, n = 20: 89.000, n = 26: 32.000 Paare | 0,091, 0,086, 0,091 |

- Ordnung 0 ist harmlos: Dort zählt F(0) = ½Σ(s − 1) über die Merkmale mit einer Änderung in T, und jede Aufteilung von T−ij kommt von einer aus T, bei der S mindestens so viele Änderungen hat.
- Das Gegenbeispiel bei n = 15 kam erst nach Minuten. Bis n = 12 sah „jede Kirsche“ fehlerfrei aus, wie schon Aussage V in `../versuche/kirschen-induktion.md`. **Bei n = 15 und 17 ist die Suche zu J∃ dünn.** Sie kann genauso noch fallen.

**Unabhängige Probe** (`check.py`, etwa 10 Sekunden, Sankoff statt Nachrichten, Brüche): J an zufälligen Paaren, die Formel aus Satz 2, alle Gegenbeispiele hier.

## 5. Woran der Beweis hängt

**Gefallen** (alle Zahlen exakt, `check.py`), neben „jede Kirsche“ aus Abschnitt 1:

1. **„An einem Ende von T ist Br ⪰ 0.“** Damit wäre F direkt eine Summe nichtnegativer Terme. Stimmt für alle Paare aus 7 oder 8 einzelnen Blättern (`ends.py`, exakt). Falsch bei n = 11:
   T = (0,(((1,(((5,(8,10)),6),7)),4),((2,9),3))), S = (0,((4,1),(3,(2,(9,(10,(8,(5,(7,6))))))))). T hat nur zwei Enden, Br beginnt dort mit 2, **−2**, 3 und mit 2, **−3**, 3. J(i,j) hält an beiden (2, 6, 27 und 2, 5, 19).
2. **„Br ist höchstens ein bisschen negativ.“** Falsch: Bei n = 9 gibt es ein Ende mit Br ≈ −0,58·F bei Ordnung 24 (Punkt 5 in `check.py`). Ein Beweis muss den Vorsprung des kleineren Paars also wirklich benutzen.
3. **J für beliebige zwei Blätter.** Falsch schon bei n = 7 (0, −2, −8, …). Es muss mindestens eine Kirsche sein.
4. **Gemischte Differenzen.** Man möchte J(i,j) beweisen, indem man eine zweite Kirsche {k,l} entfernt. Die Differenz der beiden Differenzen ist aber nicht ⪰ 0, falsch bei n = 8.

**Der eigentliche Grund.** Zwei Dinge fehlen zugleich.
- *Br nach unten abschätzen.* In Br steht im Kern, wie oft S an einer Stelle „unentschieden“ sendet, gewichtet mit den Änderungen von **T**. Dafür gibt es für beliebige S keine Schranke. Das Vorzeichen dieser Abweichung wechselt (D_z in `../ecken-summe/BERICHT.md`, Abschnitt 4), und die Störung kann beliebig groß werden (Satz 4 in `../zusammenfuegen/`).
- *J∃ trägt sich nicht selbst.* Für hohe Ordnungen wächst F bei unveränderten Umbauten je Blatt um den Faktor 2/√3. Als Annahme gibt es nur F(n) ⪰ F(n−2), in diesem Maßstab nur das ¾-Fache des alten Vorsprungs. Nach vielen Schritten bleibt davon nichts übrig, womit man die Störung bezahlen könnte. Eine Induktion braucht also eine **stärkere** Annahme als J∃, etwa dass der Vorsprung mit der Zahl der Unterschiede mitwächst. Diese Größenordnungen sind gerechnet und überschlagen, kein Satz.

**Was es trotzdem ändert.** Im selben Maßstab verlangt J(i,j) nur Br ≥ −¼·Vorsprung. Bisher war offen, mit welcher Zahl die Störung an den Vorsprung gekoppelt werden muss und woran bei Paaren ohne gemeinsame Kante. Jetzt genügt:

> (A) Störung ≤ ε·(Vorsprung) + C_ε für ein ε < ¼ und (B) Vorsprung ≥ c·(Zahl der Unterschiede).

Dann bliebe J∃ nur für Paare mit beschränkt vielen Unterschieden zu zeigen. (A) und (B) müssten für jede Ordnung in w gelten, beides ist offen. Dass (A) und (B) so genügen, ist eine Skizze.

**Zum zweiten Ansatz des Auftrags** (Vorsprung als Summe nichtnegativer Terme): Satz 2 ist die beste gefundene Fassung. Wiederholt angewendet gibt sie eine Summe, in der nur die Reste Br ein Vorzeichen haben können. Bei 7 und 8 einzelnen Blättern gibt es immer ein Ende mit Rest ⪰ 0, bei n = 11 nicht immer.

## 6. Empfehlung

1. Zuerst ein Gegenspieler für J∃ mit n = 15 bis 20. Fällt J∃, ist dieser Weg zu Ende. Am aussichtsreichsten sind Bäume T mit wenigen Kirschen, die S alle auch hat, denn so sah das Gegenbeispiel zu „jede Kirsche“ aus.
2. Hält J∃, ist (A) der nächste Schritt: eine Schranke für „S sendet unentschieden“ unter dem Gewicht z^t, die nur mit dem Vorsprung wächst.
3. Ohne einen Gedanken zu (A) lohnt eine weitere Runde am Beweis von J∃ nicht.

## 7. Wiederholen

```
cd gemeinsame-kirsche                  # Python 3 mit numpy, g++
python3 check.py                       # 10 s
python3 ends.py 8                      # 10 s
python3 step.py J 8 ; python3 step.py L 8          # 1 und 3 min auf 2 Kernen, m = 4 bis 7 zusammen wenige Sekunden
g++ -O3 -march=native -std=c++17 -o /tmp/s search.cpp && /tmp/s 15 420 12 0     # n, Sekunden, Startwert, Modus (0: jede Kirsche, 1: bestes Ende, 2: beste Kirsche)
g++ -O3 -march=native -std=c++17 -o /tmp/l low_orders.cpp && /tmp/l 20 2 50 2 0   # n, Ordnungen, Sekunden, Startwert, 0 = beste Kirsche
```
Ausgaben in `ergebnisse/`. Alle Programme stammen aus derselben Sitzung.

## 8. Was ein Prüfer besonders ansehen sollte

1. Lemma 1: der Fall, dass alle vier Blätter an derselben Kante hängen.
2. Satz 1a: der Fall (2,2,2,2) mit n = 10.
3. Satz 2: die Kosten in T bei r = 0 und die Potenzen von u.
4. `step.py`: ob die Rückführung auf Größen 1 und 2 auch bei fehlendem Block stimmt.
