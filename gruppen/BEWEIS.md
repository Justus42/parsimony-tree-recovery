# Dicht liegende Tausche und beliebige Umbauten in Gruppen

**Status: behauptet.** Von einer frischen Sitzung gegengelesen und nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-094.md`), ohne Lean. Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Satz 4 und Lemma 5 sind Handbeweise, Satz C und D sind rechnergestützt (exakt, mit ganzen Zahlen). Nicht in Lean. Kein Mathematiker hat geprüft.
**Die ganze Vermutung ist nicht bewiesen.** Satz C und D verlangen weiterhin gemeinsame Ecken zwischen den Umbauten.

Baut auf `../viele-tausche/BEWEIS.md` auf (kurz **VT**, Prüfung in `../pruefungen/pr-088.md`). Bezeichnungen wie dort: Block, X_d, Y_d, z = wu³, u² = 1 + 2z, Δ = 2z(1 − z)R, F = R·u^{8−n}, Zustand (x, y, q, a, b), P = X_n − (q + a), „nichtnegativ“ = alle Koeffizienten in w sind ≥ 0. K ist die Kugel aus VT, Abschnitt 5, und λK dieselbe mit λ-fachen Konstanten.

## 1. Aussagen

**Zerlegung.** Seien T ≠ S zwei binäre Bäume auf denselben Blättern. Schneidet man beide an gemeinsamen inneren Kanten (gleiche Aufteilung der Blätter) durch, zerfallen sie in einander entsprechende *Stücke* (T_v, S_v), die in T und S gleich zusammengesetzt sind. Ein Stück ist
- eine **freie Ecke**: drei Arme, T_v = S_v, oder
- eine **Gruppe**: m ≥ 4 Arme, T_v ≠ S_v beliebig.

Man darf wählen, an welchen gemeinsamen Kanten man schneidet, solange nur diese beiden Sorten entstehen. Schneidet man an allen, geht das immer. Eine Gruppe mit vier Armen ist ein Nachbartausch.

Sei H der kleinste Teilbaum im Baum der Stücke, der alle Gruppen enthält. *Ereignisse* sind die Gruppen und die freien Ecken vom Grad 3 in H (Verzweigungen). Eine Gruppe heißt *einfach*, wenn sie vier Arme und in H höchstens Grad 2 hat.

**Satz C (Gruppen).** Alle Gruppen haben höchstens **acht** Arme. Zwischen zwei in H benachbarten Ereignissen liegen
- mindestens **1** freie Ecke, wenn beide einfach sind,
- sonst mindestens **79** freie Ecken.

Dann gilt [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

Statt 79 genügt das größere der beiden G(m) der Ereignisse, m = Zahl der Arme:

| m | 3 (Verzweigung) | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| G(m) | 46 | 54 | 61 | 67 | 73 | 79 |

(Eine einfache Gruppe zählt mit 46.) Die Zahlen sind nicht optimiert.

**Satz D (dicht entlang eines Weges).** Satz A aus VT gilt schon, wenn zwischen den belegten Ecken zweier Tausche je mindestens **eine** freie Ecke liegt (dort zwei).

**Satz E (bedingt, für jedes m).** P⁺ gelte für alle Paare T ≠ S mit höchstens m gemeinsamen Blöcken außer (2,2,2,2), und dabei sei auch die Ableitung von F nach u an der Stelle u = √3 positiv. Dann gibt es eine Zahl G, sodass Satz C mit m statt acht und G statt 79 gilt.
Die Bedingung an die Ableitung ist eine echte Verschärfung: Aus P⁺ allein folgt nur ≥ 0, und bei 0 genügt in diesem Beweis kein λ > 0.
Die Voraussetzung ist für jedes m eine endliche Rechnung (Begründung für die Ableitung in Abschnitt 7). Für m ≤ 8 ist sie erledigt, das ist Satz C.

**Was neu ist.** In VT waren nur einzelne Nachbartausche erlaubt. Eine Gruppe darf jetzt ein beliebiger Umbau sein, zum Beispiel drei direkt aufeinanderfolgende Nachbartausche (je Tausch und je Verbindung eine innere Kante, zusammen fünf, also acht Arme) oder das Umhängen eines Astes über mehrere Kanten. Die Zahl der Gruppen und Blöcke ist unbegrenzt.

## 2. Reduktion

Alle Größen werden mit VT (3) reduziert: Block d ≥ 3 wird zu d − 2 und d − 3, Größe 0 heißt „Block fehlt“. Die Gewichte passen, alles ist für d eine nichtnegative Kombination (Faktoren 1 und 2w). Aus Aussagen über kleinere Größen folgt also die über größere. Induktion nach der Blattzahl.

## 3. Summenformel für Gruppen (Satz 4)

Wähle ein Blatt als Wurzel und nummeriere die Gruppen so, dass weiter oben liegende zuerst kommen. S_j entstehe aus T, indem man in den ersten j Gruppen T_v durch S_v ersetzt. U_j sei der Arm von Gruppe j zur Wurzel hin, als Paar (in T, in S_{j−1}).

**Satz 4.** R(T,S) = Σ_j L_j(U_j) mit

    L_j(U) = l_x·x + l_y·y + l_q·q + l_a·a + l_b·b,

wobei (x, y, q, a, b) der Zustand von U ist. Die Polynome l_x, …, l_b mit ganzen Koeffizienten hängen nur von (T_v, S_v), vom Arm U und von den Größen der übrigen Arme ab.

*Beweis.* S_{j−1} und S_j unterscheiden sich nur in Gruppe j. Ihre übrigen Arme sind noch unverändert, also Blöcke mit derselben Meldung f_i in T, S_{j−1} und S_j. U sendet g in T und h in S_{j−1} und S_j. Schreibt man cost für die Zahl der Änderungen im Stück, ist

    Δ(T,S_j) − Δ(T,S_{j−1}) = Σ_{f,g,h} z^{cost_T(f,g)}·(cost_S(f,h) − cost_T(f,h))·Π_i #(f_i)·#(g,h).

Einsetzen von #(1,1) = x − q − a, #(1,−1) = q, #(1,∗) = a, #(∗,1) = b, #(∗,∗) = y − 2b (und Vorzeichenwechsel) gibt eine lineare Form in (x, y, q, a, b). Jeder der fünf Koeffizienten ist durch 2z(1 − z) teilbar:
- *durch 1 − z:* Bei z = 1 zählt Σ_f (cost_S(f,h) − cost_T(f,h))·Π#(f_i) alle Färbungen gleich. Für h = ∗ ist der Wert 0 (Arm U entfernen: beide Bäume haben dieselbe Gesamtlänge). Für h = ±1 sind die Werte nach Vorzeichenwechsel gleich, und mit einem Blatt als Arm U ist ihre Summe 0.
- *durch z:* cost_T = 0 heißt, dass in T keine Änderung vorkommt. Blöcke mit Meldung ∗ bringen selbst einen Faktor z. Sonst sind alle f_i gleich, und dann kostet jedes h in T_v und S_v gleich viel.
- *durch 2:* Vorzeichenwechsel aller Meldungen.

(Das Programm prüft die Teilbarkeit in jedem Fall mit.) Aufsummieren ab S_0 = T, R(T,T) = 0. ∎

Bei vier Armen ist L_j(U) = X_aX_bX_c·P(U), die Formel aus VT.

**Folge.** F = Σ_j F_j mit F_j = L_j(U_j)·u^{8−n}. Der erste Arm U_1 ist ein Block, F_1 ist also das F eines Paares aus höchstens acht Blöcken und hat nach P⁺ für acht Blöcke (VT, `p_plus.py`) positive Koeffizienten, außer bei (2,2,2,2), wo n = 8 ist und nur k = 1 zählt. **Es genügt: F_j ist nichtnegativ für jedes j.**

## 4. Störungen klingen ab

**Lemma 5.** Eine Gruppe oder Verzweigung habe m Arme, einer davon zeigt nach außen. Von den übrigen m − 1 seien einige Blöcke, die anderen Zustände in λK (n ≥ 5). Sei κ ≥ 1 so, dass bei Gewicht 2

    (κ − 1)·X_n − 2λ(C_q + C_a)·Y_n ist nichtnegativ und κ ≥ 1 + 4λC_b

(C_s die größere der beiden Konstanten von K für s bei Gewicht 2). Dann gilt für den Zustand außen, N Blätter: |q|, |a| ≤ κ^{m−1}·X_N und |b| ≤ κ^{m−1}·Y_N **bei Gewicht 2(m − 1)**.

Dabei heißt „|s| ≤ M bei Gewicht W“: (M ± s)·u^{W−N} sind nichtnegativ. Solche Schranken darf man multiplizieren (VT, Abschnitt 6) und addieren, die Gewichte addieren sich.

*Beweis.* Für einen Arm und feste T-Meldung g ist die Summe von |#(g,h)| über h höchstens X_n + 2|q| + 2|a| ≤ κX_n (g = ±1) oder Y_n + 4|b| ≤ κY_n (g = ∗). Bei Blöcken gilt das mit κ = 1, denn X_nu^{2−n} und Y_nu^{2−n} sind nichtnegativ. Außen ist zum Beispiel q = Σ z^{cost_T(f)}·Π_i #(f_i, f'_i) über alle Meldungen f mit T-Ergebnis 1 und f' mit S-Ergebnis −1. Lässt man die Bedingung an f' fallen, bleibt höchstens κ^{m−1}·Σ_f z^{cost_T(f)}Π(X oder Y), und diese Summe über alle f mit T-Ergebnis 1 ist genau X_N. Ebenso für a, und für b mit T-Ergebnis ∗ und Y_N. z = wu³ hat nur nichtnegative Koeffizienten. ∎

**Gewicht senken.** Ein *Kasten* (W; c_q, c_a, c_b) heißt |q| ≤ c_qX, |a| ≤ c_aX, |b| ≤ c_bY bei Gewicht W. Mit Belegen wie in VT, Abschnitt 5 (`prove_decay.py`), wobei f = (104, 1024, 564)/1024 eine feste Form ist:

| von | nach | Blöcke | Faktor r | gültig ab |
|---|---|---|---|---|
| (W; 1, 1, 1) | (W−1; r·f) | 5 | 8/5 | W ≥ 4 |
| (W; 1, 1, 1) | (W−1; r·f) | 4 | 5/4 | W ≥ 8 |
| (W; f) | (W−1; r·f) | 4 | 21/25 | W ≥ 4 |
| (W; f) | (W−1; r·f) | 3 | 19/20 | W ≥ 8 |
| (3; f) | r·K | 9 | 3/4 | |
| K | r·K | 8 oder 9 | 9/25 | aus VT, `prove_tree.py` |

*Ein Beleg reicht für alle größeren W:* Die Gleichung Ziel = Rest + Σ m_h·Voraussetzung_h bleibt richtig und alle Teile bleiben nichtnegativ, wenn man sie mit u^j (j ≥ 0) malnimmt. Die Abbildungen sind linear ohne konstanten Teil, also darf man alles mit einer Zahl > 0 malnehmen. Blockgrößen 1, 2, 3 genügen (ab 4 reduziert man auf Größen ≥ 1). Die ersten beiden Zeilen gelten ab n ≥ 3, die übrigen ab n ≥ 5.

**G(m).** Mit λ = 1/22 ist κ = 157/128. Von Gewicht 2(m − 1) mit Konstante κ^{m−1} führt die Tabelle nach G(m) Blöcken in K/22, das Programm rechnet das mit Brüchen aus. Für mehr als G(m) Blöcke kommt ein Rest dazu: Ist er 1, nimmt man einmal 9 statt 8, ab 2 bleibt man mit VT in K und fügt den Rest vor den Achterschritten ein.

## 5. F_j ≥ 0 für alle Gruppen mit höchstens acht Armen

Sei U ein Zustand mit n ≥ 5 Blättern in λK, λ = 1/11. Die übrigen Arme haben Größe 1 oder 2, zusammen D Blätter, N = n + D. Dann ist

    L(U)·u^{8−N} = (l_xX_n + l_yY_n)·u^{8−N} + Σ_{s,t} l_{s,t}·w^t·u^{3t+7−D}·(s·u^{1−n}),    s ∈ {q, a, b}.

Bei negativem Exponenten e = 3t + 7 − D ist |u^e| ≤ 1 + |e|(u − 1), geprüft für alle vorkommenden e. Mit |s|u^{1−n} ≤ λC_sY_nu^{1−n} genügt also

    (l_xX_n + l_yY_n)·u^{8−N} − λ·Σ_{s,t} C_s|l_{s,t}|·w^t·M_e(u)·Y_nu^{1−n} ist nichtnegativ für n = 5, 6, 7,       (1)

M_e = u^e für e ≥ 0, sonst 1 + |e|(u − 1). `prove_groups.py` zeigt (1) exakt für alle Ordnungen in w, für jedes Paar T_v ≠ S_v, jeden Arm U und alle Größen 1, 2:

| m | Paare | Ungleichungen | nicht bewiesen |
|---|---|---|---|
| 4 | 1 | 96 | 0 |
| 5 | 2 | 480 | 0 |
| 6 | 18 | 10.368 | 0 |
| 7 | 146 | 196.224 | 0 |
| 8 | 2.237 | 6.872.064 | 0 |

Die Liste enthält jedes geordnete Paar ohne gemeinsame Kirsche einmal, bis auf Umbenennen der Arme.

*Reduktion (Induktion nach m und den Größen).* Behauptet wird F_j ≥ 0 für alle Zustände U, die hinter mindestens G gemeinsamen Blöcken entstehen. Ein Arm der Größe d ≥ 3 wird reduziert. Fällt er weg (d = 3), bleibt eine Gruppe mit weniger Armen, oder T_v = S_v und der Beitrag ist 0. Haben zwei Blöcke eine gemeinsame Kirsche, sind sie zusammen ein Block. Hat U mit einem Block eine gemeinsame Kirsche, gehört dieser Block zu U. Der neue Zustand entsteht dann hinter noch mehr gemeinsamen Blöcken, liegt also auch in λK. ∎

## 6. Einfache Tausche mit nur einer freien Ecke

Bei Abstand 1 ist K zu klein, und eine einzelne Abbildung führt keine Kugel dieser Form in sich über. Zwei bis sieben Schritte zusammen schon. K₁ sei die Kugel mit denselben zwölf Schranken und größeren Konstanten (Einheit 1/1024):

| | q+ | q− | a+ | a− | b+ | b− |
|---|---|---|---|---|---|---|
| Gewicht 1 | 135 | 125 | 830 | 810 | 730 | 700 |
| Gewicht 2 | 100 | 95 | 650 | 630 | 580 | 545 |

*Buchstaben* sind: ein Block der Größe 1, 2, 3, oder ein Tausch (Typ A, B, C, N aus VT, Blöcke der Größe 1, 2) und danach ein solcher Block. Das sind 42 verschiedene Abbildungen. Ein Weg mit Abstand ≥ 1 ist nach dem ersten Tausch und einem Block ein Wort aus Buchstaben. Größe 3 bei einem Tauschblock führt auf 1 und auf 0. Bei 0 ist der Tausch wirkungslos und der Buchstabe wird zu ein oder zwei Blöcken.

**Behauptung.** Jeder solche Zustand liegt in K₁ und erfüllt P·u^{2−n} ≥ 0.

*Beweis durch Zurückschauen* (`prove_dense.py`). Induktion nach der Länge des Worts. Sei h eine der dreizehn Zielaussagen und M der letzte Buchstabe.
1. Gibt es einen Beleg „K₁ ⇒ h nach M“, ist man fertig, denn der Zustand davor liegt in K₁.
2. Sonst sucht man für jeden Buchstaben M' davor einen Beleg „K₁ ⇒ h nach M' und M“, und so weiter.
3. Für jedes Wort ohne Beleg prüft man h zusätzlich direkt, wenn das Wort am Anfang steht: nach allen 24 Startzuständen (erster Tausch und ein Block), und mit einem Beleg aus K/22 (Anfang hinter einer Gruppe).

| Länge | Belege | Wörter ohne Beleg, werden verlängert |
|---|---|---|
| 1 | 431 | 115 |
| 2 | 4.646 | 184 |
| 3 | 7.614 | 114 |
| 4 | 4.746 | 42 |
| 5 | 1.758 | 6 |
| 6 | 251 | 1 |
| 7 | 42 | 0 |

Schritt 3 gelingt für alle 462 Wörter. ∎

**Satz D** folgt wie Satz A: Jedes U_j ist ein Block oder ein solcher Zustand (beim Typ iii mit einem Block mehr), also P̂(U_j) ≥ 0.

## 7. Beweis von Satz C und E

*Satz C.* Wähle ein Blatt als Wurzel. In U_j sind nur Gruppen ersetzt, die vor j an der Reihe waren. Unterhalb einer noch nicht ersetzten Gruppe ist auch nichts ersetzt. Von j aus gesehen ist so eine Gruppe samt allem dahinter also ein gemeinsamer Block oder Teil davon. Im Teilbaum der ersetzten Gruppen und j gibt es deshalb höchstens weniger Ereignisse, sie sind höchstens einfacher, und die Abstände sind höchstens größer.

Gehe in U_j von außen auf j zu und zeige: Hinter jedem Ereignis und einer erlaubten Lücke liegt der Zustand
- in K/22, wenn die Lücke mindestens G(m) (nach einer Gruppe oder Verzweigung) oder 46 (nach einer einfachen Gruppe) lang ist,
- in K₁ und mit P̂ ≥ 0, solange nur einfache Gruppen folgen.

Das erste ist Abschnitt 4: Alle veränderten Arme eines nicht einfachen Ereignisses liegen nach Annahme in K/22, denn davor war die Lücke groß. Nach einfachen Gruppen gilt K₁ ⊂ c·K mit c < 2,8, und 40 weitere Blöcke führen in K/22 (Programm). Davor wird ein Block für n ≥ 5 verbraucht. Das zweite ist Abschnitt 6, Anfang entweder der erste Tausch oder ein Zustand in K/22 (K/22 ⊂ K₁, und dort ist P̂ ≥ 0 nach VT, Abschnitt 6).

Ist j einfach, so ist F_j = X̂X̂X̂·P̂(U_j) ≥ 0. Ist j eine andere Gruppe, liegt U_j in K/22 ⊂ K/11 oder ist ein Block, und F_j ≥ 0 nach Abschnitt 5 oder P⁺. ∎

*Satz E.* Abschnitt 4 gilt für jedes m und jedes λ ≤ 1/22 mit einer Zahl G(m, λ), weil K sich mit jedem Achterschritt um 9/25 verkleinert. Zu zeigen bleibt (1) für ein λ > 0. Es gibt nur endlich viele Fälle (Größen 1, 2 und n = 5, 6, 7). In jedem hat der erste Summand nach P⁺ positive Koeffizienten. Die Koeffizienten eines Laurent-Polynoms G(u) wachsen wie c·G'(√3)·k^{−3/2}·3^{3k/2} mit festem c > 0. Weil die Ableitung des ersten Summanden bei √3 positiv ist, ist das Verhältnis zum zweiten nach unten durch eine Zahl > 0 beschränkt. ∎

*Zwei Ergänzungen des Prüfers zu Satz E.*
- **Warum die Ableitung eine endliche Rechnung ist.** Bei u = √3 ist dw/du = 0. Leitet man F(d) = F(d−2) + 2w·F(d−3) (VT, (4)) dort nach u ab, bleibt F′(d) = F′(d−2) + 2w·F′(d−3). Also genügen auch für die Ableitung die Größen 1 und 2. Aus der Ausnahme (2,2,2,2) mit F′ = 0 wird bei (2,2,2,4) F′ = 2w > 0.
- **Warum die Koeffizienten so wachsen.** Auf dem Konvergenzkreis liegt neben w = 3^{−3/2} auch w = −3^{−3/2} (zu u = −√3). Dort ist die Reihe u aber nicht singulär: Ihr Zweig hat dort den Wert √3/2, eine einfache Lösung von u² = 1 + 2wu³. Das Wachstum kommt also allein von u = √3.

## 8. Gegenproben (`selftest.py`, 45 Sekunden)

- Satz 4 für 60 zufällige Baumpaare aus ein bis drei Gruppen (vier bis sechs Arme, bis 13 Blätter), alle Merkmale ausgezählt.
- l_x, …, l_b aus `group.py` gegen die Definition, mit Zuständen beliebiger kleiner Paare.
- Liste der Paare: für m = 4 und 5 gegen alle geordneten Paare, für m = 6 gegen die Zahl der Klassen nach Burnside.
- Kontrolle: λ = 1 statt 1/11 wird abgelehnt (92 von 96 Ungleichungen fallen).
- Außerhalb der Sätze: 60 Ketten aus zwei bis fünf Gruppen mit nur 0 bis 3 freien Ecken, 428 Werte im Bereich n ≥ 3k + 3, alle positiv.
- Abklingen: Nach 12 zufälligen Gruppen und G(m) Blöcken lag der Zustand in 10^{−10}·K. G(m) ist also viel zu vorsichtig.

Alle Programme sind in derselben Sitzung entstanden. Sie benutzen `nonneg.py` und `certify.py` aus `../viele-tausche/`. Eine unabhängige Fassung hat der Prüfer geschrieben (`../pruefungen/pr-094/`), sie bestätigt alle Ungleichungen und alle 20.976 Belege. Die Belege selbst liegen nicht im Repo, sie werden bei jedem Lauf neu gesucht.

Bei Abstand 1 ist P̂ nur nichtnegativ, nicht positiv: Der Prüfer hat ein Beispiel mit 10 Blättern, in dem der Koeffizient bei w³ genau 0 ist. Der Beweis braucht nur ≥ 0, Reserve gibt es dort nicht.

## 9. Was fehlt

- **Kein Abstand.** Beliebig viele Nachbartausche ohne freie Ecke dazwischen. Einzelne F_j sind dort negativ (VT, Abschnitt 8), man muss sie mit den übrigen verrechnen. Eine Idee steht in `../versuche/dichte-tausche.md`. Bis zu drei solche Tausche am Stück deckt Satz C als eine Gruppe ab.
- **Große Gruppen.** Paare, die sich nicht in Gruppen mit höchstens acht Armen zerlegen lassen, zum Beispiel ganz ohne gemeinsame innere Kante bei n ≥ 9. Satz E verschiebt die Frage auf P⁺ für solche Gruppen, er beantwortet sie nicht.
- Kleinere Abstände um Gruppen und Verzweigungen.

## 10. Nachrechnen

Python 3 mit numpy und scipy (gerechnet mit numpy 2.5.3, scipy 1.18.1), 4 Kerne.
```
cd gruppen
python3 selftest.py                                      # 45 Sekunden
python3 prove_decay.py                                   # Abschnitt 4, 20 Sekunden
for m in 4 5 6 7; do python3 prove_groups.py $m; done     # Abschnitt 5, 20 Sekunden
for i in 0 1 2 3 4 5 6 7; do python3 prove_groups.py 8 $i 8; done    # rund eine Viertelstunde
python3 prove_dense.py                                   # Abschnitt 6, 6 Minuten
```
Vorausgesetzt werden `prove_path.py` und `prove_tree.py` aus `../viele-tausche/`. Ausgaben in `ergebnisse/`.

## 11. Was ein Prüfer besonders ansehen sollte

1. Satz 4: Sind die übrigen Arme einer Gruppe wirklich noch unverändert, und stimmt die Teilbarkeit der einzelnen Koeffizienten?
2. Lemma 5: das Fallenlassen der Bedingung an f' und die Gewichte.
3. Abschnitt 4: ein Beleg für alle W, und die Zerlegung jeder Lücke ≥ G(m).
4. Abschnitt 5: gemeinsame Kirsche von U mit einem Block, und ob die Liste der Paare geordnet und vollständig ist.
5. Abschnitt 6: Deckt Schritt 3 jede kurze Vorgeschichte ab? Stimmt die Reihenfolge der Buchstaben im Programm?
6. Abschnitt 7: Abstände in U_j, vor allem um noch nicht ersetzte Gruppen.

**Quellen.** VT und die dort genannten (Vu-Le, `vltanh/phylogenetics-open-questions`, `a657f5fb`, Apache 2.0, für X_d, Y_d und Nachbarbäume). Die Liste der Paare kommt aus `../sieben-bloecke/pairs.py`. Den Vorschlag, dichte Tausche zu Gruppen zusammenzufassen, hat der Koordinator gemacht. Ob die Aussagen anderswo stehen, wurde nicht gesucht.
