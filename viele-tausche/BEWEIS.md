# Beliebig viele Nachbartausche: T gewinnt im ganzen Bereich n ≥ 3k + 3

**Status: behauptet.** Von einer frischen Sitzung gegengelesen und nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-088.md`), ohne Lean. Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Satz 1, 2 und 3 sind kurze Handbeweise, Satz A und B sind rechnergestützt (exakt, mit ganzen Zahlen). Nicht in Lean. Kein Mathematiker hat geprüft.
**Die ganze Vermutung ist nicht bewiesen.** Satz A und B gelten nur für Bäume S, die aus T durch Nachbartausche mit genügend Abstand entstehen. Neu ist, dass die Zahl der gemeinsamen Blöcke und der Abstand von T und S dabei unbegrenzt sind.

*Block*: gewurzelter Teilbaum, den T und S gemeinsam haben, auch ein einzelnes Blatt. *Nachbartausch* an einer inneren Kante mit den vier Seiten a, b | c, d: ersetzt sie durch a, c | b, d oder a, d | b, c. t = l(x,T), s = l(x,S), Δ(z) = Σ_x z^t(s − t). Die Vermutung für S heißt [z^k]Δ > 0 für k ≥ 1, n ≥ 3k + 3.

## 1. Aussagen

**Satz A (entlang eines Weges).** Sei W ein Weg in T von Blatt zu Blatt und K eine Menge innerer Kanten von T, jede vom Typ
- (i) Kante von W, oder
- (ii) Kante mit genau einem Ende auf W, oder
- (iii) Kante, die W nicht berührt, von der aber ein Ende Nachbar einer Ecke von W ist.

Eine Kante aus K *belegt* ihre Ecken auf W, bei (iii) die benachbarte Ecke von W. Keine Ecke wird doppelt belegt, und zwischen den belegten Ecken zweier verschiedener Kanten aus K liegen auf W immer mindestens **zwei** freie Ecken. S entsteht aus T durch je einen Nachbartausch an allen Kanten aus K ≠ ∅.
Dann gilt [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

**Satz B (beliebig verzweigt).** Sei K ≠ ∅ eine Menge innerer Kanten eines beliebigen Baums T, H der kleinste Teilbaum von T, der K enthält. *Ereignisse* sind die Kanten aus K und die Ecken vom Grad 3 in H, die auf keiner Kante aus K liegen. Eine Kante aus K heißt *einfach*, wenn höchstens zwei ihrer vier Seiten weitere Kanten aus K enthalten. Zwischen zwei in H benachbarten Ereignissen mögen liegen:
- mindestens **2** freie Ecken, wenn beide einfache Kanten sind,
- mindestens **17** freie Ecken, wenn ein Ereignis eine Verzweigung oder eine nicht einfache Kante ist.

S entsteht durch je einen Nachbartausch an allen Kanten aus K. Dann gilt [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

Die Teilbäume, die an den freien Ecken und an den Tauschkanten hängen, sind beliebig groß und beliebig geformt. Eine einzige Kante K ist der Fall der Nachbarbäume (Vu-Le). Die 17 ist nicht optimiert.

**P⁺ (neue, einfachere Zielaussage, vermutet).** Sei u die Potenzreihe in w mit u² = 1 + 2wu³, also u = 1 + w + …, und z = wu³. Es ist Δ = 2z(1 − z)R mit einem ganzzahligen Polynom R (Abschnitt 2).
> **P⁺(T,S):** F = R·u^{8−n}, als Reihe in w geschrieben, hat nur **positive** Koeffizienten.

- **Satz 1.** P⁺(T,S) hat [z^k]Δ > 0 für alle k ≥ 1, n ≥ 3k + 3 zur Folge, und ebenso P\* aus `../kleine-bloecke/BEWEIS.md`. In P⁺ kommen k und der zweite Parameter a nicht mehr vor.
- **Satz 2.** Gilt P⁺ für alle Paare T ≠ S aus gemeinsamen Blöcken mit **einem oder zwei** Blättern, außer für (2,2,2,2), dann für alle Paare T ≠ S außer (2,2,2,2), und die Vermutung gilt. Vorher waren Größen bis drei nötig.
- Exakt gerechnet (`p_plus.py`, alle Ordnungen in w): P⁺ gilt für alle Paare mit höchstens **acht** gemeinsamen Blöcken, außer (2,2,2,2). Dort ist F = 1, und nur k = 1 liegt im Bereich.

**Satz 3 (Summenformel).** S entstehe aus T durch Nachbartausche an paarweise eckenfremden inneren Kanten e_1, …, e_r. Wähle ein Blatt als Wurzel und nummeriere so, dass weiter oben liegende Kanten zuerst kommen. Seien a_j, b_j, c_j die Blattzahlen der drei Seiten von e_j, die von der Wurzel weg zeigen, und U_j das Paar der vierten Seiten, in T und in dem Baum nach den ersten j − 1 Tauschen. Dann ist

    R(T,S) = Σ_j X_{a_j}·X_{b_j}·X_{c_j}·P(U_j).

X_d zählt die Färbungen eines gewurzelten Baums mit d Blättern, die Zustand 1 nach oben melden, mit Gewicht z^(Änderungen). P(U) zählt die Färbungen von U, bei denen T-Seite **und** S-Seite beide 1 melden, mit Gewicht z^(Änderungen auf der T-Seite).

**Quellen.** X_d, Y_d und den Faktor 2z(1 − z) bei Nachbarbäumen hat Vu-Le (`vltanh/phylogenetics-open-questions`, `a657f5fb`, Apache 2.0). Satz 2 verschärft Satz 1 aus `../kleine-bloecke/BEWEIS.md`. Lagrange-Umkehrung und die Schranken für Γ(s+½)/Γ(s) (Watson) sind Standard. Ob die Aussagen anderswo stehen, wurde nicht gesucht.

## 2. Die Koordinate w (Satz 1)

**R ist ein ganzzahliges Polynom.** Bekannt (`../kleine-bloecke/BEWEIS.md`): Δ = (1 − z)H mit H(0) = 0, da beide Bäume dieselbe Summe Σ_x l(x,·) haben. Alle Koeffizienten von Δ sind gerade (x und sein Komplement), also auch die von H.

**Koeffizienten.** Aus z = (u² − 1)/2 und w = z/u³ folgt dz = u du, dw/du = (3 − u²)/(2u⁴), 1 − z = (3 − u²)/2, also (1 − z)·dz/dw = u⁵. Als Residuum:

    [z^k](1−z)H = Res H(1−z) dz / z^{k+1} = Res H·u⁵ dw / (w^{k+1}u^{3k+3}) = [w^k] H·u^{2−3k}.

Mit H = 2zR = 2wu³R:

    [z^k]Δ = 2·[w^{k−1}] R·u^{5−3k} = 2·[w^{k−1}] F·u^{n−3k−3}.                              (1)

**Vorzeichen von u^e.** Lagrange-Umkehrung für u² gibt für jede ganze Zahl e

    [w⁰]u^e = 1,   [w^k]u^e = (e/k!)·Π_{i=1}^{k−1}(3k + e − 2i).                               (2)

Für e ≥ 1 ist das positiv, denn alle Faktoren sind ≥ k + 2 + e. **„Nichtnegativ“ heißt ab hier: alle Koeffizienten in w sind ≥ 0.** Summen und Produkte nichtnegativer Reihen sind nichtnegativ, w und u^e (e ≥ 0) sind es.

*Beweis von Satz 1.* Bei n ≥ 3k + 3 ist der Exponent in (1) ≥ 0. F hat positive Koeffizienten, u^{n−3k−3} hat konstanten Term 1 und sonst Koeffizienten ≥ 0, das Produkt also positive. Für P\* steht zusätzlich (1 + 2z)^a = u^{2a} dabei, der Exponent ist dann n + 2a − 3k − 3 ≥ 0. ∎

## 3. Blöcke mit höchstens zwei Blättern genügen (Satz 2)

Ein Block mit d Blättern sendet 1, −1, ∗ mit Gewicht (X_d, X_d, Y_d), wobei X_1 = X_2 = 1, X_{d+1} = X_d + 2zX_{d−1}, Y_d = 2zX_{d−1}. Mit X_0 = 0, Y_0 = 1 („Block fehlt“, ∗ stört nirgends) gilt **schon ab d = 3**, für X, für Y und damit für alles, was in jedem Block linear ist:

    g(d) = (1 + 2z)·g(d−2) + 2z·g(d−3).                                                         (3)

(Probe d = 3: X_3 = 1 + 2z, Y_3 = 2z.) R ist linear in jedem Block. Wegen 1 + 2z = u² und 2z = 2wu³ passen die Gewichte u^{−n} genau:

    F(d) = F(d−2) + 2w·F(d−3),   d ≥ 3.                                                         (4)

*Beweis von Satz 2.* Induktion nach n. Hat ein Block d ≥ 3 Blätter, sind beide Summanden rechts nach Annahme ≥ 0 (für d = 3 fehlt im zweiten der Block ganz, die übrigen Bäume können dann gleich sein und F = 0). Der erste Summand hat positive Koeffizienten, außer er gehört zu (2,2,2,2). Dann ist d = 4, und F = 1 + 2w·F(2,2,2,1) = 1 + 2wu ist positiv. Haben zwei Blöcke eine gemeinsame Kirsche, fasst man sie zusammen. ∎

## 4. Summenformel (Satz 3)

Es genügt ein Tausch: S° und S stimmen überein, nur hat an einer Kante S° die Seiten ab|cU und S die Seiten ac|bU, wobei a, b, c in T und S gleich sind und T dort ab|cU hat. **Behauptung:** R(T,S) − R(T,S°) = X_aX_bX_c·P(U). Satz 3 folgt durch Aufsummieren ab S = T, R(T,T) = 0.

Seien f_a, f_b, f_c die Meldungen der drei Seiten, (g, h) die T- und S-Meldung von U. l(S) − l(S°) ist der Unterschied zweier Vierblattbäume mit Blattwerten f_a, f_b, f_c, h. Ist ein Wert ∗, sind beide gleich lang (nur drei Blätter zählen). Sonst unterscheiden sie sich nur bei Teilung 2 : 2:

- f_a = f_b = −f_c = −h: l(S) − l(S°) = +1. Die Kante in T kostet z, egal was g ist.
- f_a = f_c = −f_b = −h: l(S) − l(S°) = −1. In T kostet sie z², wenn g = h, sonst z (g = −h oder g = ∗: nur eines der Blattwerte weicht ab).

Alles außer g = h hebt sich weg. Mit beiden Vorzeichen bleibt 2(z − z²)·X_aX_bX_c·P(U). Division durch 2z(1 − z) gibt die Behauptung. ∎

**Folge.** Mit Dach für das passende Gewicht, X̂_d = X_du^{2−d} und P̂(U) = P(U)u^{2−|U|}, ist

    F = Σ_j X̂_{a_j}X̂_{b_j}X̂_{c_j}·P̂(U_j).                                                    (5)

X̂_1 = X̂_3 = u, X̂_2 = 1, und X̂_d hat nach (4) für d ≥ 4 positive Koeffizienten. Der erste Summand hat P(U_1) = X_{|U_1|}, weil U_1 noch unverändert ist. Er ist ein Produkt von vier X̂ und hat positive Koeffizienten, außer alle vier Größen sind 2 (dann n = 8, r = 1, nur k = 1, F = 1). **Es genügt also: P̂(U_j) ist nichtnegativ für jedes j.** Dann gelten P⁺ und die Vermutung für (T,S).

## 5. Beweis von Satz A

**Zustand.** Für ein gewurzeltes Paar (T', S') mit n Blättern zähle, jeweils mit Gewicht z^(Änderungen in T'): q = #(1, −1), a = #(1, ∗), b = #(∗, 1) (T-Meldung, S-Meldung). Dazu x = X_n, y = Y_n. Es ist P = X_n − (q + a). Ohne Tausch ist q = a = b = 0. Einen Block anhängen oder einen Tausch durchlaufen ist eine lineare Abbildung von (x, y, q, a, b) (`model.py`).

**Kugel.** Zeige für alle Zustände, die nach einem Tausch und mindestens zwei weiteren Blöcken entstehen (n ≥ 5), die zwölf Schranken

    (C·Y_n ∓ s)·u^{W−n} ist nichtnegativ,   s ∈ {q, a, b}, W ∈ {1, 2},                         (K)

mit den Konstanten C aus `ergebnisse/constants.json` (Einheit 1/1024), zum Beispiel bei W = 1: −0,51·Y ≤ a ≤ 0,70·Y.

**Was man prüfen muss.** Am Weg entlang wechseln sich *Lücken* (g ≥ 2 Blöcke) und Tausche ab. Typ (i) gibt die Abbildungen A und B, Typ (ii) C, Typ (iii) N in `tasks.py`.

1. Startzustände: erster Tausch, dann Lücke. Sie erfüllen (K) und P̂ ≥ 0.
2. Die Kugel geht in sich über unter „Lücke“ und unter „Tausch, dann Lücke“.
3. Aus der Kugel kommend ist P̂ ≥ 0 nach jeder dieser Abbildungen.

*Endlich viele Größen.* (3) gilt für jeden Block und für X_n, Y_n als Funktion von n. Alle Ausdrücke sind also für Größe d eine nichtnegative Kombination derer für d − 2 und d − 3. Für die Blöcke einer Lücke mit g = 2 genügen Größen {1, 2, 3}, bei g = 3 genügt {1, 2} (Größe 3 führt auf 1 oder 0, und bei 0 bleibt eine Lücke mit 2). Längere Lücken setzt man aus Stücken von 2 und 3 zusammen. Für die beiden Blöcke eines Tauschs genügen {1, 2}: Bei Größe 0 ist der Tausch wirkungslos, und es bleibt eine längere Lücke. Ebenso genügt für den Block vor dem ersten Tausch {1, 2}.

*Alle n.* Sei M eine Abbildung, die d Blätter hinzufügt, h läuft über die zwölf Voraussetzungen (K). Ein **Beleg** sind zwölf Laurent-Polynome m_h(u), jedes nichtnegativ in w, sodass die q-, a-, b-Anteile in

    Ziel(n + d) = Rest_n + Σ_h m_h·Voraussetzung_h(n)

übereinstimmen. Rest_n enthält dann nur X_n und Y_n und erfüllt Rest_n = Rest_{n−2} + 2w·Rest_{n−3}. Es genügt, dass Rest_5, Rest_6, Rest_7 nichtnegativ sind.

*Alle Ordnungen in w.* Ob ein Laurent-Polynom Σ c_eu^e nichtnegativ ist, entscheidet `nonneg.py` nach (2): für k < k₀ einzeln, für k ≥ k₀ allgemein. Die Koeffizienten zu geraden e sind, bis auf einen gemeinsamen positiven Faktor, rationale Funktionen von k, ebenso die zu ungeraden e. Das Verhältnis der beiden Faktoren ist ρ = h(x)/h(y) mit h(s) = Γ(s+½)/Γ(s), x = (3k+e₀)/2, y = (k+e₀)/2 + 1. Mit

    s − ¼ < h(s)² < s²/(s + ¼)      (s > ¼)

bleibt eine Polynomungleichung in k, die nach Verschieben um k₀ lauter nichtnegative Koeffizienten hat.
(Beweis der Schranke: Für φ(s) = h(s)²/(s − ¼) ist φ(s+1)/φ(s) = (s+½)²(s−¼)/(s²(s+¾)) < 1, da der Zähler s³ + ¾s² − 1/16 ist, und φ(s+m) → 1. Also φ > 1. Die obere folgt aus h(s)h(s+½) = s.)

**Woher die Belege kommen.** Ein lineares Programm in Gleitkomma schlägt die m_h vor. Sie werden auf Brüche mit Zweierpotenz im Nenner gerundet, und je Buchstabe q, a, b wird ein m_h aus der Gleichung neu ausgerechnet. Geprüft werden dann alle m_h und die drei Reste, nur mit ganzen Zahlen (`certify.verify`). Der Vorschlag muss nicht stimmen, er muss nur diese Prüfung bestehen.

**Ergebnis** (`prove_path.py`, 25 Sekunden auf 4 Kernen):

| Schritt | Fälle | nicht bewiesen |
|---|---|---|
| 1 Startzustände, (K) und P̂ | 80 | 0 |
| 2 Kugel in sich | 140 Abbildungen, 1.680 Belege | 0 |
| 3 P̂ nach der letzten Abbildung | 140 Belege | 8 (siehe unter der Tabelle) |
| 3 dieselben 8 mit jeder möglichen Abbildung davor, und auf den Startzuständen | 1.120 Belege | 0 |

Zur Zählung (Hinweis des Prüfers): Die 140 Abbildungen stehen für 210 Fälle, gleiche sind zusammengefasst. Die acht ohne direkten Beleg sind einzeln gezählt zehn, weil N112, N121 und N211 zusammenfallen.

**Schluss.** Wähle ein Ende von W als Wurzel und arbeite die Tausche der Reihe nach ab. U_j besteht aus dem Zustand am Weg bis e_j. Beim Typ (iii) hängt noch der ganze Rest des Weges daran, das ist ein weiterer Block. Also liegt U_j in einem der Fälle von Schritt 1 bis 3 (oder ist U_1), P̂(U_j) ist nichtnegativ, und (5) gibt P⁺, außer bei (2,2,2,2). Dort ist F = 1 und nur k = 1 im Bereich, [z¹]Δ = 2 > 0. ∎

## 6. Beweis von Satz B

Abbildungen, die nur Blöcke anhängen, sind linear ohne konstanten Teil. Führt eine die Kugel K in r·K (alle Konstanten mal r), dann auch λK in rλK für jedes λ > 0. `prove_tree.py` (30 Sekunden) zeigt exakt:

1. **Verzweigung.** Zwei Zustände aus K/5 werden vereinigt. Dann sind |q|, |a|, |b| ≤ c·X_n beim Gewicht W = 3, mit c aus der Ausgabe. Dazu schreibt man jeden Eintrag als Summe von Produkten der Zustandszahlen und setzt für jeden Faktor seine zweiseitige Schranke ein. (Aus |s_i| ≤ M_i folgt |s_1s_2| ≤ M_1M_2, auch im Sinn von „nichtnegativ in w“, denn 2(M_1M_2 ∓ s_1s_2) = (M_1 − s_1)(M_2 ± s_2) + (M_1 + s_1)(M_2 ∓ s_2).)
2. **Tausch mit zwei oder drei veränderten Seiten** aus K/5: dasselbe bei W = 5.
3. **Danach** führen 9 Blöcke aus diesem Bereich in (11/20)·K. In K führen 2 oder 3 Blöcke in K, 7 Blöcke in (11/20)·K, 8 oder 9 Blöcke in (9/25)·K. Es ist (11/20)(9/25) < 1/5.
4. In K/5 ist P̂ ≥ 0, und auch nach jeder Abbildung aus Abschnitt 5, angewandt auf K/5.

Nach einer Lücke von g ≥ 17 Blöcken liegt der Zustand also in K/5: Nach Verzweigung oder großem Tausch 17 = 9 + 8, 18 = 9 + 9, sonst 9 + 8 + (g − 17). Nach einem einfachen Tausch führen 2 Blöcke in K, dann 15 = 8 + 7, 16 = 8 + 8, sonst 8 + 7 + Rest.

Wähle ein Blatt als Wurzel. In U_j sind nur einige der Kanten aus K schon getauscht. Fällt ein Tausch weg, wird aus einer Verzweigung oder einem großen Tausch höchstens etwas Einfacheres, und die Lücken werden nur länger. (Liegt eine Verzweigung für U_j auf einer noch nicht getauschten Kante aus K, so ist diese Kante in K nicht einfach, der Abstand 17 gilt also auch dort.) Jeder Zustand auf dem Weg nach e_j liegt also in K oder K/5, vor Verzweigungen und nicht einfachen Tauschen in K/5. Damit ist P̂(U_j) ≥ 0: nach einer Lücke ≥ 17 und nach dem ersten einfachen Tausch danach wegen 4, sonst wie in Abschnitt 5, Schritt 3. ∎

## 7. Gegenproben (`selftest.py`, 11 Sekunden)

- Zustände, X_d, Y_d, (3): gegen Auszählen aller Färbungen.
- (1) und Satz 3: 60 Paare entlang eines Weges und 40 Paare mit Tauschen an beliebigen Stellen (bis 13 Blätter, 11 davon mit mindestens drei Tauschen), alle 2^n Merkmale ausgezählt.
- `nonneg.py`: 3.000 Zufallspolynome gegen die ersten 250 Koeffizienten.
- Satz A in Zahlen: 300 längere Zufallspaare, alle k im Bereich.
- Kontrollen: halbierte Konstanten, eine zu scharfe Schranke und eine falsche Aussage über P werden abgelehnt. Außerhalb von n ≥ 3k + 3 treten negative Koeffizienten auf.
- P̂ bei dichten Tauschen und bei beliebigen Paaren: `rooted_pairs.py`, Ausgabe in `ergebnisse/`.
- P⁺ bei vielen Blöcken: Zufallssuche `search.sh`, 691.187 Paare bis 30 Blätter, keine Verletzung. Mit dem falschen Bereich n ≥ 3k + 2 findet sie 879 Verletzungen bei 250.602 Paaren. Gleitkomma, nur ein Hinweis.

Alle Programme hier sind in derselben Sitzung entstanden. Eine unabhängige Fassung hat der Prüfer geschrieben (`../pruefungen/pr-088/`), sie bestätigt alle 6.024 Belege und P⁺ bis acht Blöcke. Zwei Hinweise von ihm:
- `nonneg.py` prüft mit `strict=True` einen Sonderfall nicht (beide Teile null bei k = k₀). Betroffen ist nur `p_plus.py`, die Fassung des Prüfers prüft ihn und kommt zum selben Ergebnis.
- Die Belege liegen nicht im Repo, die Programme suchen sie bei jedem Lauf neu. Mit einer anderen scipy-Version kann die Suche scheitern, ein falsches „bewiesen“ entsteht daraus nicht.

## 8. Was fehlt

- **P⁺ für alle Paare aus Blöcken der Größen 1 und 2** ist offen und wäre die ganze Vermutung.
- **Tausche mit nur einer oder keiner freien Ecke dazwischen.** Die Kugel (K) schließt sich dort nicht. Bei genau **einer** freien Ecke fand sich kein negatives P̂(U_j) (Stichprobe). Bei **keiner** freien Ecke ist P̂(U_j) ≥ 0 falsch, schon mit 5 Blättern: U = zwei direkt aufeinanderfolgende Tausche zwischen lauter Blättern. Dort sind einzelne Summanden in (5) negativ, und man müsste sie gegen die übrigen aufrechnen (`rooted_pairs.py`).
- **Paare, die nicht durch getrennte Nachbartausche entstehen.** Für beliebige gewurzelte Paare ist P̂ oft negativ, siehe `../versuche/viele-tausche.md`. Dort braucht man eine andere Zerlegung als (5).

## 9. Nachrechnen

Python 3 mit numpy und scipy (gerechnet mit numpy 2.5.3, scipy 1.18.1), 4 Kerne.
```
cd viele-tausche
python3 selftest.py
python3 prove_path.py ; python3 prove_tree.py        # Satz A und B, letzte Zeile ALL PROVED
for m in 4 5 6 7 8; do python3 p_plus.py $m; done    # m = 8: gut eine Minute
python3 rooted_pairs.py 60                           # Stichproben zu Abschnitt 8
./search.sh 30 0 1 ; ./search.sh 20 1 1              # Suche und Kontrolle, braucht g++
```
`constants.py` ist die Gleitkommasuche nach den Konstanten und gehört nicht zum Beweis (danach leicht von Hand nachgestellt). Ausgaben in `ergebnisse/`.

## 10. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 4: die Fallunterscheidung, vor allem die Kosten in T bei g = ∗. Zeigen a_j, b_j, c_j wirklich nur auf unveränderte Teile?
2. Abschnitt 5: Decken A, B, C, N alle Typen (i) bis (iii) und beide möglichen Tausche ab? Stimmt die Rückführung auf kleine Blöcke, auch bei Größe 0?
3. Schritt 3 von Abschnitt 5: Ist jeder erreichbare Zustand erfasst, wenn die letzte Abbildung zu den acht gehört?
4. `nonneg.py`: die Zerlegung in gerade und ungerade Exponenten und die Schranke für ρ. Eine eigene Fassung dieser Datei und von `certify.verify` wäre die wichtigste unabhängige Probe.
5. Abschnitt 6: die Gewichte (Summe der Gewichte minus dreimal der z-Potenz ≤ W) und das Weglassen von Tauschen in U_j.
