# Sparsamkeit findet jeden Baum ab n ≥ 5k + 3

Stand 22.12.2026, Claude Opus 5.6. **Status: Satz 1 geprüft, Satz 2 behauptet.** Satz 1 ist in Lean bewiesen
(`pruefungen/pr-015.md`), Satz 2 nicht. Eine zweite, unbeteiligte Sitzung hat den Papierbeweis gelesen und keine Lücke
gefunden (`pruefungen/pr-010.md`). Kein Mathematiker hat geprüft. Kleine k stützen sich auf
Tabellen mit Brüchen, die ein kurzes Programm exakt nachrechnet.

## 1. Aussage

T und S sind verschiedene ungewurzelte binäre Bäume mit denselben n fest benannten Blättern. Für ein Merkmal x: X → {a, b} seien
t(x) = l(x, T) und s(x) = l(x, S) die Änderungszahlen. A_k(T) = {x : t(x) = k}, jedes Merkmal einmal, x und sein Gegenstück zählen beide.

> **Satz 1.** Für k ≥ 1 und n ≥ 5k + 3 ist Σ_{x ∈ A_k(T)} t(x) < Σ_{x ∈ A_k(T)} s(x).
>
> **Satz 2.** Sei 0 < ε ≤ 1. Dann gilt dasselbe für k ≥ 800/ε³ und n ≥ (4 + ε)k. Für ε > 1 behauptet Satz 2 nichts.

Voraussetzungen sind nur die genannten. Beispiel: n = 8, k = 1, zwei verschiedene Bäume mit 8 Blättern.

**Einordnung.** Bisher behauptet war 3n ≥ 25k + 1 (Vu-Le, siehe unten), also Faktor 25/3 ≈ 8,33. Offen bleibt für alle Bäume der Bereich
3k + 3 ≤ n ≤ 5k + 2, soweit ihn die k = 2- und k = 3-Ergebnisse anderer nicht abdecken. Für k = 4 sind das n = 15 bis 22 statt 15 bis 33.

**Quelle und Eigenanteil.** Fragestellung: M. Fischer, arXiv 2403.01282v5, Vermutung 2. Zwei fremde Arbeiten sind maßgeblich, beide nicht
begutachtet:

- **Vu-Le:** The-Anh Vu-Le, „Global parsimony on exact score layers by leaf flips“, <https://github.com/vltanh/phylogenetics-open-questions>,
  Commit `a657f5fb2612fcbbbffa93258edf7d03aa18b4d6` (erste Fassung `0d660d23e`, 14.12.2026), Ordner
  `answers/packages/fischer2025-correctness.2-global-flips` (Apache 2.0). Das ist unser Ausgangspunkt.
- **Pomirleanu:** <https://github.com/sparklesviii23/solved-conjectures>, Commit `67f56a74` (26.11.2026), dort `Counting_Proof.md` und
  `Cumulative.lean`; heute in `results/phylogenetics/fischer-k3/` (`notes/Counting_Proof.md`, `paper.tex`, `Proof.lean`). Beweist den Fall k = 3.
  Alle Rechte vorbehalten, hier nur zitiert.

*Schon bekannt:*

- Umfärben einzelner Blätter, und dass sich v dabei um höchstens 1 ändert (beide).
- Die Schranken (D): z + 2d ≤ 4v und d ≤ 2v stehen zuerst bei Pomirleanu, 18 Tage später bei Vu-Le, dort die erste sogar je Farbe. Beide haben auch
  z + 2d ≤ 4v − 1, Vu-Le falls u > 0, Pomirleanu für n > 4v ≥ 4.
- Die gleiche Verteilung samt Beweis über die Algebra w² = w + 2z und P_1 > 0 über einen fehlenden Split (Vu-Le).
- Das Verrechnen von Ladungen auf hin und zurück laufenden Umfärbungen (Vu-Le).

*Folgt daraus leicht, also kein eigenständiger Fund:*

- **Das Umfärbungslemma (3), für n ≥ 4v(x) + 5.** Erhöht i, dann erhöht ein Blatt, das in x nicht erhöht, auch in y = x^i nicht. Dieses Argument
  und seine Verbindung mit der Schranke für y benutzt Pomirleanu für k = 3, beim Schritt von 2 auf 3 Änderungen. Blatt i kommt in y neu dazu, also
  (n − u(x)) + d(y) ≤ z(y) + 2d(y) − 1 ≤ 4(v(x) + 1) − 2 = 4v(x) + 2. Für n ≤ 4v(x) + 4 ist u(y) = 0 nicht ausgeschlossen, dann gibt dieser
  Weg nur 4v(x) + 3. Unser Tabellenbeweis ist dort um 1 schärfer. Im Flusslemma betrifft das nur n = 4v + 2 bis 4v + 4.
  Für allgemeines v haben wir das Lemma nirgends ausgesprochen gefunden.
- **Das Flusslemma (3).** Es folgt aus dem Umfärbungslemma und (D) in zwei Zeilen. Als Aussage haben wir es nirgends gefunden.
- **Gleichung (1) in Abschnitt 2.** Sie folgt aus der gleichen Verteilung durch Abziehen. Verwandte, aufsummierte Fassungen stehen bei
  Vu-Le (seine Ungleichung für G_k) und bei Pomirleanu (`Cumulative.lean`).

*Bisher bei niemandem gefunden, also nach unserem Stand neu:*

- das Aufteilen in (U) und (L) an der Zahl c_{k−1} (4),
- die Bilanz, die Ladungen und Flüsse zusammen verrechnet (5), und die Tabellen dazu (6),
- die Schranken n ≥ 5k + 3 und n ≥ (4 + ε)k selbst.

„Nicht gefunden“ heißt: nicht in den beiden Arbeiten und nicht im Suchumfang der Literaturnotiz aus Pull Request 16. Die Suche nach dem
Umfärbungslemma war dort dünner als geplant. Ladungen verrechnen und Tabellen per linearem Programm suchen sind übliche Methoden, neu ist höchstens
ihre Verwendung hier.

**Wo die 25/3 entsteht.** Vu-Le verlangt, dass die Größen P_j sich von j zu j + 1 mindestens verdoppeln, und schätzt jede Umfärbung einzeln
ab. Ein lineares Programm mit genau seinen Hilfsmitteln (beide Schranken (D), gleiche Verteilung) hat für k = 3 bis 7 die Schwelle
n = 6k. Nachschärfen allein reicht also laut Rechnung bis 6k, nicht weiter. Verschenkt wird, dass ein Merkmal mit wenigen
erhöhenden Umfärbungen und ein Nachbar mit vielen senkenden Umfärbungen nie zusammentreffen. Das ist das Umfärbungslemma.

## 2. Grundlagen

**Fitch.** Wurzle einen Baum an einem Blatt. Jeder Teilbaum schickt eine Nachricht nach oben: a, b oder ∗ (beide Farben sind für seine
Wurzel optimal). Ein Blatt schickt seine Farbe. An einem Knoten gilt

    join(∗, p) = p,   join(p, p) = p,   join(a, b) = ∗ mit Kosten 1, sonst Kosten 0.

Induktiv ist die Summe der Kosten das Minimum für den Teilbaum, und wird seiner Wurzel eine Farbe vorgeschrieben, die der Nachricht
widerspricht, kostet das genau 1 mehr. Für das Wurzelblatt i mit Farbe x_i und ankommender Nachricht r ist also
v(x) = (Kosten im Rest) + [r ist die Gegenfarbe von x_i]. Das gilt für jedes Blatt als Wurzel.

**Umfärben.** x^i entsteht aus x durch Umfärben von Blatt i. Rest und Nachricht r hängen nicht von x_i ab. Also ändert sich v um +1, −1 oder
0, je nachdem ob i die eigene Farbe, die Gegenfarbe oder ∗ empfängt. u(x), d(x), z(x) seien die Anzahlen dieser Blätter, u + d + z = n.
Für T und S schreiben wir u_T, u_S und so weiter.

**Gleiche Verteilung.** Für jedes m ist #{t = m} = #{s = m}. Beweis: Zähle für einen gewurzelten Teilbaum mit X(z), Y(z) die Belegungen mit
Nachricht a (ebenso viele wie b) und ∗ nach Kosten. Zusammensetzen ist Multiplizieren von Y + Xw in der kommutativen, assoziativen Algebra
Z[z][w]/(w² − w − 2z): a·a = a, a·∗ = a, a·b = ∗ mit Kosten 1. Ein Blatt ist w, m Blätter ergeben w^m, egal in welcher Form.
Mit einem Blatt als Wurzel und w^{n−1} = Y + Xw für den Rest zählt 2(X + zX + Y) alle Merkmale nach Änderungszahl, also nur von n abhängig.

Mit #{t ≤ k−1} = #{s ≤ k−1} folgt, wenn man #{t ≤ k−1, s ≤ k−1} auf beiden Seiten abzieht:

    c_{k−1} := #{t ≤ k−1, s ≥ k} = #{t ≥ k, s ≤ k−1}.                                              (1)

**Null.** t(x) = 0 genau dann, wenn x konstant ist, genau dann, wenn s(x) = 0.

**Fehlender Split.** t(x) = 1 genau dann, wenn x die beiden Seiten einer Kante von T verschieden färbt. T und S haben je 2n − 3 Splits, und die
Splits bestimmen den Baum (Buneman). Also gibt es ein x mit t(x) = 1 und s(x) ≥ 2. Somit ist c_1 > 0 und P_1 > 0 (P_k siehe 4).

## 3. Umfärbungslemma und Flusslemma

Alles hier betrifft einen einzigen Baum mit Änderungszahl v.

> **Schranken (D)** (Pomirleanu, `Counting_Proof.md`; Vu-Le, Lemma 1). Für nicht konstantes x: d(x) ≤ 2v(x) und
> u(x) − d(x) ≥ n − 4v(x). Insbesondere u(x) ≥ n − 4v(x).
>
> **Umfärbungslemma.** Sei y = x^i mit v(y) = v(x) + 1. Dann ist (n − u(x)) + d(y) ≤ 4v(x) + 2, also **d(y) ≤ u(x) − (n − 4v(x) − 2)**.

**Beweis.** Wurzle an i. Beim Umfärben von i ändern sich nur Nachrichten, die von i weg laufen. Für einen Teilbaum τ, der von außen in x
die Nachricht m und in y die Nachricht m' bekommt und selbst r nach oben schickt, sei

    N(τ) = #{Blätter in τ, die in x nicht die eigene Farbe empfangen} + #{Blätter in τ, die in y die Gegenfarbe empfangen}.

Behauptung: N(τ) ≤ 4·Kosten(τ) + K(m, m'; r) mit der Tabelle

| (m, m') | r = a | r = b | r = ∗ |
|---|---|---|---|
| (a, b) | 1 | 2 | 0 |
| (a, ∗) | 0 | 2 | 0 |
| (∗, b) | 2 | 1 | 0 |
| (a, a) | 0 | 2 | −1 |
| (b, b) | 2 | 0 | −1 |
| (∗, ∗) | 1 | 1 | 0 |

Induktion über τ. Ein Blatt der Farbe r trägt [m ≠ r] + [m' ist Gegenfarbe von r] bei. Besteht τ aus τ_1, τ_2 mit Nachrichten r_1, r_2, dann empfängt
τ_1 das Paar (join(m, r_2), join(m', r_2)) und τ_2 das Paar (join(m, r_1), join(m', r_1)). Diese Paare stehen wieder in der Tabelle, und zu
prüfen ist

    K(join(m,r_2), join(m',r_2); r_1) + K(join(m,r_1), join(m',r_1); r_2) ≤ 4·[r_1, r_2 Gegenfarben] + K(m, m'; join(r_1, r_2)).

Das sind 54 Fälle, `check_flip_lemma.py` geht sie durch. Beispiel: (a, b), r_1 = r_2 = a: K(a,∗;a) + K(a,∗;a) = 0 ≤ 1.

*Umfärbungslemma:* i habe Farbe a. Wegen v(y) = v(x) + 1 ist r = a, und v(x) = Kosten(τ) für den Rest τ. Der Rest empfängt (a, b), also
N(τ) ≤ 4v(x) + 1. Blatt i zählt in x nicht (es erhöht) und in y einmal (es senkt). Summe ≤ 4v(x) + 2.

*(D):* Mit m = m' = a zählt N(τ) die Blätter mit z einfach und die mit d doppelt. Das Wurzelblatt i kommt mit 0, 2, 1 für r = a, b, ∗ dazu, und
v = Kosten(τ) + [r = b]. Die Zeile (a, a) gibt z + 2d ≤ 4v in allen drei Fällen, also u − d = n − z − 2d ≥ n − 4v. Für d ≤ 2v dieselbe Induktion mit
Faktor 2 statt 4 und der Tabelle (0, 1, −1), (1, 0, −1), (0, 0, 0) für m = a, b, ∗. ∎

> **Flusslemma.** Sei v ≥ 1 und n ≥ 4v + 2. Jedes x mit v(x) = v schickt die Menge 1 zu gleichen Teilen an seine u(x) Nachbarn x^i mit
> Änderungszahl v + 1. Dann bekommt jedes y mit v(y) = v + 1 insgesamt höchstens 1/ρ_v mit **ρ_v = (n − 2v)/(2v + 2) ≥ 1**.

**Beweis.** Setze M = n − 4v − 2 ≥ 0. Nach (D) ist u(x) ≥ n − 4v ≥ 2, das Verschicken ist also möglich. y bekommt von d(y) Nachbarn x je 1/u(x), und
u(x) ≥ d(y) + M. Also bekommt y höchstens d(y)/(d(y) + M) ≤ (2v + 2)/(2v + 2 + M) = 1/ρ_v, weil d(y) ≤ 2v + 2. ∎

ρ_v fällt in v und wächst in n. ρ_v ≥ 1 gilt genau für n ≥ 4v + 2. Schickt x allgemeiner die Menge f(x) ≥ 0, bekommt y höchstens
max f / ρ_v, mit dem Maximum über die Absender. Das benutzen wir mit v = t („T-Fluss“) und v = s („S-Fluss“). Die jeweils andere Änderungszahl
ändert sich dabei um höchstens 1.

## 4. Zwei Ungleichungen genügen

Sei P_k = Σ_{t = k} (s − k)_+ und N_k = Σ_{t = k} (k − s)_+. Zu zeigen ist P_k − N_k > 0.

Für k = 1 ist N_1 = 0, weil s = 0 auch t = 0 bedeutet, und P_1 > 0. Sei ab jetzt k ≥ 2. Wir zeigen

- **(U)** D·c_{k−1} ≤ P_k mit einer Zahl D > 1,
- **(L)** N_k ≤ c_{k−1}.

**Das genügt.** Der Beweis von (U) für (k, n) gilt unter den Voraussetzungen auch für alle (k', n) mit 2 ≤ k' ≤ k (für Satz 1 klar, für Satz 2 siehe
7). Aus c_j > 0 folgt mit (U) für j + 1: P_{j+1} > 0, also gibt es x mit t = j + 1, s ≥ j + 2, also c_{j+1} > 0. Mit c_1 > 0 folgt
c_{k−1} > 0. Dann ist P_k ≥ D·c_{k−1} > c_{k−1} ≥ N_k.

**Umschreiben von (L).** Nach (1) ist c_{k−1} = #{t = k, s ≤ k−1} + #{t ≥ k+1, s ≤ k−1}. Also ist (L) gleichwertig zu

    Σ_{t = k} (k − 1 − s)_+ ≤ #{t ≥ k+1, s ≤ k−1}.                                                (L')

## 5. Bilanzlemma

Eine *Klasse* ist ein Paar (t, s) mit t, s ≥ 1. Sei G eine Menge von Klassen und cap: G → Q. Gegeben seien für jede Klasse in G Zahlen λ ≤ 0, α ≥ 0, β ≥ 0 und
eine Menge f ≥ 0. Der Fluss sei immer T-Fluss oder immer S-Fluss. Es gelte:

- **(P)** Für c ∈ G und einen Schritt (Δt, Δs) ∈ {−1, 0, 1}² zur Klasse c' sei q = λ_c + α_cΔt + β_cΔs. Liegt c' nicht in G, ist q ≤ 0. Liegt c' in
  G, ist q + λ_{c'} − α_{c'}Δt − β_{c'}Δs ≤ 0.
- **(F)** Ist f_c > 0, dann gilt n ≥ 4v + 2 für die Stufe v von c (v = t oder v = s), und alle möglichen Ziele liegen in G.
- **(B)** Für jede Klasse c = (t, s) ∈ G, mit v + 1 = Stufe von c und dem Maximum von f über die drei möglichen Absenderklassen in G:

      cap(c) + f_c + [nλ_c + α_c(n − 4t) + β_c(n − 4s)] − (max f)/ρ_v ≥ 0.

> **Bilanzlemma.** Dann ist Σ_{x: (t(x), s(x)) ∈ G} cap(t(x), s(x)) ≥ 0.

**Beweis.** Jedes x mit Klasse c ∈ G legt auf jede Umfärbung x → x^i die Ladung λ_c + α_cΔ_i t + β_cΔ_i s. Die Summe aller Ladungen ist ≤ 0: Hin- und
Rückweg zwischen zwei Merkmalen aus G haben zusammen nach (P) höchstens 0, Wege aus G hinaus auch. Andererseits legt jedes x nach (D) mindestens
die eckige Klammer aus (B). Also ist die Summe der eckigen Klammern über alle x ≤ 0. Beim Fluss kommt nach (F) alles Verschickte in G an, also ist
Σ_x f ≤ Σ_x (max f)/ρ_v nach dem Flusslemma. Summiert man (B) über alle x, folgt die Behauptung. ∎

**Wachsendes n.** Gilt zusätzlich **(M)** λ + α + β ≥ 0 für jede Klasse, dann bleibt (B) beim Übergang zu größerem n richtig: Die Klammer wächst um
λ + α + β je Blatt, und 1/ρ_v fällt. (P) und (F) bleiben ebenfalls richtig.

**Anwendung auf (U).** G = {t ≤ k ≤ s, (t, s) ≠ (k, k)}, S-Fluss, cap = s − k für t = k und cap = −D für t ≤ k − 1. Das Bilanzlemma sagt dann
P_k − D·c_{k−1} ≥ 0. Nur Klassen mit t ≤ k − 1 haben f > 0, ihre Ziele haben t ≤ k und s ≥ k + 1 und liegen in G.

**Anwendung auf (L').** G = {t ≥ k, s ≤ k − 1}, T-Fluss, cap = −(k − 1 − s) für t = k und cap = 1 für t ≥ k + 1. Nur Klassen mit
s ≤ k − 2 haben f > 0, ihre Ziele liegen in G.

Konstante Merkmale (t = s = 0) sind wegen k ≥ 2 von G aus nicht mit einem Schritt erreichbar.

## 6. Beweis von Satz 1

**(U) für k ≥ 7: eine Tabelle für alle k.** `zertifikate/U_ab07.json` enthält für r = k − t ∈ {0, …, 8} und e = s − k ∈ {0, …, 6} Zahlen
kλ, kα, kβ, f, die nicht von k abhängen. Der letzte Wert gilt jeweils auch für alle größeren r und e. Für n = 5k + 3 und u = 1/k ist

    Klammer = (5λ' + α' + β') + u·(3λ' + α'(3 + 4r) + β'(3 − 4e)),    1/ρ_{k+i} = (2 + (2i+2)u)/(3 + (3 − 2i)u),

mit λ' = kλ und so weiter. (B) wird nach Multiplikation mit 3 + (3 − 2i)u > 0 ein Polynom vom Grad ≤ 2 in u. Es ist auf [0, 1/7] nicht negativ, wenn seine drei
Bernstein-Koeffizienten p_0, p_0 + p_1/14, p_0 + p_1/7 + p_2/49 es sind. Für r über 8 wächst nur α'(3 + 4r)u, für e über 6 ist β = f = 0 und cap fällt nicht. (M) gilt,
also reicht n = 5k + 3 für alle n ≥ 5k + 3.

**(U) für k = 2 bis 6.** Je eine Tabelle `U_k02.json` bis `U_k06.json` bei n = 5k + 3, mit (M) für alle größeren n. Die letzte Spalte e = E gilt für alle größeren
e. Dort ist β = f = 0, und cap fällt nicht.

**(L) über eine Summe.** Sei a_r = #{t = k, s ≤ k−1−r} und b_j = #{t = k+j, s ≤ k−1}. Weil s ≥ 1 ist, ist die linke Seite von (L') gleich
Σ_{r=1}^{k−2} a_r, die rechte ist Σ_{j≥1} b_j. Sei Π_j = ρ_k·ρ_{k+1}⋯ρ_{k+j−1}. Das Flusslemma auf den Stufen t = k, …, k+j−1 gibt für j ≤ r

    a_r ≤ #{t = k+j, s ≤ k−1−r+j}/Π_j ≤ b_j/Π_j,   solange n ≥ 4(k+j−1) + 2.

> **(L\*)** Ist n ≥ 4(k+J−1) + 2 und Π_1 + … + Π_J ≥ k − 2, dann gilt (L).

Beweis: Alle Π_j sind ≥ 1. Lege die Einheitsintervalle r = 1, …, k−2 der Reihe nach auf Abschnitte der Längen Π_1, Π_2, …. Abschnitt j beginnt bei
Π_1 + … + Π_{j−1} ≥ j − 1, trifft also nur r ≥ j. Ist w_{rj} der Anteil von r in Abschnitt j, dann ist
a_r = Σ_j w_{rj}a_r ≤ Σ_j w_{rj}b_j/Π_j, und Summieren über r gibt Σ a_r ≤ Σ b_j. ∎

(L\*) wird mit n leichter, es genügt n = 5k + 3.

- **k ≤ 149:** `check_certificates.py` rechnet (L\*) exakt nach. Es gilt für alle k außer 6, 8 bis 22, 25 und 26.
- **k ≥ 150:** Für 0 ≤ i ≤ k/10 ist ρ_{k+i} = (3k+3−2i)/(2k+2i+2) ≥ (2,8k+3)/(2,2k+2) > 5/4. Mit J = ⌊k/10⌋ + 1 ist
  Σ Π_j ≥ 5((5/4)^J − 1). Für 10m ≤ k ≤ 10m+9 reicht 5((5/4)^{m+1} − 1) ≥ 10m + 7. Das stimmt für m = 15 (172 ≥ 157), und von m zu m+1
  wächst links um mehr als 40, rechts um 10.
- **k = 6, 8 bis 22, 25, 26:** Je eine Tabelle `L_k….json` für das Bilanzlemma bei n = 5k + 3, mit (M) für alle größeren n. Hier ist r = t − k und
  e = k − 1 − s, der letzte Wert von r gilt für alle größeren r. In dieser letzten Zeile ist λ = α = β = f = 0 und cap = 1.

Damit gelten (U) und (L) für alle k ≥ 2 und n ≥ 5k + 3. ∎

## 7. Beweis von Satz 2

**(U) mit beiden Flüssen, ohne Ladungen.** Sei 0 < δ ≤ 1, E eine natürliche Zahl, δ²E > 1 + 3δ und ρ_{k+E} > 1 + δ. Wähle η > 0 so klein, dass mit
D = 1 + η, q = 1/(D + δ) und A = (D + 2qδ)/(1 − q) noch ρ_{k+E} ≥ D + δ und δE ≥ A gilt. Das geht, denn für η → 0 geht A gegen (1 + 3δ)/δ.

Jedes x mit t ≤ k − 1 und e = s − k ≥ 0 schickt α(e) im T-Fluss und β(e) im S-Fluss, mit β(−1) = 0 und für e ≥ 0

    α(e) = min(A, δ·max(e − 1, 0)),    β(e) = max(0, D + qα(e+1) + qβ(e−1) − α(e)).

*(i) α(e) + β(e) ≤ A.* Für e = 0 ist die Summe D ≤ A. Sonst ist sie α(e) ≤ A oder D + q(α(e+1) + β(e−1)) ≤ D + q(α(e−1) + 2δ + β(e−1)) ≤
D + 2qδ + qA = A.

*(ii) Ist α(e) = A, dann ist β(e) = 0.* Für das kleinste solche e ist α(e−1) ≥ A − δ, also β(e−1) ≤ δ nach (i), und
D + qA + qδ − A = −qδ < 0. Für die folgenden e ist β(e−1) = 0 und D + qA − A < 0. Also ist β(e) > 0 nur für δ(e − 1) < A ≤ δE, das heißt e ≤ E.

*(iii) q(α(e+1) + β(e−1)) ≤ e für e ≥ 1, und α(e) + β(e) ≤ D + e.* Für e = 1: q(α(2) + β(0)) ≤ q(δ + D) = 1. Für e ≥ 2 ist nach Induktion
q(α(e+1) + β(e−1)) ≤ q(D + e − 1 + 2δ) = 1 + q(e − 1 + δ) ≤ e, denn qδ ≤ q(η + δ) = 1 − q ≤ (1 − q)(e − 1). Die zweite Aussage folgt jeweils: Die Summe ist
α(e) ≤ δ(e − 1) oder D plus die linke Seite der ersten.

Die Flüsse sind erlaubt: T-Fluss nur von Stufen t ≤ k − 1, S-Fluss nur von Stufen s ≤ k + E, und überall ist 1/ρ ≤ q. α wächst in e, also bekommt eine
Klasse (t, k + e) höchstens qα(e+1) + qβ(e−1). Bilanz:

- t ≤ k − 1, e ≥ 0: Bedarf D plus Zufluss ist nach Definition von β höchstens α(e) + β(e), also das Verschickte.
- t = k, e ≥ 1: Zufluss ≤ e = cap nach (iii). Hier wird nichts verschickt.
- e = 0 bei t = k und alle Klassen mit e < 0: Zufluss 0, weil α(0) = α(1) = 0 und β(−1) = 0.

Summieren über alle Merkmale gibt D·c_{k−1} ≤ P_k. Alle Bedingungen bleiben für kleinere k bei gleichem n richtig, mit denselben δ, E, η.

**Einsetzen.** Sei δ = ε/4 und E = ⌊(16 + 12ε)/ε²⌋ + 1. Dann ist δ²E > 1 + 3δ und E ≤ 29/ε². ρ_{k+E} > 1 + δ heißt n > (4 + 2δ)(k + E) + 2 + 2δ. Das folgt aus
(ε/2)k > 4,5·29/ε² + 2,5, wegen 2,5 ≤ 2,5/ε² also aus k > 266/ε³. Vorausgesetzt ist k ≥ 800/ε³.

**(L).** Für i ≤ (εk/2 − 2,5)/4,5 ist ebenso ρ_{k+i} ≥ 1 + δ. Das sind mindestens J ≥ εk/9 − 0,56 ≥ εk/10 Stufen, weil εk ≥ 800 ist. Also
Σ_{j ≤ J} Π_j ≥ Σ_{j ≤ J} jδ ≥ δJ²/2 ≥ ε³k²/800 ≥ k, und (L\*) gilt. ∎

## 8. Rechenprobe

Numerik ist ein Hinweis, kein Beleg. Alle Läufe dauern zusammen unter einer Minute.

```
python3 check_flip_lemma.py                      # Tabellen aus Abschnitt 3
python3 -I check_certificates.py                 # alle Tabellen aus Abschnitt 6, exakt, nur Standardbibliothek
g++ -O3 -march=native -std=c++17 -o /tmp/cst check_small_trees.cpp
/tmp/cst single 14                               # Abschnitt 3 für alle Baumformen
/tmp/cst pairs 9                                 # Abschnitt 4 für alle Baumpaare
/tmp/cst range 18 3 15 1; /tmp/cst range 23 4 3 1
```

| Probe | Umfang | Ergebnis |
|---|---|---|
| Umfärbungslemma, (D), Flusslemma, gleiche Verteilung | alle Baumformen und alle Merkmale, n = 4 bis 14 | keine Abweichung. Das Umfärbungslemma wird für jedes n mit Gleichheit erreicht |
| Gleichung (1) und Folgen des Flusslemmas für beide Bäume | alle Paare n = 5 bis 9 (T bis auf Umbenennen), 810.804 Paare bei n = 9 | keine Abweichung |
| P_k > c_{k−1} ≥ N_k im Bereich von Satz 1 | k = 1 bei n = 8, 9 vollständig; Stichproben n = 18 (k ≤ 3, 30 Paare) und n = 23 (k ≤ 4, 6 Paare), halb Nachbarbäume, halb Zufall | gilt immer |
| Positivkontrolle | n = 8, k = 2, außerhalb des Bereichs | T verliert mit Abstand −2, wie bekannt |

`make_certificates.py` hat die Tabellen mit einem linearen Programm gesucht (braucht scipy). Dem muss man nicht trauen, das Prüfprogramm ist getrennt
geschrieben und benutzt nur die Aussage des Bilanzlemmas.

## 9. Grenzen und nächste Schritte

- **Unter 4k geht es so nicht.** Bei n = 4v gibt es Merkmale ohne erhöhende Umfärbung (u = 0), zum Beispiel aabb auf dem Baum aa|bb. Das Flusslemma
  in dieser Form endet dort. Bis zur Vermutung (3k + 3) braucht es Schritte mit mehreren Blättern zugleich.
- **Zwischen 4k und 5k** lässt sich für einzelne k noch etwas holen. Dasselbe lineare Programm fand (Fließkomma, nicht exakt nachgeprüft) n ≥ 22 für k = 4,
  n ≥ 51 für k = 10, n ≥ 142 für k = 30.
- **Bis zur ganzen Vermutung trägt Abschnitt 4 so nicht.** Am Rand n = 3k + 3 ist (L), also c_{k−1} ≥ N_k, falsch. Gegenbeispiel vom Gegenspieler
  dieses Projekts (Zweig `claude/project-thread-jy5iv3`), hier mit eigenem Programm nachgezählt: n = 12, k = 3,
  T = ((((((0,1),(2,3)),(6,7)),(8,9)),(10,11)),(4,5)), S = (((8,9),(10,11)),((2,3),((4,5),((0,1),(6,7))))). Dort ist P_3 = 80, c_2 = 46, N_3 = 48.
  T gewinnt trotzdem mit Abstand 32. Satz 1 und 2 sind nicht betroffen, (12, 3) liegt außerhalb ihres Bereichs. Möglicher Ersatz:
  P_k > D·c_{k−1} ≥ N_k mit einem D zwischen 1 und k/(k − 1). Das ist **nur gerechnet, nicht bewiesen**: Laut Gegenspieler war das kleinste gefundene
  P_k/c_{k−1} am Rand k/(k − 1) für k = 3 bis 9, das kleinste c_{k−1}/N_k stieg von 0,958 bei k = 3 auf 0,997 bei k = 7.
- **Für Lean** passend: Abschnitt 3 ist eine Induktion über gewurzelte Bäume mit endlicher Tabelle, Abschnitt 6 besteht aus endlichen Prüfungen mit Brüchen.
