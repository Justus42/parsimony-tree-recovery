# Sparsamkeit findet jeden Baum ab n ≥ (3 + ε)k, wenn k groß ist

Stand 22.12.2026, Claude Opus 5.6. **Status von Satz A: geprüft.** Lean-Satz `PhyloTree.exists_isUniqueMPTree` in
`lean/Parsimony/LargeK.lean`, Commit `e452f5f`, Urteil in `pruefungen/pr-028.md`.

- **Grenze:** K(ε) ist nicht beziffert. Für ein festes k, etwa k = 4, folgt nichts.
- **Papierbeweis:** Geprüft ist die Aussage, nicht jeder Schritt hier. Lean beweist die Abschnitte 3 bis 5 und 8 auf anderem Weg. Den Text
  unten hat eine zweite, unbeteiligte Sitzung gelesen und keine Lücke gefunden (`pruefungen/pr-021.md`).
- Kein Mathematiker hat geprüft. Nach unserer Suche gibt es keinen Vorläufer des Satzes. Steels Arbeit von 1993 ist
  ganz gelesen, seine Dissertation von 1989 nur in den einschlägigen Kapiteln, der Rest nach Stichworten bei schlechter Texterkennung. Lücken:
  dieser Rest, MathSciNet und Google Scholar (`literatur/2026-12-22-literaturwache-3k-eps.md`, Abschnitt 2a).

## 1. Aussage

Bezeichnungen wie in `../schranke-5k/BEWEIS.md`: T ≠ S sind ungewurzelte binäre Bäume mit denselben n benannten Blättern, t(x) und s(x) die
Änderungszahlen eines Merkmals x, A_v(T) = {t = v}.

> **Satz A.** Zu jedem ε > 0 gibt es eine Zahl K(ε), so dass für alle k ≥ K(ε), alle n ≥ (3 + ε)k und alle T ≠ S mit n Blättern gilt: Σ_{x ∈ A_k(T)}
> t(x) < Σ_{x ∈ A_k(T)} s(x).
>
> **Folgerung.** Für jede Zahl C > 3 bleiben im Bereich n ≥ Ck höchstens endlich viele Paare (n, k) offen, alle mit k < K(C − 3) und n ≤ 5k + 2.

**Voraussetzung:** Satz 1 aus `../schranke-5k/BEWEIS.md` (T gewinnt für n ≥ 5k + 3, in Lean auf `main`, `lean/Parsimony/FiveK.lean`). Er erledigt n ≥
5k + 3. Alles andere steht hier. Ohne ihn bliebe derselbe Beweis für (3 + ε)k ≤ n ≤ C'k mit jeder festen Zahl C' richtig.

**Was der Satz nicht sagt.**
- K(ε) ist zwar aus dem Beweis berechenbar, aber astronomisch groß. Für ein konkretes kleines k, etwa k = 4, folgt nichts Neues.
- Der Rand der Vermutung, n = 3k + 3, ist nicht erreicht. Mit dieser Methode geht er auch nicht (Abschnitt 10).

**Einordnung.**
- *Bekannt bzw. übernommen:* Umfärben einzelner Blätter und die gleiche Verteilung (Vu-Le, Quelle in `../schranke-5k/BEWEIS.md`), Fitch-Nachrichten,
  die Anzahl |A_v| (M. A. Steel, Dissertation, Massey University 1989, Theorem 5.22; Carter u. a. 1990; Steel, Discrete Appl. Math. 41 (1993)
  245–261, Theorem 7.1). Aus `../schranke-5k`: die Aufteilung in (U) und (L), die Flussgewichte aus dem Beweis von Satz 2
  dort, (L\*). Das Zerschneiden des Baums in fast unabhängige Stücke und Ungleichung (5): M. Steel, L. Goldstein, M. S. Waterman, *A central limit
  theorem for the parsimony length of trees*, Adv. Appl. Probab. 28 (1996) 1051–1071, dort Lemma 3 und 4. Gelesen in automatischer
  Texterkennung, Seiten 1051 bis 1070, Formeln teils verstümmelt.
- *Leicht:* Abschnitt 2 und die Rechnungen in 6 und 7, wenn man das typische Flusslemma hat.
- *Neu gegenüber dem Repo:* das Entkoppeln (3), das typische Flusslemma (5) und die untere Schranke für c_{k−1} (8). Zu (3) und (5) wurde nach unserer
  Suche nichts gefunden, mit den Lücken von oben. Zu (8) wurde nicht eigens gesucht.

**Idee.** Das alte Flusslemma rechnet mit dem schlechtesten Merkmal und verliert den Faktor 4 statt 3. Merkmale mit wenigen erhöhenden Umfärbungen
sind aber exponentiell selten. Für fast alle Merkmale in A_v ist das Verhältnis von senkenden zu erhöhenden Umfärbungen etwa
|A_v|/|A_{v+1}|, und das ist genau für n > 3v (ungefähr) kleiner als 1. Die seltenen Ausnahmen dürfen vernachlässigt werden, weil c_{k−1} nie
kleiner ist als |A_k| geteilt durch eine feste Potenz von n. Schritte mit mehreren Blättern werden dafür nicht gebraucht.

## 2. Zählen

**Nachrichten** a, b, ∗ und join wie im alten Beweis, Abschnitt 2. Wir benutzen mehrmals: Ersetzt man einen gewurzelten Teilbaum durch seine Nachricht
(a oder b: ein Blatt dieser Farbe; ∗: nichts), sinkt die Änderungszahl genau um seine inneren Kosten. **(E)** Ändert man eine einzelne solche
Nachricht, ändert sich das Minimum im Rest um höchstens 1.

**Status.** Blatt i hat in x den Status u, d oder z, wenn es die eigene Farbe, die Gegenfarbe oder ∗ empfängt. Umfärben von i ändert die Änderungszahl
dann um +1, −1 oder 0. u(x) und d(x) sind die Anzahlen.

Sei 0 < z ≤ 1. Für einen gewurzelten Baum mit m Blättern sei X_m = Σ z^Kosten über die Belegungen mit Nachricht a, ebenso für b, und Y_m dasselbe für
∗. Ein Blatt hat X_1 = 1, Y_1 = 0, und nach der gleichen Verteilung darf man die Form „ein Blatt nach dem anderen“ nehmen:

    X_{m+1} = X_m + Y_m,   Y_{m+1} = 2zX_m,   Z_n := Σ_x z^{t(x)} = 2X_n + Y_n.

Insbesondere Y_m ≤ 2zX_m. μ = μ_z^T sei die Verteilung auf den Merkmalen mit Gewicht z^{t(x)}/Z_n.

**Ein Blatt.** Ist n ≥ 2, dann hat jedes Blatt in jedem Baum mit n Blättern den Status u mit Wahrscheinlichkeit g(n) = X_{n−1}/((1+z)X_{n−1} +
Y_{n−1}) und den Status d mit z·g(n). Denn der Rest ist ein gewurzelter Baum mit n − 1 Blättern. Sei y > 0 mit y² + y = 2z und υ = 1/(1 + z + y).
Wegen z ≤ 1 ist y ≤ 1, also υ ≥ 1/3.

    |g(n) − υ| ≤ 8·2^{−n}.                                                                         (2)

Beweis: Mit λ = 1 + y und μ' = −y ist X_m = (λ^m − μ'^m)/(λ − μ'), denn beide lösen w² = w + 2z. Also Y_m/X_m − y = X_{m+1}/X_m − λ = μ'^m/X_m. Mit r
= y/λ ≤ 1/2 ist X_m ≥ λ^{m−1}(1 − r²)/(1 + r) = λ^{m−2}, also |Y_m/X_m − y| ≤ λ²r^m ≤ 4·2^{−m}. Die Nenner in g und υ sind ≥ 1. ∎

**Schichten.** Aus Z_n = X_n + X_{n+1} und X_m = Σ_j C(m−1−j, j)(2z)^j folgt |A_v| = 2^v [C(n−1−v, v) + C(n−v, v)] und

    R_v := |A_{v+1}|/|A_v| = 2(2n−3v−3)(n−2v)(n−2v−1) / ((2n−3v)(v+1)(n−v−1)).

Für n ≥ 6 fällt R_v in v, denn jeder der Faktoren (2n−3v−3)/(2n−3v), (n−2v)/(v+1), (n−2v−1)/(n−v−1) fällt. Setze **z_v = 1/R_v = |A_v|/|A_{v+1}|**. Es
wächst in v, und

    z_v ≥ (v+1)/(2n).                                                                              (3)

Bei z = z_v ist |A_j|z^j am größten für j = v und j = v + 1 (gleich groß). Also ist

    |A_v| z^v = |A_{v+1}| z^{v+1} ≥ Z_n / n.                                                        (4)

## 3. Entkoppeln

Ab hier ist **z ∈ [z₀, 1] mit z₀ = 1/28** und c₀ = z₀²/8. Alle Konstanten hängen höchstens davon und von den genannten Größen ab, nie vom Baum.

Sei W ein Weg von einem Blatt i aus durch innere Knoten v_1, v_2, …, und H_j der dort seitlich hängende Teilbaum mit Nachricht r_j zum Weg. Ein
**gleiches Paar** ist r_{2p−1} = r_{2p} = γ ∈ {a, b}.

- **(a)** Läuft eine beliebige Nachricht über ein gleiches Paar, in welcher Richtung auch immer, kommt γ heraus: join(join(m, γ), γ) = γ.
- **(b)** Sind alle Farben außerhalb von H_{2p−1} ∪ H_{2p} vorgegeben, ist das Paar mit Wahrscheinlichkeit mindestens c₀ gleich. Denn der Rest der
  Kosten schwankt nach (E) höchstens um 2, also ist die Wahrscheinlichkeit für (γ, γ) mindestens z²·X X'/((2X+Y)(2X'+Y')) ≥ z²/(2+2z)² ≥ z²/16.
  Folglich sind h feste Paare alle ungleich mit Wahrscheinlichkeit höchstens (1 − c₀)^h.

> **Lemma 1.** Liegen zwischen den Blättern i ≠ j genau ℓ ≥ R innere Knoten, und ist 1_i die Anzeige „i hat Status u“, dann ist |E(1_i − υ)(1_j − υ)|
> ≤ ω_R := 2·2^{−R/2} + (1 − c₀)^{R/4 − 1}. Dasselbe gilt für Status d mit zυ statt υ.

**Beweis.** Nimm die ersten h = ⌊ℓ/4⌋ Paare, von i aus. F_{p,γ} sei das Ereignis, dass das p-te das erste gleiche ist, mit Farbe γ. Auf F_{p,γ} sei τ
der gewurzelte Teilbaum aus i und H_1, …, H_{2p}. Seine Nachricht ist nach (a) gleich γ. F_{p,γ} und der Status von i hängen nur von den Farben in τ
ab: Was von j her kommt, ist nach dem Paar gleich γ. Sind die Farben in τ fest, dann sind die übrigen Farben verteilt wie unter μ_z^{T'}, bedingt
darauf, dass das neue Blatt die Farbe γ hat; T' entsteht aus T, indem τ durch dieses eine Blatt ersetzt wird. Der Status von j ist in T und T'
derselbe. Vertauschen von a und b ändert ihn nicht, also hat er Status u mit Wahrscheinlichkeit g(n'), n' = Blattzahl von T' ≥ ℓ − 2h + 2 ≥ ℓ/2 + 2.
Also

    E(1_i − υ)(1_j − υ)1_{F_{p,γ}} = (g(n') − υ)·E(1_i − υ)1_{F_{p,γ}},

und die Summe über p, γ ist höchstens 2·2^{−ℓ/2} nach (2). Der Rest, kein gleiches Paar, trägt nach (b) höchstens (1 − c₀)^h bei. ∎

> **Lemma 2.** Für einen Baum mit m ≥ 2 Blättern ist E(u(x) − υm)² ≤ m·2^R + m²ω_R für jedes R ≥ 1. Ebenso für d mit zυ.

**Beweis.** Zu jedem i gibt es höchstens 2^{R−1} Blätter j mit weniger als R Knoten dazwischen. Diese Paare und i = j tragen je höchstens 1 bei, die
übrigen je höchstens ω_R. ∎

## 4. Zerschneiden

Lemma 3 und Ungleichung (5) stehen im Kern bei Steel, Goldstein und Waterman 1996 (dort Lemma 3 und 4). Zusatz hier: höchstens 4 Schnittkanten je Stück.

> **Lemma 3.** Sei W ≥ 2. Man kann in T höchstens m ≤ 2n/W Kanten so durchschneiden, dass jedes Stück höchstens 2W Blätter hat und an höchstens 4
> Schnittkanten stößt.

**Beweis.** Wurzle an einem Blatt und gehe von unten nach oben. Ein Blatt hat Gewicht 1, ein innerer Knoten die Summe der Werte seiner zwei Kinder.
Der Wert ist das Gewicht, wenn es unter W liegt. Sonst wird die Kante darüber geschnitten, und der Wert ist W/2. Jedes Gewicht ist < 2W, also hat ein
Stück weniger als 2W Blätter (das letzte mit dem Wurzelblatt höchstens 2W) und höchstens 3 Schnitte unter sich. Jedes abgeschnittene Stück hat Gewicht
≥ W, und alle Gewichte zusammen sind höchstens n + mW/2. Also mW ≤ n + mW/2. ∎

Zu einem Stück C sei n_C die Blattzahl und t_C(x) die Änderungszahl der Farben auf C im Baum, den C ist (Schnittkanten schicken ∗). Eine Schnittkante
kostet 0 oder 1, also

    Σ_C t_C(x) ≤ t(x) ≤ Σ_C t_C(x) + m.                                                              (5)

Sei ν das Produkt der Verteilungen μ_z^C. Aus (5) und z₀ ≤ z ≤ 1 folgt für jedes Ereignis E

    μ_z^T(E) ≤ z₀^{−m} ν(E).                                                                        (6)

Ein Blatt i in C heißt **offen**, wenn für mindestens eine Schnittkante e an C gilt: Auf dem Weg von i nach e gibt es kein gleiches Paar (r_{2p−1},
r_{2p}), dessen beide hängenden Teilbäume frei von Schnittkanten sind, auch an der Kante zum Weg.

- **(c)** Ist i nicht offen, hat i in T und in C denselben Status. Denn ersetze die Nachrichten der Schnittkanten eine nach der anderen durch ∗. Das
  gleiche Paar auf dem Weg nach e hängt von keiner Schnittkante ab, und nach (a) kommt hinter ihm immer γ an.
- **(d)** Unter μ_z^C ist die erwartete Zahl offener Blätter höchstens 4·2^R + 4n_C(1 − c₀)^{R/2 − 4}. Denn zu e gibt es höchstens 2^{R−1} Blätter in
  C mit weniger als R Knoten auf dem Weg. Für die anderen hat der Weg mindestens ⌊R/2⌋ Paare, höchstens 3 davon sind durch andere Schnittkanten
  verdorben, und (b) gilt in C genauso.

## 5. Das typische Flusslemma

> **Lemma 4.** Zu jedem η > 0 gibt es W und N, so dass für alle z ∈ [z₀, 1], n ≥ N und alle T mit n Blättern gilt: μ_z^T(|u − υn| ≥ ηn) ≤ e^{−n/W} und
> μ_z^T(|d − zυn| ≥ ηn) ≤ e^{−n/W}.

**Beweis** für u, für d wörtlich gleich. Zerschneide nach Lemma 3. Sei V_C = |u_C − υn_C| + Zahl der offenen Blätter in C, mit u_C aus dem Stück
allein. Nach (c) ist
|u − υn| ≤ Σ_C V_C. Es ist 0 ≤ V_C ≤ 4W, und nach Lemma 2 und (d) gilt im Mittel unter μ_z^C

    E V_C ≤ (2W·2^R + 4W²ω_R)^{1/2} + 4·2^R + 8W(1 − c₀)^{R/2 − 4} + 1 =: ζW

(die 1 deckt Stücke mit einem Blatt ab). Wählt man erst R und dann W groß, wird ζ beliebig klein. Setze M = (2 ln 28 + 2)/η und wähle R, W so, dass
3e^{4M}ζ ≤ 1. Weil exp konvex ist, gilt E e^{MV_C/W} ≤ 1 + (e^{4M} − 1)·E V_C/(4W) ≤ exp(e^{4M}ζ). Unter ν sind die V_C unabhängig, es sind höchstens
m + 1 ≤ 3n/W Stücke (n ≥ W). Mit (6)

    μ_z^T(Σ V_C ≥ ηn) ≤ exp( (2n/W) ln 28 − Mηn/W + (3n/W)e^{4M}ζ ) ≤ exp(−n/W). ∎

**Parameter.** Ab hier 0 < ε ≤ 2 (größere ε folgen daraus). Seien k' und n mit (3 + ε)k' ≤ n ≤ 7k'. Setze σ = ε/2, θ = ε/8, δ₀ = σ/(4(1+σ)) ≤ 1/8, **q
= 1 − δ₀**. Für ganze v mit k'/2 ≤ v ≤ (1+θ)k' und großes n gilt

    1/28 ≤ z_v ≤ 1 − 3δ₀.                                                                           (7)

Links ist das (3). Rechts: Mit c = n/v ist z_v = (c−1)/(2(c−2)²) + O(1/n), gleichmäßig, weil n − 2v ≥ v. Es ist c ≥ (3+ε)/(1+θ) ≥ 3 + σ, der Ausdruck
fällt in c, und bei c = 3 + σ ist er (1 + σ/2)/(1+σ)² ≤ 1/(1+σ) = 1 − 4δ₀.

Folgen: Für v ≤ k' ist |A_v| ≤ |A_{k'}|. Für v < k'/2 ist |A_v| ≤ (1−3δ₀)^{⌊k'/2⌋}|A_{k'}|. Für k' < v ≤ (1+θ)k' + 1 ist |A_v| ≤ 28^{v−k'}|A_{k'}|.

**Winzig** nennen wir eine Größe, die höchstens Cn^C e^{−γn}|A_{k'}| ist, mit C, γ > 0 nur von ε abhängig. Summen von höchstens polynomiell vielen
winzigen Größen, auch mal feste Potenzen von n, sind winzig.

> **Lemma 5 (typisches Flusslemma).** Sei B einer der Bäume T, S mit Änderungszahl v_B und v eine Stufe mit k'/2 ≤ v ≤ k' + O(log k'). Sei 0 ≤ f ≤ F
> auf {v_B = v}. Dann kann man f über Umfärbungen einzelner Blätter auf {v_B = v + 1} verschicken, so dass jedes x höchstens f(x) abschickt, insgesamt
> nur F·winzig liegen bleibt, und jedes y höchstens q·max f(x) über seine Absender x erhält, bis auf Empfänger, die zusammen nur F·winzig erhalten.

**Beweis.** Nimm η = δ₀/3 und z = z_v. Nenne x ∈ A_v gut, wenn u(x) ≥ (υ−η)n, und y ∈ A_{v+1} gut, wenn d(y) ≤ (zυ+η)n. Nach Lemma 4 und (4) sind
höchstens n·e^{−n/W}|A_v| Merkmale in A_v und n·e^{−n/W}|A_{v+1}| in A_{v+1} nicht gut. Gute x schicken f(x) zu gleichen Teilen an ihre u(x) > 0
Nachbarn in A_{v+1}, die anderen nichts. Ein gutes y erhält wegen υ ≥ 1/3 höchstens

    max f · (zυ+η)/(υ−η) ≤ max f · (1−3δ₀+3η)/(1−3η) ≤ q·max f,   denn 6η = 2δ₀.

Ein nicht gutes y erhält höchstens n·F/((υ−η)n) ≤ 5F. ∎

Beim Umfärben eines Blattes ändert sich die Änderungszahl im anderen Baum um höchstens 1. Mehr wird über das Paar T, S nicht gebraucht.

## 6. (U): (1+δ)·c_{k'−1} ≤ P_{k'} + winzig

P_k = Σ_{t=k}(s−k)_+, N_k = Σ_{t=k}(k−s)_+, c_j = #{t ≤ j, s ≥ j+1} = #{t ≥ j+1, s ≤ j} (gleiche Verteilung).

Setze δ = (1/q − 1)/2 und D = 1 + δ. Dann ist q(D + δ) = 1 und 1 − q = 2qδ, und δ ≤ 1. Weiter A = (D + 2qδ)/(1 − q) und E ganz mit δE ≥ A, sowie

    α(e) = min(A, δ·max(e−1, 0)),   β(−1) = 0,   β(e) = max(0, D + qα(e+1) + qβ(e−1) − α(e))   (e ≥ 0).

Wie in `../schranke-5k/BEWEIS.md`, Abschnitt 7, gilt:

- **(i)** α(e) + β(e) ≤ A. Für e = 0 ist es D. Sonst ist die Summe α(e) oder ≤ D + q(α(e−1) + 2δ + β(e−1)) ≤ D + 2qδ + qA = A.
- **(ii)** β(e) = 0 für e > E. Beim kleinsten e mit α(e) = A ist β(e−1) ≤ δ nach (i), also D + qA + qδ − A = −qδ < 0; danach ist β(e−1) = 0. Und α(e)
  < A gibt δ(e−1) < A ≤ δE.
- **(iii)** q(α(e+1) + β(e−1)) ≤ e für e ≥ 1. Für e = 1 ist es ≤ q(δ + D) = 1. Für e ≥ 2 ist nach Induktion α(e−1) + β(e−1) ≤ D + e − 1, also die
  linke Seite ≤ q(D + e − 1 + 2δ) = 1 + q(e−1) + qδ ≤ e, weil qδ ≤ 1 − q. Daraus folgt α(e) + β(e) ≤ D + e, was die Induktion braucht (δ ≤ 1).

Jedes x mit k'/2 ≤ t ≤ k'−1 und e = s − k' ≥ 0 schickt α(e) im T-Fluss (Lemma 5 mit B = T, Stufe t) und β(e) im S-Fluss (B = S, Stufe s ≤ k' + E, nach
(ii)). Bis auf winzige Mengen erhält ein y mit Klasse (t, e) höchstens qα(e+1) + qβ(e−1), denn der T-Fluss kommt aus e−1, e, e+1, der S-Fluss aus e−1,
und α wächst. Bilanz:

- k'/2 ≤ t ≤ k'−1, e ≥ 0: D + Zufluss ≤ α(e) + β(e), nach Definition von β.
- t = k', e ≥ 1: Zufluss ≤ e = s − k' nach (iii).
- e = −1 oder (t, e) = (k', 0): Zufluss 0, weil α(0) = α(1) = β(−1) = 0.
- t < k'/2: insgesamt nur winzig viele Merkmale, jedes erhält höchstens A.

Verschickt = erhalten + liegen geblieben. Also ist D·#{k'/2 ≤ t ≤ k'−1, s ≥ k'} ≤ P_{k'} + winzig, und mit den winzig vielen t < k'/2 folgt (U). ∎

## 7. (L): N_{k'} ≤ c_{k'−1} + winzig

Sei a_r = #{t = k', s ≤ k'−1−r} und b_j = #{t = k'+j, s ≤ k'−1}. Weil s = 0 nur bei konstanten x vorkommt, ist N_{k'} = a_0 + Σ_{r=1}^{k'−2} a_r und
c_{k'−1} = a_0 + Σ_{j≥1} b_j. Lemma 5 mit B = T und der Anzeigefunktion von {t = v, s ≤ m} gibt #{t = v, s ≤ m} ≤ q·#{t = v+1, s ≤ m+1} + winzig. Also
a_r ≤ q^j b_j + winzig für 1 ≤ j ≤ r und j ≤ J, wobei J das kleinste ist mit Σ_{j≤J} q^{−j} ≥ k' − 2. Es ist J = O(log k'), die benutzten Stufen sind
also erlaubt, und 28^J ist polynomiell. Lege die Einheitsintervalle r = 1, …, k'−2 der Reihe nach auf Abschnitte der Längen q^{−1}, q^{−2}, ….
Abschnitt j beginnt bei mindestens j − 1, trifft also nur r ≥ j. Mit w_{rj} = Anteil von r in Abschnitt j ist Σ_r a_r ≤ Σ_{r,j} w_{rj}q^j b_j + winzig
≤ Σ_j b_j + winzig. ∎

## 8. c_{k−1} ist nicht winzig

> **Lemma 6.** Seien (3+ε)k ≤ n ≤ 5k+2 und k groß. Dann ist c_{k−1} ≥ β·n^{−30}|A_k| mit β > 0 nur von ε abhängig.

**Schritt 1: eine Kirsche, die S nicht hat.** Fasse Blätter zu Blöcken zusammen: Solange zwei Blöcke in T und in S eine Kirsche bilden, werden sie ein
Block. Jeder Block ist in T und S derselbe gewurzelte Teilbaum. Die beiden Bäume auf den Blöcken bleiben verschieden, haben also mindestens 4 Blöcke.
Am Ende gibt es eine Kirsche (B₁, B₂) von T, die in S keine ist. Auf dem Weg von B₁ nach B₂ in S hängen dann p ≥ 2 Teilbäume C_1, …, C_p, von B₁ aus
gezählt.

**Schritt 2.** *Sei x mit Nachrichten von B₁ und B₂ in {a, b}, und in S schicke C_1 die Nachricht a, C_2 und C_p die Nachricht b. Dann gilt t ≠ s für
mindestens eines der vier Merkmale, die aus x entstehen, wenn man B₁ und/oder B₂ ganz umfärbt.*

Ganz umfärben vertauscht a und b in der Nachricht und ändert innere Kosten nicht. Schreibe t(β₁β₂), s(β₁β₂) nach den Nachrichten, ohne die gemeinsamen
inneren Kosten von B₁, B₂. In T ist mit der Nachricht ρ des Rests t(ab) = t(ba) = t₀ + 1, t(aa) = t₀ + [ρ = b], t(bb) = t₀ + [ρ = a]. Also ist
min(t(aa), t(bb)) < t(ab) = t(ba).

In S laufe die Nachricht β₂ über C_p, …, C_3, koste W(β₂) und komme als q'(β₂) an. Nach C_2 (Farbe b) wird daraus ∗ mit Kosten 1, falls q' = a, sonst
b. Von der anderen Seite kommt nach C_1 (Farbe a) die Nachricht a (β₁ = a) oder ∗ mit Kosten 1 (β₁ = b). Zusammen, bis auf eine gemeinsame Konstante,

    s(aβ₂) = W(β₂) + 1,   s(bβ₂) = W(β₂) + 1 + [q'(β₂) = a].

Angenommen t = s für alle vier. Aus s(ab) = s(ba) folgt W(b) = W(a) + [q'(a) = a]. Für p = 2 ist W = 0 und q'(a) = a, Widerspruch. Für p ≥ 3 ist C_p =
b, also W(a) = 1 + M(∗) und W(b) = M(b), wobei M(m) die Kosten ab C_{p−1} mit Startnachricht m sind. Nach (E) ist M(b) ≤ M(∗) + 1, also W(b) ≤ W(a).
Es folgt q'(a) ≠ a und W(a) = W(b) = w. Dann ist s(aa) = s(ab) = s(ba) = w + 1 ≤ s(bb), aber t(aa) oder t(bb) ist kleiner als t(ab). Widerspruch. ∎

**Schritt 3: viele solche x.** Ein gewurzelter Teilbaum mit Nachricht ∗ bekommt so eine Farbe: Haben die zwei Kinder der Wurzel Gegenfarben, färbe das
zweite Kind ganz um. Schicken beide ∗, mache dasselbe im ersten Kind. Die Nachricht wird farbig, die inneren Kosten sinken um genau 1. Danach färbe
bei Bedarf den ganzen Teilbaum um. Kennt man den Knoten, an dem umgefärbt wurde (oder „keiner“), und ob zuletzt alles umgefärbt wurde, ist das
umkehrbar. Jedes Ergebnis hat also höchstens 2n Urbilder.

Mache das in S mit den höchstens fünf disjunkten Teilbäumen B₁, B₂, C_1, C_2, C_p, bis Schritt 2 anwendbar ist, und nimm dann eines der vier Merkmale
mit t ≠ s. Aus x wird x'' mit |s(x'') − s(x)| ≤ 5 + 5 + 2 = 12 nach (E), und jedes x'' hat höchstens 4(2n)^5 Urbilder. Starte mit allen x mit s(x) = k
− 13. Das gibt mindestens |A_{k−13}|/(4(2n)^5) Merkmale mit t ≠ s und k − 25 ≤ s ≤ k − 1. Nach (7) ist
|A_{k−13}| ≥ 28^{−13}|A_k|.

**Schritt 4: von dort zu c_{k−1}.** Für ein j mit k − 25 ≤ j ≤ k − 1 haben also mindestens β₁n^{−5}|A_k| Merkmale s = j und t ≠ j. Mindestens die
Hälfte davon hat t < j, dann ist c_{j−1} so groß, oder t > j, dann ist es c_j. Es gibt also ein j' mit k − 26 ≤ j' ≤ k − 1 und c_{j'} ≥
½β₁n^{−5}|A_k|. Ist j' < k − 1, wende (U) mit k' = j' + 1 bei gleichem n an. Das ist erlaubt, denn (3+ε)k' ≤ n ≤ 7k' für große k. Es folgt

    c_{j'+1} ≥ #{t = j'+1, s ≥ j'+2} ≥ P_{j'+1}/n ≥ c_{j'}/n − winzig.

Nach höchstens 25 Schritten ist man bei c_{k−1}. Eine winzige Größe ist für große n kleiner als jede feste Potenz n^{−C}|A_k|. ∎

## 9. Schluss

Für n ≥ 5k + 3 gilt Satz 1. Sonst ist (3+ε)k ≤ n ≤ 5k + 2 ≤ 7k, und mit (U), (L) für k' = k und Lemma 6 ist

    P_k − N_k ≥ (1+δ)c_{k−1} − c_{k−1} − winzig ≥ δβn^{−30}|A_k| − winzig > 0

für alle k ab einer nur von ε abhängigen Schranke. ∎

**Rechenprobe** (Hinweis, kein Beleg). Ausgaben in `ergebnisse/`.

| Programm | prüft | Ergebnis |
|---|---|---|
| `check_steps.py` | Formeln aus 2; die Entkopplung in Lemma 1 als exakte Gleichung; (b); Lemma 3, (5) und (c); Schritt 2 mit echten Baumpaaren (n ≤ 10) und mit beliebigem Wegstück; die Umkehrbarkeit in Schritt 3; (i) bis (iii) | keine Abweichung |
| `check_blocks_large.py` | P_k > c_{k−1} ≥ N_k bei n = 3,1k und 3,25k für k = 30, 100, 300, vier Baumpaare mit gemeinsamen Teilbäumen, exakt | gilt immer. P/c zwischen 1,03 und 1,43, c/\|A_k\| zwischen 0,01 und 0,11 |

Nicht nachgerechnet sind die Grenzübergänge selbst („für große n“). Die Konstanten im Beweis sind dafür viel zu groß.

## 10. Grenzen und nächste Schritte

- **Für alle k ist n ≥ 4k + c mit den alten Mitteln wohl nicht erreichbar.** Das lineare Programm aus `../schranke-5k` braucht für (U) einen Abstand
  zu 4k, der mit k wächst: 7 bei k = 4, 11 bei k = 10, 22 bei k = 30, 32 bei k = 60 (`lp_thresholds.py`). Das ist Fließkomma mit Tabellen bis
  Größe 18 × 16, also ein Hinweis und kein Beweis. Näheres in `../versuche/2026-12-22-4k-fuer-alle-k.md`.
- **Ein brauchbares K(ε)** braucht ein schärferes Lemma 4. Der Weg über Stücke der Größe W ist bequem, aber sehr verschwenderisch. Die
  Ausnahmemerkmale direkt zu zählen (erzeugende Funktion mit einer Tabelle wie im Umfärbungslemma) wäre der nächste Schritt. Danach blieben endlich
  viele k für Tabellen.
- **Der Rand n = 3k + 3** ist mit (U) und (L) nicht erreichbar. Der Gegenspieler (Runde 3) meldet, exakt gezählt, bei (210, 69) ein Paar mit
  P_k/c_{k−1} = 0,998, also ist dort (U) falsch, während T klar gewinnt. Das widerspricht Satz A nicht: Dort ist n/k ≈ 3,04, und K(0,04) ist riesig.
  Es zeigt, dass K(ε) für ε → 0 wirklich wächst, soweit man (U) benutzt. Am Rand müsste man P_k − N_k direkt abschätzen.
- **Für Lean** sind die Abschnitte 2, 3, 4, 7 und 8 elementar und endlich. Der analytische Teil ist Lemma 4 (Chernoff-Schranke mit unabhängigen
  Stücken) und die Wahl der Konstanten.
