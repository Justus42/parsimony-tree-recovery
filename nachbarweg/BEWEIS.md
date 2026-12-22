# T gewinnt gegen alle Bäume mit höchstens fünf gemeinsamen Teilbäumen, ganzer Bereich n ≥ 3k + 3

Stand 22.12.2026, Claude Opus 5.6. **Status: behauptet.** Eine zweite, unbeteiligte Sitzung hat den Beweis gelesen und keine Lücke
gefunden (`pruefungen/pr-023.md`). Kein Mathematiker hat geprüft, es gibt keinen Lean-Beweis. Die ganze Vermutung ist damit **nicht** bewiesen. Begriffe wie in `ZIEL.md`.

## 1. Aussage

T und S sind verschiedene ungewurzelte binäre Bäume mit denselben n fest benannten Blättern, t(x) und s(x) die Änderungszahlen von x.
T und S haben *höchstens m gemeinsame Blöcke*, wenn beide aus Bäumen T', S' auf m Blättern entstehen, indem man in beiden Blatt i
durch denselben gewurzelten Teilbaum B_i ersetzt, für i = 1, …, m.

> **Satz.** T und S haben höchstens fünf gemeinsame Blöcke, und es ist k ≥ 1, n ≥ 3k + 3. Dann ist Σ_{x ∈ A_k(T)} t(x) < Σ_{x ∈ A_k(T)} s(x).

Mehr wird nicht vorausgesetzt, die Blöcke dürfen beliebig groß sein und jede Form haben. Vier Blöcke sind genau die Nachbarbäume. Fünf
Blöcke erfassen zusätzlich zwei Arten von Umbau: einen Teilbaum über zwei Verzweigungen statt über eine hinweg umhängen (Fall 3a in Abschnitt 4),
und den Tausch über Kreuz in Fall 3b. Beispiel: n = 9, k = 2,
T = (((0,1),2),(3,B)), S = (((1,3),0),(2,B)) mit B = (4,(5,(6,(7,8)))).

Die Schranke ist in dieser Form bestmöglich: Bei n = 3k + 2, k ≥ 2 verliert T schon gegen den Nachbarn mit den Größen (2, 2, 2, n − 6)
(Vu-Le, siehe Quellen; hier für k = 2 und 3 nachgerechnet).

**Quellen und Eigenanteil.** Der Fall mit vier Blöcken (Nachbarbäume) ist im Kern der Beweis von The-Anh Vu-Le in anderer Schreibweise:
<https://github.com/vltanh/phylogenetics-open-questions>, Commit `a657f5fb`, Paket `fischer2025-correctness.4-nni-parsimony-bound`, `docs/paper.tex`
(Apache 2.0). Dort stehen im selben Bereich n ≥ 3k + 3 schon:

- die Zählung mit X_d und Y_d, die Polynome I_m und ihre Koeffizienten (Abschnitte 2 und 3 hier),
- die Identität (2) und die Induktion mit dem Restglied 4z² für beliebig viele Faktoren,
- der Quotientenschluss aus (3c) für ein einzelnes I_m,
- Formel (4) mit dem Faktor 2(z − z²) und die Folgerung für [z^k]Δ,
- die Gegenbeispiele bei n = 3k + 2.

Eigen sind die Kegel-Schreibweise mit den Verschiebungen z^s, Formel (5), die Zerlegung von R und damit der Fall mit fünf Blöcken, dazu Abschnitt 6. Ob der Fall
mit fünf Blöcken anderswo steht, wurde nicht gesucht. Vu-Les Ergebnis geht nicht als Voraussetzung ein, der Beweis unten ist vollständig ausgeschrieben.
Fragestellung: M. Fischer, arXiv 2403.01282v5, Vermutung 2.

## 2. Zählen mit Blöcken

Fitch wie in `schranke-5k/BEWEIS.md`, Abschnitt 2: Ein gewurzelter Teilbaum schickt a, b oder ∗ nach oben, ∗ ist neutral, gleiche Farben
geben diese Farbe, a mit b gibt ∗ und kostet 1. Dort steht auch: Wie viele Merkmale auf einem Teilbaum mit d Blättern welche Nachricht
und welche Kosten haben, hängt nur von d ab. X_d(z) zähle die mit Nachricht a nach Kosten (ebenso viele wie mit b), Y_d(z) die mit ∗. Ein
zusätzliches Blatt gibt X_{d+1} = X_d + Y_d und Y_{d+1} = 2zX_d, mit X_1 = 1, Y_1 = 0. Also

    X_1 = X_2 = 1,   X_{d+1} = X_d + 2zX_{d−1},   Y_d = 2zX_{d−1} für d ≥ 2.                       (1)

Sei Δ(z) = Σ_x z^{t(x)}(s(x) − t(x)). Der Koeffizient bei z^k ist die Differenz der beiden Summen im Satz. Ein Merkmal gibt jedem Block eine
Nachricht. Die Änderungszahl ist die Summe der Kosten in den Blöcken plus die Kosten der Nachrichten auf T'. Die Blockkosten sind bei T und S
gleich. Ein Block mit Nachricht ∗ wirkt, als wäre sein Blatt aus T' und S' entfernt. Also:

> Δ = Σ_M D_M(z) · Π_{i ∈ M} X_{n_i} · Π_{i ∉ M} Y_{n_i}. Hier läuft M über die Mengen von Blöcken, n_i ist die Größe von Block i, und D_M ist
> Σ z^{t'}(s' − t') über alle Färbungen von M mit a und b, wobei t', s' die Änderungszahlen auf T' und S' sind, eingeschränkt auf M.

## 3. Der Kegel

Setze I_0 = 1 und I_m = X_{m+2} für m ≥ 1, also I_1 = 1 + 2z, I_2 = 1 + 4z, I_m = I_{m−1} + 2zI_{m−2}. Dann ist X_d = I_{max(d−2, 0)}, und der Koeffizient von
I_m bei z^j ist 2^j·C(m+1−j, j), mit C = 0 für j > m + 1.

> **(2)** Für a, b ≥ 2 ist I_a·I_b = I_{a+b} + 4z²·I_{a−2}·I_{b−2}.

Beweis: Mit λ + ρ = 1, λρ = −2z ist I_m = (λ^{m+2} − ρ^{m+2})/(λ − ρ). Nach Ausmultiplizieren mit (λ − ρ)² bleibt für den Faktor von λ^{a+b+2} zu prüfen
λ² − (λ − ρ) = ρ², also (λ − ρ)(λ + ρ − 1) = 0, ebenso mit λ und ρ vertauscht. ∎

> **Definition.** 𝓒_N ist die Menge der endlichen Summen von Termen c·z^s·I_m mit c > 0, s ≥ 0, m ≥ 0 und m ≥ N − 3s.

**(3a)** Ist N' ≤ N, dann 𝓒_N ⊂ 𝓒_{N'}. Summen bleiben in 𝓒_N. z·𝓒_N ⊂ 𝓒_{N+3}.

**(3b)** 𝓒_M·𝓒_N ⊂ 𝓒_{M+N}. Es genügt I_a·I_b ∈ 𝓒_{a+b}. Für a = 0 klar. Für a = 1: I_1² = I_2 + 4z²·I_0, und für b ≥ 2 ist
I_1·I_b = I_{b+1} + 2z(I_b − I_{b−1}) = I_{b+1} + 4z²·I_{b−2}. Für a, b ≥ 2 folgt es mit (2) durch Induktion, denn 4z²·𝓒_{a+b−4} ⊂ 𝓒_{a+b+2}.

**(3c)** Sei j ≥ 0, N ≥ 3j − 2 und F ∈ 𝓒_N mit mindestens einem Term mit s = 0. Dann ist [z^j]F > [z^{j−1}]F.

Beweis: Für jeden Term z^s·I_m gilt „≥“: Für j < s sind beide Koeffizienten 0, für j = s sind sie 1 und 0. Für i = j − s ≥ 1 ist m ≥ N − 3s ≥ 3i − 2.
Mit u = m + 2 − 2i ≥ i ist

    2^i·C(m+1−i, i) / (2^{i−1}·C(m+2−i, i−1)) = 2u(u+1) / (i(u+i)) > 1,   denn i(u+i) ≤ 2u².

Für s = 0 ist es in jedem Fall echt größer. ∎

> **Folgerung.** Ist Δ = 2z(1 − z)·R mit R ∈ 𝓒_{n−8} und hat R einen Term mit s = 0, dann ist [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

Denn [z^k]Δ = 2([z^{k−1}]R − [z^{k−2}]R), und n − 8 ≥ 3(k − 1) − 2 heißt n ≥ 3k + 3. ∎

## 4. Die Formeln für R

**Bis drei Blöcke** gibt es nur einen Baum, also D_M = 0 für |M| ≤ 3.

**Vier Blöcke.** T' = 01|23 und S' = 02|13. Nur M = alle vier zählt. Bei höchstens einem Blatt in der Minderheit ist t' = s'. Bei zwei gegen zwei ist
t' = 1 für {0,1} gegen {2,3}, sonst 2, und s' = 1 für {0,2} gegen {1,3}, sonst 2. Beide Farben zählen, also D = 2z − 2z² und

    R = X_{n_0}X_{n_1}X_{n_2}X_{n_3}.                                                                  (4)

Jedes X_d liegt in 𝓒_{d−2}, also R ∈ 𝓒_{n−8} nach (3b), und R hat einen Term mit s = 0, weil R bei z = 0 den Wert 1 hat.

**Fünf Blöcke, T' und S' haben einen gemeinsamen Split.** Eine Seite des Splits besteht aus zwei Blöcken. Zusammen sind sie in T und S derselbe
gewurzelte Teilbaum, also ein Block. Es bleiben vier Blöcke.

**Fünf Blöcke ohne gemeinsamen Split.** Es sei T' = 01|2|34, das heißt Kirschen {0,1} und {3,4}, Mitte 2. S' hat zwei andere Kirschen.

- *M = alle fünf.* Bei höchstens einem Blatt in der Minderheit ist t' = s'. Bei zwei Blättern in der Minderheit ist t' = 1, wenn sie eine Kirsche von T' sind,
  sonst 2, ebenso s' mit S'. Keine Kirsche ist gemeinsam. Also ist D = 2·(2z − 2z²) = 4z(1 − z).
- *M = alle außer i.* Nach dem Entfernen von i sind es Vierer-Bäume. Sind sie verschieden, ist D = 2z(1 − z), sonst 0. Sie sind für höchstens ein i gleich:
  - (3a) Mitte von S' ist nicht 2. Durch Umbenennen (0↔1, 3↔4, beide Seiten tauschen) ist S' = 13|0|24. Entfernen von 0, 1, 2, 3, 4 gibt für T' und S'
    12|34 und 13|24; 02|34 und 03|24; 01|34 und 13|04; **01|24 und 01|24**; 01|23 und 13|02. Gleich nur für i = 3.
  - (3b) Mitte von S' ist 2. Durch Umbenennen ist S' = 03|2|14. Entfernen gibt 12|34 und 23|14; 02|34 und 03|24; 01|34 und 03|14;
    01|24 und 02|14; 01|23 und 03|12. Nie gleich.

Schreibe x_i, y_i für X_{n_i}, Y_{n_i}. Dann ist

    R = 2·x_0x_1x_2x_3x_4 + Σ_i y_i·Π_{j ≠ i} x_j,   die Summe über alle i, bis auf höchstens eines.                 (5)

Wähle vier Blöcke p, q, r, u, die in der Summe vorkommen, und v sei der fünfte. Wegen X_{d+e} = X_dX_e + X_dY_e + Y_dX_e (zwei Teilbäume zusammensetzen) ist

    R = X_{n_p+n_q}·x_r x_u x_v + x_p x_q x_v·X_{n_r+n_u}  [ + y_v·x_p x_q x_r x_u, falls v vorkommt ].

Die ersten beiden Summanden liegen wie (4) in 𝓒_{n−8}. Der dritte ist 0 für n_v = 1. Sonst ist y_v = 2zX_{n_v−1} ∈ z·𝓒_{n_v−3} ⊂ 𝓒_{n_v}, das Produkt liegt also in
𝓒_{n_v + (n − n_v) − 8} = 𝓒_{n−8}. R hat bei z = 0 den Wert 2, also auch einen Term mit s = 0. Mit der Folgerung aus Abschnitt 3 ist der Satz bewiesen. ∎

Hat das Paar weniger als fünf Blöcke, ist es Fall „vier Blöcke“ oder S = T.

## 5. Rechenprobe

Numerik ist ein Hinweis, kein Beleg. `python3 check_theorem.py`, unter einer Minute, nur Standardbibliothek und numpy:

| Probe | Umfang | Ergebnis |
|---|---|---|
| Δ = 2z(1 − z)R gegen direktes Auszählen aller Merkmale mit Fitch | 520 zufällige Paare mit 4 oder 5 Blöcken, n ≤ 11 | keine Abweichung |
| Vorzeichen für alle k mit n ≥ 3k + 3 | alle Größen: 4 Blöcke bis n = 40, 5 Blöcke bis n = 24, 777.836 Muster | immer positiv |
| Gegenprobe bei n = 3k + 2 | dieselben Muster | 506 Muster nicht positiv, wie erwartet |

## 6. Beliebig weites Umhängen: Formel, Beweis an anderer Stelle

**Nachtrag, 22.12.2026:** `../umhaengen/BEWEIS.md` beweist Formel (7) (Abschnitt 2) und beantwortet Teilfrage A mit Ja. Status dort: behauptet, von einer frischen Sitzung auf Papier
und Rechnung geprüft (`pruefungen/pr-027.md`), nicht in Lean. Das betrifft nur ein einzelnes Umhängen. Der Text unten ist der Stand davor.

Hier wird nichts als Satz behauptet. Ein Teilbaum B hängt in T am Anfang und in S am Ende eines Wegs mit Teilbäumen D_0, …, D_l (Größen d_i, Summe A):
T = ((B, D_0), D_1, …, D_l), S = (D_0, D_1, …, (D_l, B)), sonst gleich. l = 2 sind die Nachbarn, l = 3 ist Fall (3a).

**Herleitung.** Schiebe B Schritt für Schritt, S_0 = T, S_i mit B zwischen D_i und D_{i+1}. Beim Schritt von S_i nach S_{i+1} ist E die Nachricht von (D_0, …, D_i) ohne B, M die mit
B am Anfang. Die Änderungszahl steigt um 1 bei E = B ≠ D_{i+1} = Rest und sinkt um 1 bei E = D_{i+1} ≠ B = Rest. Im ersten Fall ist M = E, weil ein a am Anfang die Nachricht nur
Richtung a schiebt, und T kostet außerhalb des linken Teils 1. Im zweiten kostet T dort auch genau 1. Der Beitrag des Schritts ist also
2z·X_B·X_{d_{i+1}}·X_{d_{i+2}+…+d_l}·V_i, wobei V_i bei B = a zählt: (E = a) minus (E = b). Die Zustände (E, M) sind (a,a), (b,b), (b,∗), (∗,a), (∗,∗). Übergänge mit dem nächsten D
geben V' = V(X + Y) + (1 − z)Xδ, δ' = δY + γX, γ' = γY + zδX für δ = #(∗,a), γ = #(b,∗), Start V = 0, δ = 1, γ = 0. Mit V = (1 − z)U:

    Δ = 2z(1 − z)·X_B·Σ_{i=0}^{l−2} U(d_0, …, d_i)·X_{d_{i+1}}·X_{d_{i+2}+…+d_l}.                              (6)

U hat nur nichtnegative Koeffizienten. **Hier nur angepasst und nachgerechnet** (Beweis siehe Nachtrag) ist die geschlossene Form

    Δ = X_B·( X_{A+1} − 2zX_A − Π X_{d_i+1} + 2Σ_{|M| ungerade} z^{(|M|+1)/2} Π_{i∈M} X_{d_i} Π_{i∉M} Y_{d_i} ).           (7)

Danach hinge Δ nur von B und den Größen d_i ab, **nicht von ihrer Reihenfolge**. (6) und (7) stimmen in 125 Fällen mit 3 bis 6 Teilen mit direktem Auszählen überein.

**Teilfrage A (hier offen, siehe Nachtrag).** Ist in (7) der Koeffizient bei z^k positiv für alle n = B + A ≥ 3k + 3 und alle Größen mit l ≥ 2? Das wäre der Satz für jedes einzelne Umhängen.
`scan_regraft.py` fand am Rand n = 3k + 3 für k = 2 bis 7 über alle Größen (bis zu 5.607 je k) nur positive Werte. Der kleinste gehört immer zum Nachbarn
(2, 2, 2, n − 6). Bei vier Teilen ist er für k = 3 bis 7 dreimal, für k = 2 viermal so groß. Mit mehr Teilen wächst er in diesen Tabellen weiter, nur für k = 2 ist er bei sechs und
bei sieben oder mehr Teilen gleich (20).

**Warum der Beweis aus Abschnitt 4 hier nicht reicht:** Ab fünf Teilen liegt R nicht mehr immer im Kegel, siehe `versuche/nachbarweg.md`, Punkt 5.
