# Große k: Glattheit wird nicht gebraucht, und getrennte Umbaustellen lassen sich einzeln abschätzen

**Status: behauptet.** Von einer frischen Sitzung gegengelesen, keine Lücke gefunden (`../pruefungen/pr-093.md`), nicht in Lean. Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Handbeweis, der sich über `../grosse-k-aus-m/` auf eine Rechnung stützt (Lemma 5 in `../stichproben/`, 1.415.075 Fälle). Kein Mathematiker hat geprüft.
**Die ganze Vermutung ist nicht bewiesen.** Alles hier gilt erst ab einer nicht bezifferten, riesigen Schranke K für k. Für ein festes k, etwa k = 4, folgt nichts. Die Beweise stützen sich auf Pull Request 91 (`stark-verschieden/BEWEIS.md`, behauptet, gegengelesen in `../pruefungen/pr-091.md`). Fällt dort eines von Lemma 1 bis 5, fällt der entsprechende Teil hier, für (β) in Satz C auch bei Lemma 6. Satz B braucht dort Lemma 1 und 4 (ii) nicht.

## 1. Aussagen

t = l(x,T), s = l(x,S), W = s − t, Σ_x z^tW = (1 − z)H(z) (Lemma H, `../sieben-bloecke/BEWEIS.md`). T *gewinnt* bei k heißt [z^k](1−z)H > 0. *Überschuss* e(T,S) = H'(1)/H(1) − (n−5)/3. b = Zahl der nicht regulären Blöcke (`../stichproben/BEWEIS.md`, 5), d = n/3 − k.
P\* und die Rückführung auf Blöcke mit ≤ 3 Blättern stehen in `../kleine-bloecke/BEWEIS.md`. Eine **Verkleinerung** (T',S') von (T,S) entsteht, wenn man jeden größten gemeinsamen Block mit mehr als 3 Blättern durch einen mit 1, 2 oder 3 Blättern ersetzt.

> **Satz A (ohne Glattheit).** Zu δ > 0 gibt es K: Ist e(T,S) ≥ δ und e(T',S') ≥ δ für alle Verkleinerungen, dann gewinnt T gegen S für alle k ≥ K, n ≥ 3k+3. Bei b ≤ n^{0,6} genügt e(T,S) ≥ δ.

> **Folgerung.** Gibt es δ > 0 und n₁ mit e(T,S) ≥ δ für alle Paare T ≠ S mit n ≥ n₁ Blättern, dann gilt die Vermutung für alle k ab einer Schranke K und alle Baumpaare.

In `../grosse-k-aus-m/BEWEIS.md`, Folgerung 5, brauchte man dafür zusätzlich die Glattheit (Λ). Von den zwei fehlenden Dingen in Abschnitt 8 dort bleibt also nur (S_δ), eine Ungleichung ohne k:
E[(t − E t)²·W] ≤ (17/18 − δ)·E W² (bis auf O(2^{−n})E W²).

> **Satz B (ohne jede Voraussetzung).** Zu c > 0 gibt es K, so dass T für alle k ≥ K und n ≥ 3k + c√k gegen **jedes** S ≠ T gewinnt. Also gibt es eine feste Zahl C, so dass T für **alle** k ≥ 1 und n ≥ 3k + C√k gegen jedes S ≠ T gewinnt.

Der zweite Satz folgt aus dem ersten mit c = 1 und der geprüften Schranke n ≥ 5k+3 für k < K (C = 2√K + 3). Unterhalb von K wiederholt er also nur 5k+3. „Ohne jede Voraussetzung“ heißt: ohne Voraussetzung an das Paar. Bekannt und geprüft war (3+ε)k für k ≥ K(ε) (Satz A in `../schranke-3k-eps/BEWEIS.md`).

**Satz C, getrennte Umbaustellen.** Ein *Bauplan mit Umbaustellen* (Größe ≤ G, Abstand ≥ D) besteht aus *Stellen* j = 1, …, r und gewöhnlichen Verzweigungen (Ecken vom Grad 3), verbunden durch *Ketten*: Wege, an denen mindestens D gemeinsame Blöcke hängen. Jede Stelle hat höchstens G *Beine*. Ein Bein ist ein gemeinsamer Block oder der Anfang einer Kette. Im Innern einer Stelle steht in T ein Baum T_j auf den Beinen, in S irgendein anderer Baum S_j ≠ T_j auf denselben Beinen. Ketten, Verzweigungen und Blöcke sind in T und S gleich.
T^{(j)} sei T, wenn man nur Stelle j umbaut. Das Paar (T, T^{(j)}) hat also höchstens G gemeinsame Blöcke.

> **Satz C.** Zu G und δ gibt es D und K: Hat (T,S) einen solchen Bauplan mit Abstand ≥ D, und ist e(T', T'^{(j)}) ≥ δ für alle Verkleinerungen und alle Stellen j, dann ist e(T,S) ≥ δ/2, und T gewinnt gegen S für alle k ≥ K, n ≥ 3k+3.

Die Voraussetzung an die einzelne Stelle ist in zwei Fällen schon da, man darf sie mischen:
- **(α)** Die Stelle hat höchstens **9 Beine**, sonst beliebig (Satz 3 in `../kleine-bloecke/BEWEIS.md`, behauptet, e ≥ 2/15 ab 9 Blättern).
- **(β)** Die Stelle ist groß und dicht umgebaut: In (T_j, S_j), jedes Bein mit mehr als 3 Blättern beliebig durch 1, 2 oder 3 Blätter ersetzt, liegen genügend viele Blätter, und die Überlappung ist q ≤ q₀ (Beweis von Satz 2 in Pull Request 91, dort e ≥ 1/2). Das ist eng: Zwei Blätter einer gemeinsamen Kirsche sind in beiden Bäumen nah, also dürfen nur etwa 1,5·q₀ aller Blätter in Beinen mit zwei oder mehr Blättern liegen, Ketten eingeschlossen. Fast alle Beine müssen einzelne Blätter sein (Hinweis des Prüfers).

> **Folgerung (ohne offene Voraussetzung).** Zu G gibt es D und K: T gewinnt für k ≥ K, n ≥ 3k+3 gegen jedes S, das aus T durch beliebig viele Umbaustellen der Art (α) oder (β) mit Größe ≤ G und Abstand ≥ D entsteht. Sind alle von der Art (α), sind D und K feste Zahlen.

**Das ist die Verbindung von Pull Request 88 und 91:** dort einzelne Nachbartausche mit Abstand, hier beliebige Umbauten auf bis zu 9 Beinen oder dicht umgebaute Teile, dazwischen gemeinsame Ketten. Der Preis: nur große k, D nicht beziffert (dort: alle k, Abstand 17).

**Nicht erfasst.** (1) e ≥ δ für allgemeine Paare, offen. (2) Stellen, die näher als D beieinander liegen oder deren Größe unbegrenzt wächst, außer das ganze Paar ist stark verschieden (Pull Request 91). (3) Stellen, zwischen denen keine Ketten liegen, sondern zum Beispiel ein unveränderter balancierter Teil des Baums, in dem überall Stellen sitzen (siehe `../versuche/ohne-glattheit.md`). (4) Alle k < K.

**Benutzt aus dem Repo:** `../grosse-k-aus-m/BEWEIS.md` Lemma 1, 2 (Aufteilung und Typen), 3 und Abschnitt 6; `../kleine-bloecke/BEWEIS.md` Satz 1 bis 3; Pull Request 91, Lemma 1, 2, 4, 5 und Abschnitt 4; `../stichproben/BEWEIS.md` (alles behauptet, bis auf Pull Request 91 gegengelesen); (3+ε)k, 4,25k+12 und 5k+3 (geprüft in Lean).
Landau-Ungleichung, Zwei-Konstanten-Satz, Cauchy, Burkholder sind Standard. Ob die Sätze anderswo stehen, wurde nicht gesucht.

**Aufbau.** Abschnitt 2 und 3: R = H/P_n ist auf der Skala 1/√b glatt, für alle Paare. Das gibt Satz A für b ≤ n^{0,6} (Abschnitt 4) und Satz B (Abschnitt 5). Abschnitt 6 zeigt, dass der Rest Y aus Pull Request 91 nur um b^{1−c} schwankt statt um n^{1−c}. Das gibt Satz A für b > n^{0,6}. Abschnitt 7 ist Satz C.

c, C, c₁, … sind feste positive Zahlen, von Zeile zu Zeile verschieden. Für n ≥ 4,25k+12 ist nichts zu zeigen, also ist immer 3k+3 ≤ n < 4,25k+12. I = [1/4, 1], J = [1/8, 1,1], λ(z) = (1+√(1+8z))/2, E_zf = Σ_x z^tf/P_n(z), R(z) = H/P_n = E_zW/(1−z).

## 2. E_zW auf der Skala 1/√b

Aus dem Beweis von Lemma 2 in `../grosse-k-aus-m/BEWEIS.md`: Die Blätter zerfallen in höchstens 2b *Teile* p (nicht reguläre Blöcke und Läufe regulärer Blöcke), jeder hat einen *Typ* κ_p aus höchstens 3⁹. W hängt nur von den Typen ab, und t = Σ_p K_p + e_T, wobei K_p (die Kosten K(∗,∗) bzw. die inneren Kosten) nur vom Teil p abhängt und e_T nur von den Typen. Ändert man einen Typ, ändern sich e_T und e_S um höchstens 2. Hat Teil p M_p Blätter, setze

    g_p(κ; z) = λ(z)^{−M_p}·Σ_{x auf p vom Typ κ} z^{K_p},    also  λ^{−n}Σ_x z^tW = Σ_κ W(κ)·z^{e_T(κ)}·Π_p g_p(κ_p; z).          (1)

Nach der Behauptung dort ist g_p in einer festen Umgebung U' von J analytisch und |g_p| ≤ C. Auf J ist g_p ≥ 0 und Σ_κ g_p(κ) = P_{M_p}/λ^{M_p} ≥ c.

> **Lemma 1.** Für ρ ∈ J und |θ| ≤ θ₁ (fest) ist |E_zW| ≤ Cb·(1 + Cθ²)^{2b}, z = ρe^{iθ}. Also |E_zW| ≤ Cb für |θ| ≤ 1/√b, θ klein.

*Beweis.* f(u) = g_p(ρe^u) ist analytisch, beschränkt, für reelle u reell und ≥ 0. Nach Landau ist |f'(0)| ≤ C√f(0). Taylor bei iθ: Re f(iθ) = f(0) + O(θ²), Im f(iθ) = θf'(0) + O(θ³). Also |f(iθ)|² ≤ f(0)² + Cθ²f(0) + Cθ⁴ ≤ (f(0) + C'θ²)², das heißt

    |g_p(κ; ρe^{iθ})| ≤ g_p(κ; ρ) + Cθ².                                                                                    (2)

Setze das in (1) ein (|W| ≤ 2b, |z^{e_T}| = ρ^{e_T}) und multipliziere aus. In einem Summanden sei A die Menge der Teile, für die Cθ² gewählt ist. Für ein p ∈ A ist ρ^{e_T} nach einem Wechsel von κ_p höchstens um den Faktor 64 anders, also ist die Summe über κ_p ohne Gewicht ≤ C mal die Summe mit Gewicht g_p(κ_p; ρ). Der Summand ist damit
≤ 2b(Cθ²)^{|A|}·Σ_κρ^{e_T}Πg_p(κ_p; ρ) = 2b(Cθ²)^{|A|}P_n(ρ)/λ(ρ)^n. Aufsummiert über A und mit |P_n(z)| ≥ c|λ(z)|^n, P_n(ρ) ≤ Cλ(ρ)^n folgt die Behauptung. ∎

> **Lemma 2.** 0 ≤ R(ρ) ≤ Cb für alle ρ ∈ J.

*Beweis.* Für |ρ − 1| ≥ ε₀ ist |R| ≤ 2b/ε₀. Sei |ρ − 1| ≤ ε₀, ε₀ fest und klein. Es ist E_1W = 0 und ρ·(d/dρ)E_ρW = Cov_ρ(W, t) = Cov_ρ(W, Z) mit Z = E_ρ[t | Typen], weil W nur von den Typen abhängt. Es genügt also Var_ρW ≤ Cb und Var_ρZ ≤ Cb.
Gegeben die Typen sind die Teile unabhängig, also Z = e_T + Σ_p ρg_p'(κ_p)/g_p(κ_p) + const. Nach Landau ist α_p := ρg_p'/g_p im Betrag ≤ C/√g_p(κ_p).

*Würfeln von oben.* 𝒯 mit zusammengezogenen Läufen hat höchstens 3b Knoten: gewöhnliche Knoten, Läufe, nicht reguläre Blöcke. Wie in Lemma 5 von Pull Request 91 würfelt man die Nachrichten von einer Wurzelkante nach unten. Bei einem Lauf mit gegebener Nachricht o nach oben würfelt man zusammen seinen Typ und die Nachricht m, die von unten in ihn hineingeht.
Λ_v sei die kleinste erwartete Zahl von Teilen unter v, deren Typ oder deren Nachricht nach oben sich unterscheidet, wenn v einmal a und einmal ∗ meldet, in der besten Kopplung von oben. Zwischen a und b ist es ≤ 2Λ_v.
Die Kopplung aus Lemma 5 dort gibt: Haben beide Kinder ≥ L₀ Blätter, ist Λ_v ≤ 0,68(Λ₁+Λ₂). Hat nur Kind 1 ≥ L₀, ist Λ_v ≤ 0,78Λ₁ + C, sonst Λ_v ≤ C. Ein Lauf ist eine Folge von solchen Schritten mit je einem Block als zweitem Kind. Der Unterschied überlebt jeden Schritt mit Wahrscheinlichkeit ≤ 0,78, und der Lauf selbst zählt einmal. Also Λ_Lauf ≤ 0,78Λ₁ + C.
In allen Fällen ist Λ_v² ≤ 0,93·Σ_{Kinder}Λ² + C, also ΣΛ_v² ≤ Cb.

*Varianz.* Var f ist die Summe der erwarteten bedingten Varianzen der Schritte. In einem Schritt bei v ändert sich der bedingte Mittelwert von W um ≤ C(1 + Λ₁ + Λ₂). Für Z ebenso, denn gegeben eine Nachricht o hat jeder Typ κ Wahrscheinlichkeit ≤ C·g_p(κ) (die Gewichte der Nachrichten sind normiert ≥ c oder identisch 0), also E[|α_p|² | o] ≤ Σ_κ C·g_p·(1/g_p) ≤ C und E[|α_p| | o] ≤ C.
Der gerade gewürfelte Typ trägt noch α_p selbst bei, im Quadratmittel ≤ C. Zusammen Var ≤ CΣ_v(1 + Λ_v²) ≤ Cb. ∎

> **Lemma 3 (Glattheit für alle Paare).** Sei D = C₁√b·ln(b+2), C₁ groß. Für ρ ∈ I ist |R(z)| ≤ C·R(ρ) in |z − ρ| ≤ 2/D, und für L(u) = log R(ρe^u) ist |L^{(j)}(u)| ≤ C_jD^j für |u| ≤ c/D, j = 1, …, 4.

*Beweis.* Sei r = c/√b. In |z − ρ| ≤ r ist |E_zW| ≤ Cb (Lemma 1). Wähle r₁ ∈ [r/2, r] mit ||1−ρ| − r₁| ≥ r/8. Auf |z−ρ| = r₁ ist |R| ≤ Cb/r, nach dem Maximumprinzip auch in |z−ρ| ≤ r/2, also |R| ≤ Cb^{3/2}. Auf dem reellen Durchmesser ist |R| ≤ Cb (Lemma 2).
Im oberen Halbkreis hat der Bogen von z aus harmonisches Maß ≤ C·|Im z|/r für |z−ρ| ≤ r/4. Zwei-Konstanten-Satz: |R(z)| ≤ Cb·(C√b)^{C|Im z|/r} ≤ C'b für |z−ρ| ≤ c·r/ln(b+2). Nach Lemma 1 in `../grosse-k-aus-m/BEWEIS.md` ist R(ρ) ≥ c₀b. Der Rest ist die Cauchy-Formel, wie dort vor (6). ∎

## 3. Was das bedeutet

(Λ) in `../grosse-k-aus-m/BEWEIS.md` verlangte |E_zW| ≤ Mb bis Abstand n^{−1/6+ε} von I. Lemma 3 gibt den Abstand 1/D. Benutzt wird (Λ) dort nur, um (6) mit D = n^{1/3−2ε} zu bekommen. Lemma 3 ersetzt (6) also vollständig, wenn D ≤ n^{1/3−2ε} ist.

## 4. Satz A für b ≤ n^{0,6}

Dann ist D ≤ Cn^{0,3}ln n ≤ n^{1/3−2ε} für ein festes ε > 0 und großes n. Abschnitt 6 in `../grosse-k-aus-m/BEWEIS.md` läuft wörtlich: D²/n → 0, D³/n → 0, D⁴n^{−3} = o(n^{−3/2}), Dn^{−1/2}ln n → 0. (S_δ) wird nur für das Paar selbst gebraucht. ∎

## 5. Satz B

Sei n < 4,25k+12 und d ≥ c''√n (das folgt aus n ≥ 3k + c√k). C darf jetzt von c'' abhängen.

**5.1 Fall b ≤ n/ln⁵n, beliebige Blockgrößen.** Dann ist D ≤ C√n·ln^{−3/2}n. Sei v₁(ρ) = ρλ'/λ, v₂ > 0 wie dort in Abschnitt 2, κ₀ = c''/2. y₁(ρ) := n·v₁(ρ) − k + ½ ist bei ρ = 1 gleich d + ½ > κ₀√n und bei ρ = 1/4 negativ. Wähle ρ ∈ I mit y₁(ρ) = κ₀√n, V = n·v₂(ρ). Dann ist

    (h_kρ^k − h_{k−1}ρ^{k−1})/H(ρ) = (1/2π)∫ [P_n(ρe^{iθ})/P_n(ρ)]·[R(ρe^{iθ})/R(ρ)]·e^{−ikθ}(1 − e^{iθ}) dθ.

Sei θ₀ = n^{−1/2}ln n. Es ist Dθ₀ → 0. Für |θ| ≤ θ₀ ist der zweite Bruch 1 + O(D|θ|), der erste exp(inv₁θ − Vθ²/2 + O(|θ| + n|θ|³)). Der Hauptterm ist

    (1/2π)∫(−iθ)e^{iy₁θ − Vθ²/2}dθ = (2π)^{−1/2}·y₁V^{−3/2}·e^{−y₁²/(2V)} ≥ c/n,

der Fehler ≤ C∫|θ|(D|θ| + n|θ|³ + |θ|)e^{−cnθ²}dθ ≤ C(D+1)n^{−3/2} = o(1/n). |θ| > θ₀ trägt nach Lemma 3 dort nur e^{−c ln²n} bei. Also h_kρ^k > h_{k−1}ρ^{k−1}, und wegen ρ ≤ 1 ist h_k > h_{k−1}. (S_δ) kommt nicht vor.

**5.2 Fall b ≥ n/ln⁵n.** Hier gelten 4.2 und 4.3 aus Pull Request 91, wenn man die Konstanten verfolgt.

*Wachstum in r.* In Lemma 2 dort ist für ganzes r ≥ 2 genauer M_r(v) ≤ β(d₂)M_r(1) + β(d₁)M_r(2) + 4Σ_{0<i<r} C(r,i)M_i(1)M_{r−i}(2). (Faktor 4: Das Ereignis „kommt zum anderen Kind durch“ hängt von der Nachricht dieses Kindes ab, sie legt nur fest, ob dort a∗ oder b∗ ankommt, und beide Wechsel haben dieselbe Verteilung.)
Induktion mit M_r ≤ (r!)²A^{r−1}L^{0,47r}: Die ersten Terme geben ≤ 0,79 davon, der letzte 4r!A^{r−2}Σ i!(r−i)!·L^{0,47r} ≤ C/(Ar) davon. Für großes A geht es auf. Also ‖Q_l‖_r ≤ Cr²n^{0,47}, und mit der Burkholder-Konstante ≤ Cr ist

    ‖X − A₁‖_r ≤ C·r³·n^{0,97}   für alle geraden r ≥ 2, mit C unabhängig von r.                                                (3)

*d ≥ C₂√n·ln^{5,5}n.* Wie 4.3 dort: Nach dem geprüften (3+ε)k darf ρ = z_k nahe 1 sein, E_ρW ≥ c₀b(1−ρ) ≥ c·d/ln⁵n, und Lemma 5 dort gibt E[W | t = k] ≥ c·d/ln⁵n − C√(n ln n) > 0 für großes C₂.

*c''√n ≤ d ≤ C₂√n·ln^{5,5}n.* Wie 4.2 dort. Es ist p_k ≥ e^{−C ln^{11}n}. Nimm für p' die gerade Zahl nächst ln^{12}n. Dann ist in (6) dort (√n·p_k)^{−1/p'} ≤ C, also ρ^{−k}(Eρ^{pt})^{1/p} ≤ C√n·p_k. Mit (3), θ₀ und |1−z| ≤ n^{−1/2}ln⁶n ist
|r_k| ≤ n^{−1/2}ln n · n^{−1/2}ln⁶n · Cp'³n^{0,97}·√n·p_k ≤ n^{0,47}ln^{50}n·p_k. Der Hauptterm ist A₁(p_k − p_{k−1}) ≥ c·b·(d/n)·p_k ≥ c√n·ln^{−5}n·p_k, und das ist größer. |θ| > θ₀ wie dort. ∎

## 6. Satz A für b > n^{0,6}

**Zurückführen.** Satz 1 in `../kleine-bloecke/BEWEIS.md` gilt für jeden Bauplan einzeln: Beim Verkleinern fällt ein Block von d ≥ 4 auf d−2 oder d−3. Es genügt also P\* für alle Verkleinerungen (T',S'). Der Bauplan und damit b bleiben gleich, n' ≤ n, also b > n'^{0,6}, und n' ≥ b ist groß. Ab jetzt schreibe wieder T, S, n: **alle Blöcke haben ≤ 3 Blätter, b > n^{0,6}, e ≥ δ.**

**Nur Randnähe.** Wie in Pull Request 91, Abschnitt 4 („Nur wenige a“), genügen a = 0 und a ≥ 1 mit σ = n+2a−3k−3 ∈ {0,1}. a = 0 ist für n ≥ 4,25k+12 geprüft und für d ≥ c''√n Satz B, mit jedem festen c'' > 0. Es bleiben a = 0 mit 1 ≤ d ≤ c''√n und a ≥ 1, σ ∈ {0,1}.

Benutzt werden U, X = UW, Y = UX, A₁ = E X ≥ c₀b, A₂ = E Y = A₁(13/9 − e) + winzig und Formel (2) aus Pull Request 91:
E[Wz^t] = A₁(1−z)φ + A₂(1−z)²φ + (1−z)²E[(Y−A₂)z^t], φ = P_n/2^n.

> **Lemma 4 (lokale Schwankung).** Haben alle Blöcke ≤ 3 Blätter, ist E|Y − A₂| ≤ C·b^{1−c₃} mit festem c₃ > 0.

*Beweis.* m_i^T, D_l, T_r, (1), Ī = I^T + I^S, I_ii = 1 wie in Pull Request 91. Für ein Blatt i im Lauf sei h_i der Abstand (in Blöcken) seines Blocks zum näheren Ende des Laufs, für nicht reguläre Blöcke h_i = 0. Setze η_i = (3/4)^{h_i}.

*(a) Einfluss.* Verschiedene Nachrichten am Ende eines Laufs überleben jeden Block mit Wahrscheinlichkeit ≤ 3/4 (a gegen b: über ∗ in zwei Schritten, Faktor 2). Also P(m_i^T ≠ m_i^S) ≤ Cη_i. Es ist X = Σξ_i, ξ_i = ½·1[x_i = m_i^T]x_i∫T_r(m_i^T − m_i^S)dr. Aus der Produktregel, E|D_jg| ≤ E|g| und E|D_jm_i| = I_ij folgt E|D_jξ_i| ≤ C·min(η_i, Ī_ij).
Y = ΣY_ij mit Y_ij = 1[x_j = m_j^T]x_j∫T_rD_jξ_i dr, und wegen |D_lD_jξ_i| ≤ A_j|D_lξ_i| ebenso

    E|Y_ij| ≤ C·min(η_i, Ī_ij),    E|D_lY_ij| ≤ C·min(η_i, Ī_jl) + C·min(η_i, Ī_il).                                           (4)

*(b) Zählung.* Zu festem q < 1 und w_i = q^{h_i} ist

    Σ_{i,j} w_i·(I_ij)^{0,95} ≤ C_q·b,   für I = I^T und I = I^S.                                                              (5)

Denn: Wurzle auf einer Kante, G_v = Σ_{j∈v}I(j→v)^{0,95}, F_v = Σ_{i∈v}w_iI(i→v)^{0,95} ≤ G_v. Paare mit tiefstem gemeinsamem Vorfahren v tragen F₁G₂ + G₁F₂ bei. Entlang eines Laufs, der unten mit F₀, G₀ beginnt, ist F ≤ 0,77F + Cw und G ≤ 0,77G + C je Block, weil ein Block ≤ 3 Blätter hat. Die Beiträge F·C + G·Cw summieren sich über den Lauf zu ≤ C_q(1 + G₀), denn Σw über einen Lauf ist ≤ C_q.
Es bleiben höchstens Cb Knoten außerhalb der Läufe, dort ist der Beitrag ≤ 2G₁G₂ ≤ G₁² + G₂², und G² ≤ 0,99·Σ_{Kinder}G² + C (Lemma 1 in Pull Request 91), auch über Läufe hinweg. Also ΣG² ≤ Cb.
Außerdem ist #{i : η_i ≥ ε} ≤ Cb(1 + ln(1/ε)), denn je Lauf und Abstand gibt es höchstens zwei Blöcke.

*(c) Ferne Paare,* I^T_ij und I^S_ij < b^{−κ₁}: min(η, Ī) ≤ η^{0,04}Ī^{0,96} ≤ (2b^{−κ₁})^{0,01}η^{0,04}Ī^{0,95}. Mit (4), (5) tragen sie im Mittel ≤ Cb^{1−0,01κ₁} bei.

*(d) Nahe Paare.* Jeder Index liegt in ≤ Cb^{2,41κ₁} davon. Zwischen i und j liegen in einem der Bäume ℓ ≤ κ₁ln b/ln(4/3) Knoten, also h_j ≤ h_i + ℓ und η_i ≤ b^{κ₁}η_j. Mit ζ_pl = min(η_p, Ī_pl) ist nach (4) E|D_lY_ij| ≤ Cb^{κ₁}(ζ_il + ζ_jl). Wie in Pull Request 91 ist die Varianz der Summe der nahen Paare

    ≤ C·b^{5,82κ₁}·Σ_{l,p'} ζ_p'l·#{p : ζ_pl ≥ ζ_p'l}.

Für ζ_p'l ≥ b^{−κ₂} ist die Anzahl ≤ Cb^{2,41κ₂} und Σζ ≤ Cb nach (5), zusammen Cb^{1+2,41κ₂}. Für ζ = ζ_p'l < b^{−κ₂} ist sie ≤ Cb(1 + ln(1/ζ)), und ζ(1+ln(1/ζ)) ≤ Cζ^{0,999} ≤ Cb^{−0,01κ₂}η^{0,039}Ī^{0,95}, zusammen Cb^{2−0,01κ₂}.
Mit κ₂ = 0,4 und κ₁ = 0,0002 ist die Varianz ≤ Cb^{1,998}. ∎

**a = 0, 1 ≤ d ≤ c''√n.** Wie 4.1 in Pull Request 91: Die ersten zwei Terme geben A₁p_k(27/2n)·[(d−1) + e + O((1+|e|)d²/n)]. Für d < 2 geht der Fehler relativ zu 1 + |e| gegen 0. Für d ≥ 2 ist er ≤ Cc''²|e| + Cc''d/√n. Ist c'' fest und klein, ist die Klammer also ≥ δ/2. Mit p_k ≥ cn^{−1/2} ist der Hauptterm ≥ cδ·b·n^{−3/2}.
Der dritte Term ist für |θ| ≤ θ₀ höchstens Cθ₀³b^{1−c₃} ≤ C·b^{1−c₃}n^{−3/2}ln³n, und b^{−c₃}ln³n → 0 wegen b > n^{0,6}. Für |θ| > θ₀ ist er ≤ n^Ce^{−c ln²n}.

**a ≥ 1, σ ∈ {0,1}.** Wie dort: Mit N' = n + 3a ist der Hauptterm ≥ cδ·b·N'^{−3/2}. Der dritte ist für a ≤ n wie eben o(b·n^{−3/2}), für a > n höchstens Cb^{1−c₃}∫θ²e^{−caθ²}dθ ≤ Cb^{1−c₃}a^{−3/2}. ∎ (Satz A)

## 7. Satz C

**Überschuss genügt.** Der Bauplan mit Umbaustellen geht beim Verkleinern in einen ebensolchen über (Größe ≤ G, Abstand ≥ D, dieselben Stellen). Ist also e(T',S') ≥ δ/2 für alle Verkleinerungen gezeigt, folgt e(T,S) ≥ δ/2 nach Satz 2 in `../kleine-bloecke/BEWEIS.md` (gewichtetes Mittel), und Satz A mit δ/2 gibt den Rest.
Seien also **alle größten gemeinsamen Blöcke ≤ 3 Blätter groß** und r ≥ 2 (r = 1 ist die Voraussetzung). C_G hängt nur von G ab, D ist groß gegen G.

**Umformung.** Sei τ = t − E t. Nach (7) in Pull Request 91 ist e(T,S) = 17/18 − E[τ²W]/E W² + O(2^{−n}). Sei V_j = l(T^{(j)}) − t. Voraussetzung: E[τ²V_j] ≤ (17/18 − δ + O(2^{−n}))·E V_j². Es genügt zu zeigen, mit ε(D) → 0 für D → ∞ bei festem G:

    (i) E V_j² ≥ c_G > 0,   (ii) |E W² − Σ_jE V_j²| ≤ ε(D)·r,   (iii) |E[τ²W] − Σ_jE[τ²V_j]| ≤ ε(D)·r.                              (6)

Dann ist E[τ²W] ≤ (17/18 − δ)·E W² + C·ε(D)·r und E W² ≥ (c_G − ε(D))·r, also e(T,S) ≥ δ − C_Gε(D) ≥ δ/2 für großes D.

**Zerlegung.** Baue die Stellen nacheinander um: S^{(0)} = T, …, S^{(r)} = S, W = ΣW_j, W_j = l(S^{(j)}) − l(S^{(j−1)}). Die Nachrichten, die in die Beine von Stelle j hineingehen, hängen nicht vom Innern von j ab. Also ist W_j = w_j(Beinnachrichten in S^{(j−1)}) und V_j = w_j(Beinnachrichten in T) mit derselben Funktion w_j(μ) = l(S_j; μ) − l(T_j; μ), |w_j| ≤ G.
Setze g_j = W_j − V_j. V_j, W_j, g_j haben Mittel 0 (die Länge ist in allen Bäumen gleich verteilt).

*(i)* Wegen T_j ≠ S_j gibt es Beinnachrichten aus {a, b} mit w_j ≠ 0 (ein Baum ist durch die Färbungen seiner Blätter mit einer Änderung bestimmt). Jede Nachricht aus {a, b} hat an jedem Bein Wahrscheinlichkeit ≥ 1/4, also E V_j² ≥ 4^{−G}.

*Einflüsse.* h(i,j) sei die Zahl der Kettenblöcke zwischen Blatt i und Stelle j, sie ist in allen S^{(m)} gleich. E|D_iV_j| und E|D_iW_j| sind ≤ C_G(3/4)^{h(i,j)}, weil i dafür pivotal für eine Beinnachricht sein muss. g_j ≠ 0 verlangt, dass eine Nachricht sich nach einer ganzen Kette noch unterscheidet, also E|g_j| ≤ C_G(3/4)^D. Zusammen

    E|D_ig_j| ≤ u(h(i,j)),   u(h) = C_G·min((3/4)^h, (3/4)^D).                                                                  (7)

*Zählung.* Geht man von einer Stelle oder einem Blatt aus h Kettenblöcke weit, kommt man an höchstens h/D weiteren Stellen oder Verzweigungen vorbei. Also gibt es zu j höchstens C_Gq^h Blätter mit h(i,j) = h, zu i höchstens C_Gq^h Stellen mit h(i,j) = h und zu i höchstens C_Gq^h Blätter im Abstand h, mit **q = G^{1/D}**. Für großes D ist q so nah an 1 wie man will.

*(ii)* E W² = ΣE V_j² + Σ_{j≠l}E V_jV_l + 2Σ_{j,l}E V_jg_l + Σ_{j,l}E g_jg_l. Nach (1) in Pull Request 91 ist |E fg| ≤ C_GΣ_i min(E|D_if|, E|D_ig|). Für j ≠ l ist h(i,j) + h(i,l) ≥ D − 1. Alle drei Doppelsummen über j ≠ l sind damit

    ≤ C_G·Σ_j Σ_i Σ_{l: h(i,l) ≥ max(h(i,j), D/2 − 1)} (3/4)^{h(i,l)} ≤ C_G·r·Σ_h q^h·Σ_{h' ≥ max(h, D/2−1)} q^{h'}(3/4)^{h'} ≤ C_G·r·D·0,8^{D/2}.

(Die Rollen von j und l sind vertauschbar.) Für j = l ist |E V_jg_j| + E g_j² ≤ C_G(3/4)^D.

*(iii)* Zu schätzen ist E[τ²g] für g = g_j. Es ist D_i(τ²) = −m_i^T·A_iτ. Zweimal (1) aus Pull Request 91, erst für g und τ², dann für T_rD_ig·m_i^T und A_iτ (Mittel 0, |D_lA_iτ| ≤ ½), gibt mit der Produktregel

    |E[τ²g]| ≤ C_G·Σ_{i,l} [ min(E|D_ig|, E|D_lg|) + min(E|D_ig|, I^T_il) ].

Schreibe h_i = h(i,j). Die erste Summe ist ≤ 2Σ_iu(h_i)·#{l : h_l ≤ h_i} ≤ C_GΣ_h(h+1)q^{2h}u(h) ≤ C_GD²(3/4)^D (es ist q^D = G). In der zweiten ist I^T_il ≤ (3/4)^{Abstand}, also Σ_l min(u, I^T_il) ≤ C_Gu^{0,9}, und Σ_iu(h_i)^{0,9} ≤ C_GΣ_hq^hu(h)^{0,9} ≤ C_GD·(3/4)^{0,9D}. Beides geht mit D gegen 0. ∎

**Zu (α) und (β).** (α): (T',T'^{(j)}) hat höchstens 9 gemeinsame Blöcke und n' ≥ 9 Blätter (für r ≥ 2 wegen der Kette, für r = 1 und großes k greift Satz 3 dort direkt), also e ≥ 2/15. (β): e(T',T'^{(j)}) ist nach Satz 2 in `../kleine-bloecke/BEWEIS.md` ein gewichtetes Mittel von Werten, bei denen auch jedes Bein, das eine Kette ist, nur 1 bis 3 Blätter hat. Diese sind nach Pull Request 91, Abschnitt 5 (a) bis (c), ≥ 1/2. ∎

## 8. Rechenprobe

Hinweis, kein Beleg. `chains.py` (6 s, exakte Polynome, Ausgabe in `ergebnisse/chains.txt`) rechnet Raupen mit vielen getrennten Umbaustellen. Die Auszählung ist an 12 kleinen Paaren gegen alle 2^n Merkmale geprüft, vom selben Programmierer.

- **Satz C direkt:** sechs gleiche Stellen im Abstand D, e(T,S) gegen das gewichtete Mittel der e(T,T^{(j)}), und E W² / ΣE V_j²:

| Stelle | D = 0 | D = 2 | D = 4 | D = 12 | Mittel einzeln (D = 12) | E W²/ΣE V_j² bei D = 0, 4, 12 |
|---|---|---|---|---|---|---|
| Nachbartausch | 1,032 | 1,081 | 1,104 | 1,1171 | 1,1172 | 0,79 / 0,987 / 0,9999 |
| fünf Blätter gemischt | 0,988 | 1,014 | 1,030 | 1,0400 | 1,0401 | 0,79 / 0,988 / 1,0000 |
| sechs Blätter gemischt | 0,938 | 0,946 | 0,956 | 0,9629 | 0,9629 | 0,87 / 0,992 / 1,0000 |

  Die Abweichung fällt exponentiell in D. Auch dicht an dicht (D = 0) war e(T,S) in diesen Beispielen nur um höchstens 0,1 kleiner.
- **Mischung:** 40 Zufallspaare aus Tauschen und dicht umgebauten Fünferstellen, Blöcke mit 1 bis 3 Blättern. T gewann bei allen k mit n ≥ 3k+3, kleinster Überschuss 0,716.
- **Lemma 1 bis 3:** Bis 20 Stellen (n = 171) liegt R(ρ)/(Zahl der bewegten Blöcke) auf [0,4, 1] zwischen 0,027 und 0,066, unabhängig von der Zahl der Stellen. |R| wächst für |θ| ≤ (diese Zahl)^{−1/2} höchstens um den Faktor 1,044.
- **Nicht nachgerechnet:** Lemma 4, Abschnitt 5.2 und alle Grenzübergänge.

```
cd ohne-glattheit && python3 chains.py      # braucht numpy
```

## 9. Was ein Prüfer besonders ansehen sollte

1. **Lemma 1:** (2) und das Ausmultiplizieren. Hängt e_T wirklich nur um ≤ 2 vom Typ eines Teils ab, auch bei Läufen? Das ist der neue Kern gegenüber `../grosse-k-aus-m/BEWEIS.md`.
2. **Lemma 2:** die Rekursion für Λ über Läufe hinweg, und dass α_p trotz kleiner g_p im Quadratmittel beschränkt ist.
3. **Lemma 4:** (4), die Zählung (5) und h_j ≤ h_i + ℓ für nahe Paare.
4. **Abschnitt 5.2:** wachsen alle Konstanten in r nur polynomial?
5. **Abschnitt 6, Zurückführen:** Es werden nur Verkleinerungen gebraucht, b bleibt gleich.
6. **Abschnitt 7:** die Zählung mit q = G^{1/D}. Sie ist der Grund, warum Ketten zwischen den Stellen verlangt werden.
7. Satz B hängt nicht von (S_δ) ab. Weil er ohne Voraussetzung ist, lohnt er eine eigene Prüfung zuerst (Abschnitt 2 und 5).

## 10. Wie es weitergehen könnte

Für große k hängt nach Satz A die ganze Vermutung nur noch an e ≥ δ. Offen ist das für Paare, deren Umbauten sich gegenseitig beeinflussen, ohne dass das ganze Paar stark verschieden ist. Eine Zerlegung wie (6) mit Fehler ≤ (Bruchteil von δ)·E W² statt ε·r würde genügen, bräuchte aber eine Kontrolle der Kreuzterme bei kleinem Abstand.
