# Vom Schwerpunkt von H zur Vermutung für große k

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **Status: behauptet.** Von einer frischen Sitzung auf Papier und Rechnung geprüft, keine Lücke gefunden (`../pruefungen/pr-067.md`), nicht in Lean. Die ganze Vermutung folgt hieraus nicht, auch nicht für große k. Dazu fehlen zwei Dinge, siehe Abschnitt 8.

## 1. Aussagen

T, S sind binäre Bäume auf denselben n Blättern, S ≠ T, t(x) = l(x,T), s(x) = l(x,S), W = s − t. T *gewinnt* gegen S bei k heißt Σ_{t(x)=k} W(x) > 0.
H ist das Polynom aus Lemma H (`../sieben-bloecke/BEWEIS.md`, Abschnitt 4): Σ_x z^t W = (1 − z)·H(z), Koeffizienten h_j ≥ 0. T gewinnt genau dann bei k, wenn h_k > h_{k−1}.
**b = b(T,S) ≥ 1** ist die Zahl der nicht regulären Blöcke (`../stichproben/BEWEIS.md`, Abschnitt 5), also ein Maß dafür, an wie vielen Stellen sich T und S unterscheiden. Es ist |W| ≤ 2b (dort Lemma 2).
P_n(z) = Σ_x z^t = X_n + X_{n+1} ist für alle Bäume gleich. Für komplexes z mit P_n(z) ≠ 0 sei E_z W = Σ_x z^t W / P_n(z). I = [1/4, 1].

**Zwei Voraussetzungen an ein Paar (T,S):**

- **(S_δ), Schwerpunkt:** H'(1)/H(1) − (n−5)/3 ≥ δ.
- **(Λ_{ε,M}), Glattheit:** |E_z W| ≤ M·b für alle komplexen z mit Abstand ≤ n^{−1/6+ε} von I, n so groß, dass dort P_n(z) ≠ 0 ist (n^{−1/6+ε} < 3/8 genügt). (Für reelle z gilt das immer mit M = 2.)

> **Satz 1.** Zu δ, ε, M > 0 gibt es ein K, so dass für alle k ≥ K, n ≥ 3k+3 und alle Paare T ≠ S mit (S_δ) und (Λ_{ε,M}) gilt: T gewinnt gegen S bei k.

> **Satz 2 (ohne Voraussetzung).** Es gibt feste Zahlen c, C > 0, so dass |E_z W| ≤ C·b für alle Paare und alle z mit Abstand ≤ c/b von I. Also gilt (Λ_{ε,C}) für alle Paare mit b ≤ c·n^{1/6−ε}.

> **Folgerung 3 (wenige Unterschiede, mit Schwerpunkt).** Zu δ > 0 gibt es K, so dass T für k ≥ K, n ≥ 3k+3 gegen jedes S ≠ T mit b ≤ n^{1/7} gewinnt, für das (S_δ) gilt.

> **Folgerung 4 (wenige Unterschiede, ohne Voraussetzung).** Es gibt K und C, so dass T für k ≥ K gegen jedes S ≠ T mit b ≤ n^{1/7} und n ≥ 3k + C·b² gewinnt. Für beschränktes b fehlt zum Rand 3k+3 also nur eine Konstante.

> **Folgerung 5 (bedingt, ganze Aussage).** Gelten (S_δ) mit einem festen δ > 0 und (Λ_{ε,M}) mit festen ε, M für alle Paare mit genügend vielen Blättern, dann gilt die Vermutung für alle k ab einer Schranke K und alle Baumpaare.

**Was von wo kommt.** (S_δ) geht nur an einer Stelle ein: in Abschnitt 6 beim Startwert y(1) ≥ δ. Alles andere ist ohne (S_δ) hergeleitet. (S_δ) ist eine Vermutung. Die frühere Fassung M\* aus `../versuche/rand-3k3.md` ist nach Pull Request 65
widerlegt (dort gerechnet, von mir nicht nachgezählt), hier wird sie nicht benutzt. K, c, C sind nicht beziffert, K ist nach dem Prüfurteil auf diesem Weg riesig (grob eine Million Dezimalstellen).
**Benutzt aus dem Repo:** Lemma H und gleiche Verteilung von t und s, Lemma 2 bis 6 und das Argument von Lemma 7 und 8 aus `../stichproben/BEWEIS.md` (Papierbeweis, gegengelesen, nicht in Lean; Lemma 5 ist eine Rechnung über 1.415.075 Fälle, alles außer Satz 2 ist also rechnergestützt), sowie die geprüfte Schranke n ≥ 4,25k + 12 (`../schranke-4-25k/BEWEIS.md`).
Für n ≥ 4,25k+12 ist also nichts zu zeigen, und **ab jetzt ist 3k + 3 ≤ n < 4,25k + 12**. c, C, c₀, … sind feste positive Zahlen, von Zeile zu Zeile verschieden, unabhängig von T, S, n, b.

**Idee.** h_k − h_{k−1} ist ein Fourier-Integral über H auf dem Kreis |z| = ρ. Schreibt man H = P_n·R, ist P_n fast eine n-te Potenz und gibt eine Glockenkurve, deren Breite und Schiefe nicht von den Bäumen abhängen. Ist R nahe ρ glatt genug, verschiebt R nur den Schwerpunkt.
Das Vorzeichen von h_k − h_{k−1} liest man dann am Schwerpunkt ab.

## 2. P_n und R

Sei λ(z) = (1+√(1+8z))/2, μ = 1 − λ, also λ² = λ + 2z. Aus X_1 = 1, Y_1 = 0, X_{m+1} = X_m + Y_m, Y_{m+1} = 2zX_m folgt X_m = (λ^m − μ^m)/(λ − μ) und

    P_n = ((1+λ)λ^n − (1+μ)μ^n)/(λ−μ).                                                             (1)

Sei J = [1/8, 1,1]. Auf J ist −λ < μ < 0, |μ/λ| ≤ q < 1 und |1+μ| ≤ |1+λ|. In einer festen komplexen Umgebung U von J sind deshalb λ, μ analytisch, |μ/λ| ≤ q' < 1, und c|λ|^n ≤ |P_n| ≤ C|λ|^n. Also ist

    R(z) := H(z)/P_n(z) = E_z W/(1 − z)                                                            (2)

in U analytisch (die Singularität bei 1 hebt sich, weil H ein Polynom ist).

**Kumulanten von λ.** Mit z = ρe^u seien v_1, v_2, v_3 die Ableitungen von log λ(ρe^u) nach u bei u = 0. Bei ρ = 1 ist v_1 = 1/3, v_2 = 2/27, v_3 = −2/81, also **v_3/(2v_2) = −1/6**. Auf I ist v_2 = ρ(d/dρ)(ρλ'/λ) > 0:
mit w = √(1+8ρ) ist ρλ'/λ = 4ρ/(w(1+w)) = (w−1)/(2w) = 1/2 − 1/(2w), und das wächst in ρ. Bei ρ = 1/4 ist v_1 = 1/2 − 1/(2√3) < 0,2114.

## 3. Untere Schranke für R auf I

> **Lemma 1.** R(ρ) ≥ c₀·b für alle ρ ∈ I und alle Paare T ≠ S.

**Beweis.** Sei zuerst ρ < 1. Mit den Gewichten ρ^t/P_n(ρ) ist E_ρ ρ^{W/2} = Σ_x ρ^{(s+t)/2}/P_n(ρ) = B(T,S). Der Beweis von Lemma 7 der Stichproben gibt mit p ≥ max(1, c₁b) ≥ cb disjunkten Prüfstellen (Lemma 6 dort)

    B ≤ (1 − (ρ/4)^G·(1 − β(ρ)))^p,   β(ρ) = (1+√ρ)/√(2(1+ρ)).

Dort steht z statt ρ, benutzt wird nur 0 < z < 1. Es ist β² = 1 − (1−√ρ)²/(2(1+ρ)), also 1 − β ≥ c(1−ρ)². Damit ist B ≤ exp(−c·b·(1−ρ)²). Nach Jensen ist ρ^{E_ρW/2} ≤ B, also E_ρ W ≥ 2c·b(1−ρ)²/ln(1/ρ) ≥ c₀·b(1−ρ), weil ln(1/ρ) ≤ C(1−ρ) auf I.
Mit (2) ist R(ρ) ≥ c₀b. Für ρ = 1 folgt es durch Grenzübergang, denn R ist stetig. ∎

## 4. Beweis von Satz 2: E_z W für komplexe z

> **Lemma 2.** Es gibt eine feste Umgebung U' ⊂ U von J und ein C mit |E_z W| ≤ e^{Cb} für alle z ∈ U' und alle Paare.

**Aufteilung.** Fasse aufeinanderfolgende reguläre Blöcke zu Läufen zusammen (höchstens b Läufe, Beweis von Lemma 2 der Stichproben). In 𝒯 und in 𝒮 ist jeder Lauf dieselbe Kette: Blöcke B_1, …, B_ℓ hängen in dieser Reihenfolge an einem Weg. Alle anderen inneren Knoten tragen keinen Lauf-Block, davon gibt es b − 2.

**Kosten eines Laufs.** K(p,q) sei die Zahl der Änderungen im Lauf (samt denen in seinen Blöcken), wenn am linken Ende die Nachricht p und am rechten die Nachricht q ankommt, p, q ∈ {a, b, ∗}. Läuft man mit Startnachricht p von links nach rechts, bekommt man eine Endnachricht m_p und Kosten c_p, und
K(p,q) = c_p + [{m_p, q} = {a, b}]. Aus q ↦ K(p,q) liest man c_p = K(p,∗) und m_p ab, und in der Gegenrichtung genauso, weil K die Kosten eines Baums sind und nicht von der Wurzel abhängen. Der **Typ** des Laufs sei die Funktion K − K(∗,∗). Sie hat Werte in {0,1,2}, es gibt also höchstens 3⁹ Typen.
Der Typ eines nicht regulären Blocks sei seine Nachricht. Wertet man 𝒯 von einem nicht regulären Block aus, sieht man:

    t = Σ_{Läufe} K(∗,∗) + Σ_{Blöcke} (innere Kosten) + e_T,   0 ≤ e_T ≤ Cb,

wobei e_T nur von den Typen der höchstens 2b Teile abhängt. Dasselbe gilt für s mit e_S und **denselben** Typen. Also hängt auch W nur von den Typen ab.

**Behauptung.** Für einen Lauf mit zusammen M Blättern und jeden Typ τ ist |Σ_{x vom Typ τ} z^{K(∗,∗)}| ≤ C|λ(z)|^M auf U'.

Daraus folgt Lemma 2: Ein Block mit m Blättern hat Gewicht X_m oder Y_m, beides ≤ C|λ|^m im Betrag. Σ_x z^tW ist eine Summe über höchstens C^b Typwahlen, jede mit Betrag ≤ 2b·|z|^{e_T}·C^{2b}|λ|^n, und |P_n| ≥ c|λ|^n.

**Beweis der Behauptung.** Block i mit m_i Blättern schickt die Nachricht r_i mit Gewicht ω_i(a) = ω_i(b) = X_{m_i}, ω_i(∗) = Y_{m_i}. Von m kommt man mit r nach join(m,r), Kosten 1, wenn {m,r} = {a,b}.

*(a) Gemeinsamer Eigenvektor.* Sei v = (v_a, v_b, v_∗) = (1, 1, λ−1). Für jede Blockgröße m ist

    Σ_{(m',r): join(m',r) = m''} v_{m'}·z^{[{m',r}={a,b}]}·ω(r) = λ^m·v_{m''}.                     (3)

Denn hängt man an einen gewurzelten Teilbaum mit N Blättern den Block an, wird (X_N, X_N, Y_N) zu (X_{N+m}, X_{N+m}, Y_{N+m}), und (X_N, X_N, Y_N)(λ−μ)/λ^N → (1, 1, λ−1) für N → ∞.

*(b) Gleiche Paare.* Teile die Blöcke in Paare (1,2), (3,4), … Ein Paar heißt *gleich*, wenn r_{2i−1} = r_{2i} ∈ {a,b}. Danach ist die Nachricht r_{2i}, egal mit welchem p man gestartet ist.

*(c) Reelles ρ ∈ J.* Lies die Kette rückwärts. Nach (3) sind v_{m'}·ρ^{[·]}·ω(r)/(λ^m v_{m''}) Übergangswahrscheinlichkeiten von m'' nach (m', r). Weil X_m/λ^m ≥ c für alle m gilt, enthalten je zwei benachbarte Paare, gegeben alles rechts davon, mit Wahrscheinlichkeit ≥ η > 0 ein gleiches Paar: Ist m'' = a, nimm r = r' = a mit
Vorgänger a, ebenso für b. Ist m'' = ∗, gehe zuerst mit r = b nach a, dann mit r = a nach a, dann kommt das Paar davor wie eben. Also ist die Summe von ρ^{c_∗}Πω_i über alle Belegungen der ersten 2i Blöcke ohne gleiches Paar höchstens Cκ^i·λ^{m_1+…+m_{2i}} mit festem κ < 1.

*(d) Komplexes z.* Mit ν = μ/λ ist X_m/λ^m = (1−ν^m)/(λ−μ) und Y_m/λ^m = (2z/λ)·X_{m−1}/λ^{m−1} für m ≥ 2, Y_1 = 0. Diese Zahlen hängen gleichmäßig in m stetig von z ab und sind reell ≥ c oder identisch 0. Zu jedem ε' > 0 gibt es also einen Radius, so dass für |z−ρ| unter diesem Radius jedes |ω_i(r)(z)|/|λ(z)|^{m_i} höchstens das
(1+ε')-Fache des Werts bei ρ ist, ebenso |z| ≤ (1+ε')ρ. Je Block verliert man höchstens (1+ε')². Für kleines ε' bleibt (c) mit Beträgen richtig, mit κ' < 1 statt κ.

*(e) Zusammensetzen.* Belegungen ohne gleiches Paar tragen nach (d) höchstens C|λ|^M bei. Sonst sei i das erste gleiche Paar und m = r_{2i} ∈ {a,b}. Dann ist K(p,q) = c_p(Anfang bis 2i) + K_Rest(m,q). Der Typ hängt nur vom Anfang und von der Endnachricht m_end ab. Bei festem Anfang wird über den Rest mit M' Blättern ganz summiert.
Diese Summen u_a, u_b, u_∗ (nach m_end, Start mit Nachricht a) sind exakt

    u_a + u_b = X_{M'+1},   u_∗ = Y_{M'+1}/2,   u_a − u_b = Π_j X_{m_j+1}   (über die Blöcke des Rests).      (4)

Begründung: Die Summe der Starts mit a und mit b ist der Start (1,1,0) = (X_1, X_1, Y_1), also ein einzelnes Blatt, und a ↔ b ist eine Symmetrie. Für die Differenz trägt r = b von a aus und r = a von b aus nach ∗ bei, von ∗ kommt nach a und b gleich viel, also wird u_a − u_b mit X_m + Y_m = X_{m+1} multipliziert.
Die ersten beiden sind ≤ C|λ|^{M'}. Für reelles ρ ∈ J ist X_{m+1}/λ^m = (λ + |μ|ν^m)/(λ+|μ|) positiv und ≤ (λ + |μ|q²)/(λ+|μ|) ≤ 1 − c, nahe J also höchstens 1 im Betrag. Damit ist auch das Produkt ≤ |λ|^{M'}. Summiert über den Anfang gibt (d) für jedes i höchstens Cκ'^i|λ|^M, zusammen C|λ|^M. ∎

**Schluss von Satz 2.** Auf J ist |E_ρW| ≤ 2b, denn dort sind die Gewichte positiv. Sei ρ₀ ∈ I und D eine Kreisscheibe um ρ₀ mit festem Radius r₀, in U' und mit reellem Durchmesser in J. log|E_zW| ist subharmonisch, auf dem Durchmesser ≤ log(2b) und in D ≤ Cb. In jeder Halbscheibe ist das harmonische Maß des Bogens
in Abstand d vom Durchmesser höchstens C·d/r₀, sofern |z−ρ₀| ≤ r₀/2. Also ist log|E_zW| ≤ log(2b) + C·b·d ≤ log(2b) + C für d ≤ c/b. ∎

## 5. Großes θ

> **Lemma 3.** Für ρ ∈ I, |θ| ≤ π und alle Paare T ≠ S ist |H(ρe^{iθ})| ≤ C·H(ρ)·(e^{−cnθ²} + e^{−cn}).

**Beweis.** Sei G_w(z) = (z^w − 1 − w(z−1))/(z−1)². Das ist Σ_{i=0}^{w−2}(w−1−i)z^i für w ≥ 2, 0 für w ∈ {0,1} und Σ_{i=0}^{|w|−1}(i+1)z^{w+i} für w < 0. Alle Koeffizienten sind ≥ 0. Weil t und s gleich verteilt sind, ist Σ_x z^t(z^W − 1) = 0, also

    H(z) = Σ_x z^t·W/(1−z) = Σ_x z^{t(x)}·G_{W(x)}(z).                                             (5)

*Stellen.* Nach dem Beweis von Lemma 8 der Stichproben gibt es ≥ cn Blätter j mit paarweise disjunkten Mengen {j} ∪ N_j, |N_j| ≤ 60Q, so dass gilt: Hat N_j ganz Farbe a, erhöht das Umfärben von j von a nach b sowohl t als auch s um 1, egal was sonst ist. A(x) sei die Menge dieser j, deren N_j ganz Farbe a hat.

*Bahnen.* Färbt man die j ∈ A(x) beliebig um, ändern sich A und W nicht, und t wird t₀ + (Zahl der b). Die Summe von z^tG_W über die Bahn ist z^{t₀}G_W(z)(1+z)^{|A|}. Mit |1+ρe^{iθ}| ≤ (1+ρ)e^{−cθ²} und den nichtnegativen Koeffizienten folgt

    |H(ρe^{iθ})| ≤ Σ_x ρ^tG_W(ρ)·e^{−c|A(x)|θ²}.

*|A| ist fast immer groß.* Sei ν(x) = ρ^t(1 + G_W(ρ)). Ändert man ein Blatt, ändern sich t um ≤ 1 und W um ≤ 2, und 1 + G_w(ρ) ändert sich höchstens um einen festen Faktor (für w ≥ 0 ist G_{w+1}(ρ) − G_w(ρ) = Σ_{i<w} ρ^i ≤ 1 + G_w(ρ), also höchstens Faktor 2 je Schritt, für w < 0 ist G_{w−1}(ρ) ≤ C·G_w(ρ) wegen ρ ≥ 1/4). Also ist, gegeben alles außerhalb von N_j,
j ∈ A mit ν-Wahrscheinlichkeit ≥ c. Die N_j sind disjunkt, damit ist |A| ≥ c'n bis auf ν-Masse ≤ e^{−c'n}·ν(alle). Und ν(alle) = P_n(ρ) + H(ρ) ≤ C·H(ρ) nach Lemma 1. ∎

## 6. Beweis von Satz 1

Fest seien δ ≤ 1, ε ≤ 1/12, M. O(·) hängt nur davon ab. Sei r = n^{−1/6+ε} und ρ ∈ I.

**Schranke für R.** Wähle einen Radius r_1 ∈ [r/2, r] mit | |1−ρ| − r_1 | ≥ r/8. Auf |z−ρ| = r_1 ist dann |1−z| ≥ r/8, also |R| ≤ 8Mb/r nach (2) und (Λ), und nach dem Maximumprinzip auch in |z−ρ| ≤ r/2. Mit Lemma 1 ist |R(z)| ≤ (C/r)·R(ρ) dort. Nach Cauchy ist |R'| ≤ (C/r²)R(ρ) in |z−ρ| ≤ r/4, also |R(z)/R(ρ) − 1| ≤ 1/2 für |z − ρ| ≤ c·r².
Für L(u) = log R(ρe^u) folgt mit **D := n^{1/3−2ε}**

    |L^{(j)}(u)| ≤ C_j·D^j   für |u| ≤ c/D, j = 1, 2, 3, 4.                                         (6)

**Kumulanten von H.** Sei Φ(u) = log H(ρe^u), m = Φ'(0) = ρH'(ρ)/H(ρ), V = Φ''(0), κ = Φ'''(0). Nach (1) ist log P_n(ρe^u) = n·log λ + (analytisch und beschränkt), also mit (6)

    m = n·v_1 + O(D),   V = n·v_2·(1 + O(D²/n)),   κ = n·v_3 + O(D³),   |Φ''''(u)| ≤ C(n + D⁴) für |u| ≤ c/D.      (7)

Es ist D² ≤ n^{2/3}, D³ ≤ n^{1−6ε}, D⁴ ≤ n^{4/3}.

**Lokale Formel.** Sei y₀ = m − k + 1/2 und |y₀| ≤ 2. Dann ist

    (h_kρ^k − h_{k−1}ρ^{k−1})/H(ρ) = (2π)^{−1/2}·V^{−3/2}·( y₀ − v_3/(2v_2) + o(1) ),               (8)

gleichmäßig in ρ ∈ I und in den Paaren.

*Beweis.* Die linke Seite ist (1/2π)∫_{−π}^{π} φ(θ)e^{−ikθ}(1 − e^{iθ})dθ mit φ(θ) = H(ρe^{iθ})/H(ρ). Sei θ₀ = n^{−1/2}ln n. Der Teil |θ| > θ₀ ist nach Lemma 3 höchstens C(e^{−c ln²n} + e^{−cn}) = o(n^{−2}). Für |θ| ≤ θ₀ ≪ 1/D ist
φ(θ) = exp(imθ − Vθ²/2 − iκθ³/6 + O((n + D⁴)θ⁴)), und e^{−ikθ}(1 − e^{iθ}) = e^{−i(k−1/2)θ}·(−2i·sin(θ/2)) = e^{−i(k−1/2)θ}·(−iθ + O(θ³)). Der Integrand ist also

    e^{−Vθ²/2}·(−iθ + O(|θ|³))·(1 + iy₀θ − iκθ³/6 + O(θ² + n²θ⁶ + (n+D⁴)θ⁴)).

(Alle Terme im Exponenten außer Vθ²/2 sind auf |θ| ≤ θ₀ klein: nθ₀³ → 0 und D⁴θ₀⁴ ≤ n^{−2/3}ln⁴n.) Der Term −iθ allein ist ungerade und fällt weg. Es bleibt ∫(y₀θ² − κθ⁴/6)e^{−Vθ²/2}dθ = √(2π)·V^{−3/2}(y₀ − κ/(2V)), die Schwänze ab θ₀ sind winzig. Die Fehler sind, weil V von der Ordnung n ist: |θ|³ gibt n^{−2}, |θ|·n²θ⁶ gibt n^{−2},
|θ|·nθ⁴ gibt n^{−2} und |θ|·D⁴θ⁴ gibt D⁴n^{−3} ≤ n^{−5/3}. Alles ist o(n^{−3/2}). Und nach (7) ist κ/(2V) = v_3/(2v_2) + O(D³/n) + O(D²/n) = v_3/(2v_2) + o(1). ∎

**Wahl von ρ.** Setze y(ρ) = ρH'(ρ)/H(ρ) − k + 1/2 − v_3(ρ)/(2v_2(ρ)). Das ist stetig auf I. Bei ρ = 1 ist nach (S_δ) und Abschnitt 2

    y(1) = H'(1)/H(1) − k + 1/2 + 1/6 ≥ (n−5)/3 + δ − k + 2/3 ≥ δ,   weil n ≥ 3k+3.                 (9)

Bei ρ = 1/4 ist y ≤ 0,2114·n + O(D) − k < 0 für großes n, weil k > (n−12)/4,25 ≥ 0,235n − 3. Also gibt es ein ρ ∈ I mit y(ρ) = δ/2. Dort ist |y₀| ≤ 2, weil v_3/(2v_2) auf I in [−1/6, 0] liegt (siehe unten), und nach (8) ist h_kρ^k − h_{k−1}ρ^{k−1} > 0, sobald der Fehler o(1) unter δ/4 liegt. Das gilt ab einem n, das nur von δ, ε, M abhängt.
Wegen ρ ≤ 1 ist h_k > h_{k−1}/ρ ≥ h_{k−1}. ∎

(Zu v_3/(2v_2): Mit w = √(1+8ρ) ist dw/du = (w²−1)/(2w), v_1 = 1/2 − 1/(2w), v_2 = (w²−1)/(4w³), v_3 = (3−w²)(w²−1)/(8w⁵), also v_3/(2v_2) = (3−w²)/(4w²). Auf I ist w² ∈ [3, 9], der Wert liegt in [−1/6, 0].)

## 7. Folgerungen

**3.** Mit ε = 1/100 ist 1/6 − ε > 1/7, also gilt für b ≤ n^{1/7} und großes n (Λ_{ε,C}) nach Satz 2. Satz 1 gibt die Behauptung.

**4.** Nach Satz 2 ist |E_zW| ≤ Cb für |z−1| ≤ c/b. Wie in Abschnitt 6, mit r = c/b, ist |R'(1)/R(1)| ≤ C/r² ≤ C'b². Also ist H'(1)/H(1) = P_n'(1)/P_n(1) + R'(1)/R(1) ≥ n/3 − C''b². Für n ≥ 3k + 3(C''+1)b² ist y(1) ≥ b² + 2/3 ≥ 1. Der Beweis von Satz 1 braucht (S_δ) nur für (9), hier gilt y(1) ≥ δ mit δ = 1 direkt.

**5.** Satz 1 für jedes S ≠ T. K hängt nicht von T und S ab.

## 8. Was fehlt

1. **(S_δ)** für ein festes δ > 0. Das ist eine Ungleichung ohne k. Offen.
2. **(Λ) für Paare mit b > n^{1/7}.** Offen. Nach Meldung des Koordinators (aus Pull Request 65) sind gerade Paare mit sehr vielen kleinen Umbauten die knappsten für (S_δ). Dieser Bereich ist also nicht nebensächlich.

Zu 2, warum der Beweis von Satz 2 dort endet: Er schätzt die Summe über alle Typwahlen mit Beträgen ab. Das kostet einen festen Faktor je Teil, also e^{Cb}, und der reelle Wert 2b hält das nur bis Abstand 1/b von der reellen Achse auf. Gebraucht wird Abstand n^{−1/6+ε}.
Lemma 1 und Lemma 3 gelten dagegen schon für alle Paare. Ein direkter Vorsprung aus vielen Prüfstellen (Hinweis des Koordinators) hilft am Rand nicht allein: Er gibt R(ρ) ≥ c₀b, also die richtige Größe von H, sagt aber nichts über die Lage des Maximums auf ±1 genau.
Ein möglicher nächster Schritt: S in b Schritten aus T herstellen und zeigen, dass jeder einzelne Schritt höchstens C zu E_zW beiträgt. Das würde (Λ) geben. Für Umbauten, die in T und S an derselben Stelle sitzen, halte ich das für machbar, für beliebige S habe ich keinen Weg.

## 9. Rechenprobe

`python3 check_steps.py` (etwa 2 s, Ausgabe in `ergebnisse/check_steps.txt`) testet an Beispielen, beweist aber nichts:
Kumulanten bei z = 1 (exakt), G_w (exakt), additive Kosten nach einem gleichen Paar (3000 Ketten), Formeln (4) (200 Ketten, exakt), Eigenvektor (3) (200 Fälle), Typsummen bis 60 Blöcke im Abstand 0,1 von I (größter Wert 0,52, fällt mit der Länge), R ≥ 0,013 und |R(z)| ≤ 1,38·R(ρ) bei |z−ρ| = 0,2 (4 bis 7 Blöcke),
Abfall aus Lemma 3 (c etwa 0,024 im schlechtesten Beispiel), Fehler in (8) für n = 30, 60, 120, 240 (fällt auf 0,24 bis 0,38).
`python3 search_zeros.py 7 40 18` sucht Paare, bei denen H eine Nullstelle nahe [1/2, 1] hat. Kleinster gefundener Abstand 0,60 (4 bis 7 Blöcke, `ergebnisse/search_zeros.txt`). Für viele Blöcke, also gerade für den offenen Bereich, gibt es keine Rechnung.
