# Sparsamkeit findet jeden Baum ab n ≥ 3,5k + 200

Stand 22.12.2026, Claude Opus 5.6. **Status: geprüft** ist der Satz in Abschnitt 1 mit allen drei Schranken, und zwar durch den Lean-Beweis: `PhyloTree.isUniqueMPTree_of_seven_mul_add_le`, `…_of_fifteen_mul_add_le` und `…_of_thirteen_mul_add_le` in `../lean/Parsimony/BelowFour.lean`, Commit `9cc3618`, Urteil in `../pruefungen/pr-060.md`.
Neu gegenüber n ≥ 4,25k + 12 ist er erst ab k = 252 (3,5k + 200), 237 (3,75k + 130) und 509 (3,25k + 520).

Der Beweis hier auf Papier ist gegengelesen, keine Lücke gefunden (`../pruefungen/pr-054.md`). Lean weicht an drei Stellen von ihm ab:

- Lemma 2 (trennende Merkmale): Konstante 256 statt 512, die Werte weichen höchstens um 4 ab.
- Schlussbedingung: 4608·(1 + q^(R+1))^9 statt 12288·(1 + q^(R+1))^12.
- Schlussrechnung: 33 Zellen für (k − 5)/(n − k + 5) statt vielstelliger Logarithmen entlang jeder Geraden. Von den 21 Tabellen für die Ausnahmen braucht Lean nur 6.

Kein Mathematiker hat das geprüft.

## 1. Aussage

Bezeichnungen wie in `../schranke-5k/BEWEIS.md`: T ≠ S sind ungewurzelte binäre Bäume mit denselben n benannten Blättern, t(x) und s(x) die
Änderungszahlen eines Merkmals x, A_v(B) = {x : Änderungszahl v in B}, |A_v| hängt nicht von B ab.

> **Satz.** Für **jedes** k ≥ 1, alle T ≠ S mit n Blättern und jede der drei Schranken
>
> n ≥ 3,75k + 130,   n ≥ 3,5k + 200,   n ≥ 3,25k + 520
>
> gilt Σ_{x ∈ A_k(T)} t(x) < Σ_{x ∈ A_k(T)} s(x).

**Voraussetzung:** der Satz aus `../schranke-4-25k/BEWEIS.md` (n ≥ 4,25k + 12 genügt). Der ist inzwischen geprüft (Lean, Urteil `../pruefungen/pr-052.md`). Ohne ihn bliebe hier nur der Bereich zwischen den Geraden und 4,25k + 12.

**Was der Satz nicht bringt.** Für k ≤ 236 ist er nicht besser als n ≥ 4,25k + 12. Für k = 4 ändert sich nichts. Neu ist etwas ab k = 237 (erste Schranke), k = 252 (zweite) und k = 509 (dritte). Die dritte ist erst ab k = 1283 besser als die zweite. Gerechnet ist mit ganzen n: Bei k = 251 verlangen die zweite Schranke und die alte beide n ≥ 1079.

**Unterschied zu Satz A** (`../schranke-3k-eps/BEWEIS.md`): Dort gibt es zu jeder Zahl C > 3 ein K, das nicht beziffert und riesig ist. Hier ist alles beziffert, dafür endet es bei 3,25.

**Einordnung.** *Übernommen:* Umfärben einzelner Blätter und die gleiche Verteilung (Vu-Le, Quelle in `../schranke-5k/BEWEIS.md`), der Aufbau aus typischem Fluss, seltenen Ausnahmen und unterer Schranke für c_{k−1} (Satz A). *Standard:* Zählen mit erzeugender Funktion und Markov-Ungleichung. *Neu gegenüber dem Repo:* das Zähllemma (3), das für alle Bäume zugleich gilt, die Bilanz mit festem Verhältnis q (4) und die untere Schranke für c_{k−1} ohne Potenz von n (5). Nach Vorläufern davon wurde nicht eigens gesucht.

**Idee.** Ein Merkmal ist eine Ausnahme, wenn sich ungewöhnlich wenige Blätter erhöhend oder ungewöhnlich viele senkend umfärben lassen. Ohne Ausnahmen schrumpft jeder Fluss je Stufe um einen festen Faktor q < 1, und eine endliche Tabelle beweist die Ungleichung. Die Ausnahmen sind exponentiell selten, und zwar mit einer ausrechenbaren Rate.

## 2. Bezeichnungen

- u_B(x), d_B(x): Zahl der Blätter, deren Umfärben die Änderungszahl in B um 1 erhöht bzw. senkt. Nachrichten a, b, ∗ und join wie in `../schranke-5k/BEWEIS.md`, Abschnitt 2: Ein Blatt zählt zu u, wenn es die eigene Farbe empfängt, zu d bei der Gegenfarbe.
- c_j = #{t ≤ j < s} = #{s ≤ j < t} (gleiche Verteilung).
- Zahlen aus einer Zelle (Abschnitt 6): q < 1, A < 1, R. Dazu U = ⌈An⌉ und D = ⌊qU⌋.
- **Ausnahmen:** E_u = Maximum über alle Bäume B mit n Blättern von #{x : Änderungszahl ≤ k+R−1, u_B(x) < U}, E_d ebenso für #{x : Änderungszahl ≤ k+R, d_B(x) > D}. Setze **Λ = E_u + E_d/A**.

**Flusslemma mit Verlust.** Sei f ≥ 0 auf A_v(B), v ≤ k+R−1. Jedes x mit u_B(x) ≥ U schicke f(x) zu gleichen Teilen an seine u_B(x) Nachbarn in A_{v+1}(B), die anderen schicken nichts. Ein y ∈ A_{v+1}(B) hat d_B(y) mögliche Absender, erhält also höchstens (d_B(y)/U)·F(y), wobei F(y) das größte f seiner Absender ist. Bei d_B(y) ≤ D ist das höchstens q·F(y), sonst höchstens (n/U)·F(y) ≤ F(y)/A. Über mehrere Stufen v ≤ k+R−1 zusammen gilt mit f ≤ M also

    Σ_x f(x) ≤ Σ_y q·F(y) + M·Λ.                                                                  (F)

## 3. Das Zähllemma

Sei 0 < z < 1, und entweder (w_u, w_d) = (w, 1) mit w < 1 oder (1, w) mit w > 1. Für einen gewurzelten Baum τ, eine von außen kommende Nachricht m und eine nach außen gehende Nachricht r sei W_{m,r}(τ) = Σ z^{innere Kosten} w_u^{#u} w_d^{#d} über alle Färbungen der Blätter von τ mit ausgehender Nachricht r. Der Status der Blätter wird dabei mit m gebildet.

Vertauschen der Farben ändert nichts, also genügt der Vektor W = (W_{aa}, W_{ab}, W_{a∗}, W_{∗a}, W_{∗∗}). Für ein Blatt ist er (w_u, w_d, 0, 1, 0). Hängen τ₁ und τ₂ an der Wurzel und schicken r₁, r₂, dann geht r = join(r₁, r₂) hinaus, τ₁ empfängt join(m, r₂), τ₂ empfängt join(m, r₁), und es kommt eine Änderung dazu, wenn {r₁, r₂} = {a, b}. Also ist W(τ) = Φ(W(τ₁), W(τ₂)) mit einer bilinearen Abbildung Φ mit Koeffizienten ≥ 0.

> **Zähllemma.** Seien G > 0 und p_1, …, p_N ∈ ℝ^5 mit Einträgen ≥ 0, so dass
> (G) der Blattvektor ≤ G·p_i ist für ein i, und jedes Φ(p_i, p_j) ≤ einer Kombination Σ λ_l p_l mit λ_l ≥ 0, Σ λ_l ≤ 1.
> Dann ist für jeden Baum mit n ≥ 2 Blättern Σ_x z^{Änderungszahl} w_u^{u(x)} w_d^{d(x)} ≤ K·G^{n−1}, mit K = 2·max_i (w_u p_{i,aa} + z w_d p_{i,ab} + p_{i,a∗}).

**Beweis.** Sei 𝒦 die Menge aller Vektoren ≥ 0, die unter einer Kombination Σ λ_l p_l wie oben liegen. Weil Φ bilinear mit Koeffizienten ≥ 0 ist, folgt Φ(𝒦, 𝒦) ⊂ 𝒦 aus (G). Induktion über die Blattzahl m gibt W(τ) ∈ G^m·𝒦. Wurzle den Baum an einem Blatt i₀. Hat i₀ Farbe a, dann empfängt es a (Status u), b (Status d, eine Änderung) oder ∗. Das ist die Klammer in K, die 2 zählt die andere Farbe. ∎

**Folgerung** (Markov). Für w < 1 ist E_u ≤ K G^{n−1} z^{−(k+R−1)} w^{−An}, denn aus u < U folgt u ≤ U − 1 < An. Für w > 1 ist E_d ≤ K G^{n−1} z^{−(k+R)} w^{−qAn}, denn aus d > D folgt d ≥ D + 1 > qU ≥ qAn.

Die Punkte p_i und Gewichte λ stehen für 21 Paare (z, w) in `certificates.json`. `check_certificates.py` prüft (G) mit ganzen Zahlen.

## 4. Die Bilanz

Schreibe i = t − k, j = s − k. Eine **Tabelle** besteht aus Zahlen f(i,j), h(i,j) ≥ 0, einer Zahl ε > 0 und g(−) = 0, g(0), g(+), mit f = 0 für i ≥ R und h = 0 für j ≥ R. Für alle ganzen i, j soll gelten:

    f(i,j) + h(i,j) + g(sgn i) − g(sgn j)  ≥  q·F(i,j) + q·H(i,j) + ε·[i < 0 ≤ j] − j·[i = 0],         (B)
    F(i,j) = max_{e ∈ {−1,0,1}} f(i−1, j+e),   H(i,j) = max_{e ∈ {−1,0,1}} h(i+e, j−1).

> **Lemma 1.** Ist M ≥ allen vorkommenden f und h, dann ist Σ_{t=k} (s − k) ≥ ε·c_{k−1} − 2MΛ.

**Beweis.** Jedes x schickt f(i,j) im Baum T nach oben und h(i,j) im Baum S. Umfärben eines Blattes ändert die Zahl im anderen Baum um höchstens 1, also ist das größte f der Absender von y höchstens F an der Stelle von y, ebenso H. Summiere (B) über alle x. Die g-Terme heben sich auf, weil t und s gleich verteilt sind. Nach (F) für T und für S ist Σ(f + h − qF − qH) ≤ 2MΛ. Und Σ[t < k ≤ s] = c_{k−1}. ∎

**Enden der Tabelle.** Die Zeilen i ≤ −L und i ≥ R sind jeweils gleich, die Spalten j ≥ R auch. Für j = −L − m, m ≥ 0, sind f und h gleich Grundwert + m·Steigung. (B) wird für −L−2 ≤ i, j ≤ R+2 geprüft. Bei j ≤ −L−2 liegen alle beteiligten Werte im linearen Teil, beide Seiten sind (für jede Wahl der Absender) linear in m, und geprüft werden der Wert bei j = −L−2 und die Steigung. Weil s ≥ 0 ist, ist m ≤ k, also genügt

    M = (größter Grundwert) + k·(größte Steigung).

Benutzt werden sechs Tabellen mit L = 8 und q von 0,75 bis 0,9. Auch das prüft `check_certificates.py` mit ganzen Zahlen.

## 5. c_{k−1} ist nicht klein

> **Lemma 2.** Sei k ≥ 14 und Γ = (1 + q^{R+1})^{12}. Dann ist c_{k−1} ≥ |A_{k−5}|/(12288·Γ) − 12Λ.

**Schritt 1: c_{j−1} ≤ (1 + q^{R+1})·c_j + Λ für 1 ≤ j ≤ k−1.** Jedes x mit t < j ≤ s und s ≤ k+R−1 schickt q^{s−j} im S-Fluss nach oben. Es kommt bei einem y mit s(y) = s + 1 ≥ j + 1 und t(y) ≤ t + 1 ≤ j an, also in {t ≤ j < s}. Jedes x mit t < j ≤ s bringt eine Einheit mit.
- Bei s = j kommt nichts an, die Einheit wird ganz verschickt.
- Bei y mit t ≤ j < s, e = s − j: Es kommt höchstens q·q^{e−1} = q^e an, bis auf den Verlust. Genau das wird weitergeschickt, falls t < j und s ≤ k+R−1. Liegen bleibt höchstens die eigene Einheit.
- Ist s ≥ k+R, wird nichts weitergeschickt. Dann ist e ≥ R + 1, und es bleiben höchstens 1 + q^{R+1} liegen. Ist t = j, bleiben höchstens q^e ≤ 1 liegen.

Mit (F) für M = 1 folgt die Behauptung. Iteriert ist c_i ≤ Γ·c_{k−1} + 12ΓΛ für k−13 ≤ i ≤ k−1.

**Schritt 2: |A_j| ≤ 512·#{x : t ≠ s, j−7 ≤ s ≤ j+4}.** Nach Abschnitt 8, Schritt 1 und 2 im Beweis von Satz A gibt es disjunkte gewurzelte Teilbäume B₁, B₂, C_1, C_2, C_p von S (p ≥ 2, für p = 2 ist C_2 = C_p) mit folgender Eigenschaft: B₁ und B₂ sind auch Teilbäume von T und bilden dort eine Kirsche. Nennen wir x *brauchbar*, wenn alle fünf eine Farbe schicken und C_2 und C_p die Gegenfarbe von C_1. Ist x brauchbar, dann ist t ≠ s für mindestens eines der vier Merkmale, die durch Umfärben von ganz B₁ und/oder ganz B₂ entstehen. Alle vier sind wieder brauchbar.

*Nachrichten ∗ beseitigen.* Seien X(c), Y(c) die Zahlen der Färbungen eines gewurzelten Baums mit inneren Kosten c und Nachricht a bzw. ∗. Nach der gleichen Verteilung (`../schranke-3k-eps/BEWEIS.md`, Abschnitt 2) ist Y_m(c+1) = 2X_{m−1}(c) ≤ 2X_m(c). Also gibt es eine injektive Abbildung ψ von den Färbungen mit Nachricht ∗ und Kosten c+1 in die mit farbiger Nachricht und Kosten c.

Verändere nun ein x mit s(x) = j der Reihe nach. In B₁, B₂, C_1: ψ anwenden, falls die Nachricht ∗ ist. In C_2 und C_p: ebenso, danach den Teilbaum ganz umfärben, falls die Farbe nicht die Gegenfarbe von C_1 ist. Heraus kommt ein brauchbares x'. Jeder der ersten drei Teilbäume gibt höchstens 2 Urbilder, jeder der letzten zwei höchstens 4, zusammen 128. Eine Nachricht ∗ durch eine Farbe zu ersetzen erhöht die Kosten außerhalb um 0 oder 1, ψ senkt die inneren um 1, zusammen −1 oder 0. Ganz umfärben ändert s um höchstens 1. In C_2 und C_p zählt beides zusammen als ein Schritt: Wird ∗ durch die endgültige Farbe ersetzt, ändert sich s um −1 oder 0, denn das ganze Umfärben lässt die inneren Kosten gleich. War schon eine Farbe da, sind es −1 bis +1. Also liegt s(x') zwischen j − 5 und j + 2. Danach gehe zu einem der vier Merkmale mit t ≠ s über, das gibt höchstens 4 Urbilder und ändert s um höchstens 2. ∎

**Schritt 3.** Für jedes i ist #{t ≠ s, s = i} = #{t < i = s} + #{s = i < t} ≤ c_{i−1} + c_i. Mit j = k − 5 in Schritt 2 sind das die Stufen i = k−12, …, k−1, zusammen 24 Summanden, jeder höchstens Γc_{k−1} + 12ΓΛ. Also |A_{k−5}| ≤ 512·24·Γ·(c_{k−1} + 12Λ). ∎

## 6. Schluss

Nach Lemma 1 und 2 ist Σ_{t=k}(s − k) > 0, sobald ε·c_{k−1} > 2MΛ, also sobald

    12288·Γ·(12 + 2M/ε)·Λ < |A_{k−5}|.                                                              (E)

Sei n ≥ Ck + c₀ eine der drei Schranken. Für n ≥ 4,25k + 12 gilt der alte Satz. Sonst ist Ck + c₀ ≤ n < 4,25k + 12, also k > k_min := (c₀ − 12)/(4,25 − C). Setze v = k − 5 und κ = v/n. Dann ist

- κ < 1/C und κ > (k_min − 5)/(4,25·k_min + 12), weil (k−5)/(4,25k + 12) in k wächst,
- n ≥ C(κn + 5) + c₀, also n ≥ (5C + c₀)/(1 − Cκ),
- |A_v| = 2^v [C(n−1−v, v) + C(n−v, v)] ≥ e^{n·e(κ)}/(n+1) mit e(κ) = κ ln 2 + (1−κ)·H(κ/(1−κ)), H(p) = −p ln p − (1−p) ln(1−p).

Das Intervall für κ ist in Zellen zerlegt (`certificates.json`), jede mit eigener Tabelle, eigenem A und eigenen Paaren (z, w) für E_u und E_d. Nach der Folgerung in Abschnitt 3 ist

    E_u/|A_v| ≤ (n+1)·(K/G)·z^{−(R+4)}·e^{−ρn},   ρ = κ ln z + A ln w + e(κ) − ln G,

und für E_d ebenso mit z^{−(R+5)} und qA statt A. Weil e konkav ist, ist ρ in jeder Zelle mindestens so groß wie am schlechteren Ende. Nach Einsetzen von M ≤ (Grundwert) + (Steigung)·(κn + 5) hat die linke Seite von (E), geteilt durch |A_v|, die Form Summe von (n+1)(α + βn)e^{−ρn}. Sie fällt in n, sobald ρn ≥ 2. Es genügt also, sie beim kleinsten n der Zelle zu prüfen. Das tut `check_certificates.py` mit 60 Stellen und Sicherheitsabstand 10^{−9}. Der größte Wert ist 0,47 < 1. ∎

## 7. Programme

```
python3 check_certificates.py    # exakte Prüfung, unter 1 s, nur Standardbibliothek
python3 check_steps.py           # jeder Schritt an echten Bäumen, etwa 2 s
python3 make_certificates.py     # Suche der Zertifikate (scipy), etwa 2 min, dem muss man nicht trauen
```

`check_certificates.py` benutzt keinen Code des Suchprogramms. Ausgaben in `ergebnisse/`. `check_steps.py` zählt an zufälligen Bäumen und Baumpaaren alles einzeln durch und ist ein Hinweis, kein Beleg: Status gleich Wirkung des Umfärbens, Rekursion gleich vollständige Aufzählung, Zähllemma an 54 Bäumen mit 4 bis 40 Blättern (größter Quotient 0,996), Lemma 1 mit den wirklichen Verlusten, Schritt 1 bis 3 von Lemma 2. Im Bereich des Satzes (n ab etwa 1000) ist kein Baumpaar durchgerechnet.

## 8. Grenzen

- **Kleine k.** Die Raten ρ liegen bei n/k ≈ 4,3 um 0,06, die festen Faktoren in (E) kosten etwa e^{60}. Darum beginnt der Gewinn erst bei n ≈ 1000. Für k = 4 ist das kein Weg.
- **Näher an 3.** Je kleiner n/k, desto näher muss q an 1 liegen und desto kleiner wird ρ. Eine Überschlagsrechnung (Fließkomma) gibt bei n/k = 3,2 nur noch ρ ≈ 0,0006 mit q = 0,92. Nach Satz A geht jede Zahl über 3, aber der feste Summand wächst stark.
- **Der feste Summand** ist nicht optimiert. Am meisten brächte eine Tabelle mit kleinerem R und eine bessere untere Schranke in Lemma 2.
