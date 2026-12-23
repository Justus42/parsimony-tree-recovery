# Stark verschiedene Bäume: P\* und die Vermutung für große n

**Status: behauptet.** Von einer frischen Sitzung gegengelesen, keine Lücke gefunden (`../pruefungen/pr-091.md`), nicht in Lean. Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Handbeweis, der sich auf eine Rechnung in `../stichproben/` stützt (siehe „Benutzt“). Kein Mathematiker hat geprüft.
**Die ganze Vermutung ist nicht bewiesen.** Die Sätze gelten erst ab einer Blattzahl N, die nicht beziffert und nach diesem Beweis riesig ist. Für ein festes k, etwa k = 4, folgt nichts.

## 1. Aussagen

t = l(x,T), s = l(x,S), W = s − t, Δ(z) = Σ_x z^t W = (1 − z)H(z) (Lemma H, `../sieben-bloecke/BEWEIS.md`). *Überschuss* e = H'(1)/H(1) − (n − 5)/3. b = Zahl der nicht regulären Blöcke (`../stichproben/BEWEIS.md`, 5).
P\*(T,S) heißt: [z^k](1+2z)^a Δ > 0 für alle a ≥ 0, k ≥ 1 mit n + 2a ≥ 3k + 3 (`../kleine-bloecke/BEWEIS.md`). a = 0 ist die Vermutung für das Paar.

**Nähe zweier Blätter.** Für Blätter i ≠ j in T sei

    I^T_ij = Π β(d_v)   über die inneren Knoten v auf dem Weg von i nach j,   β(d) = 2/3 + (−1)^d/(3·2^d),

d_v = Blattzahl des Teilbaums, der bei v seitlich am Weg hängt. β(1) = 1/2, β(2) = 3/4, sonst 5/8 ≤ β ≤ 11/16. I fällt also exponentiell mit der Weglänge. Die **Überlappung** des Paars ist

    q(T,S) = (1/n)·Σ_{i≠j} min(I^T_ij, I^S_ij).

Sie ist klein, wenn kaum zwei Blätter in *beiden* Bäumen nah beieinander liegen.

> **Satz 1 (dichte Paare).** Zu β₀, δ > 0 gibt es N: Ist n ≥ N, b(T,S) ≥ β₀n und e(T,S) ≥ δ, dann gilt P\*(T,S). Insbesondere gewinnt T für alle k mit n ≥ 3k + 3.

> **Satz 2 (stark verschiedene Paare, ohne weitere Voraussetzung).** Es gibt feste Zahlen q₀ > 0 und N, so dass P\*(T,S) für alle Paare mit n ≥ N und q(T,S) ≤ q₀ gilt. Insbesondere gewinnt T für alle k mit n ≥ 3k + 3. Für q → 0 und n → ∞ ist lim inf e ≥ 7/9.

> **Satz 3 (fast alle Bäume).** Es gibt C, so dass für jedes n und **jedes** T gilt: Zieht man S gleichverteilt aus allen Bäumen mit n Blättern (oder nimmt man irgendeine feste Baumform mit zufällig verteilten Blattnamen), dann ist mit Wahrscheinlichkeit ≥ 1 − C·n^{−0,045} P\*(T,S) erfüllt, T gewinnt also gegen S für alle k mit n ≥ 3k + 3 zugleich.

**Welche Paare erfasst sind.** Satz 2 erfasst zum Beispiel zwei Raupen auf einem r × r-Gitter, eine zeilenweise, eine spaltenweise nummeriert (q → 0 exponentiell in r), und nach Satz 3 für jedes T fast alle S.
**Nicht erfasst:** alle n < N. Paare, bei denen ein fester Anteil der Blätter in beiden Bäumen nahe Partner behält (q > q₀), also auch verstreute oder dicht liegende Nachbartausche. Für diese sagt Satz 1 nur: Bei b ≥ β₀n fehlt allein e ≥ δ. Umgekehrt folgt e ≥ 0 aus P\*.
**P⁺** (Pull Request 88) ist damit **nicht** ganz gezeigt. Nach Formel (1) dort liefert P\* die Koeffizienten von F bei w^{k−1} für alle k ≥ (n − 3)/3 mit k ≡ n + 1 (mod 2). Für die Vermutung wird der Rest nicht gebraucht.

**Neu gegenüber `../grosse-k-aus-m/BEWEIS.md`:** Dort waren (S_δ) (das ist e ≥ δ) und die Glattheit (Λ) offen. Satz 1 kommt für b ≥ β₀n ohne (Λ) aus, Satz 2 bei kleinem q auch ohne (S_δ). Offen bleibt (Λ) für n^{1/7} < b < β₀n.
**Benutzt aus dem Repo:** aus `../grosse-k-aus-m/BEWEIS.md` Lemma 1 (H(ρ)/P_n(ρ) ≥ c₀b auf [1/4, 1]) und Lemma 3 (Abfall von H auf Kreisen), beide behauptet und gegengelesen, sie stützen sich auf `../stichproben/BEWEIS.md` und dort auf Lemma 5, eine vollständige Aufzählung von 1.415.075 Fällen (Satz 1 bis 3 hier sind also rechnergestützt); Satz A und n ≥ 4,25k + 12 (geprüft in Lean).
Cauchy-Schwarz, Hölder, Azuma und die Burkholder-Ungleichung sind Standard. Ob die Sätze anderswo stehen, wurde nicht gesucht.

**Idee.** Der Vorsprung von T am Rand ist nur eine feste Zahl je Merkmal. Man muss also E[W | t = k] bis auf o(1) kennen, obwohl W um √n schwankt. Ein Operator U (Abschnitt 3) zieht aus E[W z^t] exakt den Faktor 1 − z heraus. Zweimal angewandt bleibt ein Rest, für den es genügt, dass U²W um höchstens n^{1−c} schwankt.
Das ist viel gröber als die Schranken, an denen die Wege über κ und (Λ) hängen, und es genügt, weil W bei dichten Paaren groß ist (E W² ≥ cn). Für verstreute Tausche reicht es nicht.

## 2. Bezeichnungen und Nähe

c, C, c₁, … sind feste positive Zahlen, von Zeile zu Zeile verschieden, abhängig höchstens von β₀, δ. E ohne Index ist das Mittel über alle 2^n Merkmale, x_i = ±1. ‖·‖_r ist die L^r-Norm. m_i^T ∈ {1, −1, 0} ist die Nachricht, die in T bei Blatt i ankommt (1 = a, −1 = b, 0 = ∗), sie hängt nicht von x_i ab.
D_i g = (g(x_i=1) − g(x_i=−1))/2, A_i g = Mittel über x_i. D_i(fg) = D_if·A_ig + A_if·D_ig. Es ist D_i t = −m_i^T/2. T_r ist der Rauschoperator: x^A = Π_{i∈A}x_i ↦ r^{|A|}x^A. Er verkleinert keine Norm und erhält Vorzeichen ≥ 0. Für alle f, g mit E f = 0 gilt (Fourier)

    E[fg] = Σ_l ∫₀¹ E[D_l f · T_r D_l g] dr,   also |E[fg]| ≤ Σ_l min(E|D_lf|, E|D_lg|), falls |D_lf|, |D_lg| ≤ 1.          (1)

**Pivot.** Nachrichten wachsen monoton in x. Also ist D_jm_i ∈ {0, ½, 1}, und „j ist pivotal für m_i“ (Umfärben von j ändert m_i) heißt D_jm_i ≥ ½. Ferner

    E D_j m_i^T = I^T_ij.

Denn an einem Knoten ist u = u'(1 − u''²/2) + u''(1 − u'²/2), und E(1 − u''²/2) = 1 − X_d(1)/2^d = β(d). I ist symmetrisch. Zu i gibt es höchstens 2ε^{−2,41} Blätter j mit I_ij ≥ ε, denn dann hat der Weg höchstens ln(1/ε)/ln(4/3) Knoten.

> **Lemma 1.** Σ_{i≠j} (I_ij)^{0,95} ≤ Cn für jeden Baum. Also Σ_{i≠j: I_ij ≤ ε} I_ij ≤ Cε^{0,05}n.

*Beweis.* Wurzle T auf einer Kante. Sei b(d) = β(d)^{0,95}, G = 1 am Blatt und G_v = b(d₂)G₁ + b(d₁)G₂ für einen Knoten mit Kindern 1, 2. Die Summe über Paare mit tiefstem gemeinsamem Vorfahren v ist ≤ 2G₁G₂ ≤ G₁² + G₂². Haben beide Kinder ≥ 3 Blätter, ist G_v² ≤ (b(d₁)² + b(d₂)²)(G₁² + G₂²) ≤ 0,99(G₁² + G₂²),
weil 2·(11/16)^{1,9} < 0,982. Hat Kind 2 höchstens 2 Blätter, ist G₂ ≤ 1,04 und G_v ≤ 0,77G₁ + 1, also G_v² ≤ 0,99G₁² + C. Aufsummiert über alle v: ΣG_v² ≤ 0,99·ΣG_v² + Cn. ∎

> **Lemma 2.** Sei Q_l die Zahl der i ≠ l, für die l pivotal für m_i ist. Dann ist ‖Q_l‖_r ≤ C_r·n^{0,47} für jedes r, jeden Baum und jedes l.

*Beweis.* Wurzle bei l. Für einen Teilbaum v mit L Blättern sei N_v^{π} die Zahl der Blätter darin, deren ankommende Nachricht sich ändert, wenn die von oben ankommende Nachricht sich gemäß π ändert, π ∈ {a∗, b∗, ab}. N^{ab} ≤ N^{a∗} + N^{b∗}, und N^{a∗}, N^{b∗} haben dieselbe Verteilung. Zum Kind 1 kommt der Wechsel a∗ genau dann durch, wenn
Kind 2 nicht a sendet, und zwar als a∗ oder b∗. Das hängt nur von Kind 2 ab, hat Wahrscheinlichkeit β(d₂) und ist unabhängig von allem in Kind 1. Mit M_r(v) = E(N_v^{a∗})^r also

    M_r(v) ≤ β(d₂)M_r(1) + β(d₁)M_r(2) + C_r Σ_{0<i<r} M_i(1)M_{r−i}(2),   ohne den letzten Term für r = 1.

*r = 1:* M_1 ≤ L^{0,47} durch Induktion. Beide Kinder ≥ 3 Blätter: (11/16)·2^{0,53} < 1. Ein Kind ist ein Blatt: ½L₁^{0,47} + ¾ ≤ L₁^{0,47} ab L₁ = 3, L₁ = 1, 2 direkt. Ein Kind ist eine Kirsche (M_1 = 1): ¾L₁^{0,47} + 11/16 ≤ L₁^{0,47} ab L₁ = 9, kleinere L₁ in `check_steps.py` (größtes M_1 über alle Formen exakt).
*r ≥ 2:* M_r ≤ C_rL^{0,47r}. Die ersten beiden Terme sind ≤ ¾·2^{0,06}·C_rL^{0,47r} ≤ 0,79·C_rL^{0,47r}, der letzte ist ≤ C'_rL^{0,47r} mit C'_r aus kleineren r. Wähle C_r groß. ∎

## 3. Der Operator U

Für g setze g̃ = Σ_{A≠∅} ĝ(A)x^A/|A|, also D_ig̃ = ∫₀¹ T_rD_ig dr, und

    Ug = Σ_i 1[x_i = m_i^T]·x_i·D_i g̃.

> **Lemma 3.** Für jede Funktion g und jedes komplexe z ist E[(g − E g)z^t] = (1 − z)·E[Ug·z^t].

*Beweis.* g − E g = Σ_i x_iD_ig̃. Sei t_i die Länge ohne Blatt i. Dann ist t = t_i, wenn x_i = m_i oder m_i = 0, sonst t_i + 1. Mittelt man x_iz^t über x_i, kommt m_i·z^{t_i}(1 − z)/2 heraus, und das ist (1 − z) mal das Mittel von 1[x_i = m_i]x_iz^t. D_ig̃ hängt nicht von x_i ab. ∎

Sei X = UW, Y = UX, A₁ = E X, A₂ = E Y. Weil E W = 0 ist, folgt mit φ(z) = E z^t = P_n(z)/2^n

    E[Wz^t] = (1−z)E[Xz^t],   E[Wz^t] = A₁(1−z)φ + A₂(1−z)²φ + (1−z)²·E[(Y − A₂)z^t].                                   (2)

Es ist H(z)/2^n = E[Xz^t], also **A₁ = H(1)/2^n = ½E W²**, und Ableiten bei 1 gibt mit E t = n/3 − 2/9 + O(2^{−n})

    A₂ = A₁·(E t − H'(1)/H(1)) = A₁·(13/9 − e) + O(2^{−n})A₁.                                                               (3)

> **Lemma 4.** (i) ‖X − A₁‖_r ≤ C_r·n^{0,97} für jedes r ≥ 2. (ii) E|Y − A₂| ≤ C·n^{1−c₁} mit einem festen c₁ > 0.

*Beweis.* D_iW = (m_i^T − m_i^S)/2. Mit M_i = ∫₀¹T_rm_i dr ist X = Σξ_i, ξ_i = ½·1[x_i = m_i^T]·x_i·(M_i^T − M_i^S), |ξ_i| ≤ 1.
**(i)** Umfärben von l ändert ξ_l um ≤ 2, und ξ_i (i ≠ l) höchstens um C·(1[l pivotal für m_i^T] + ∫T_r(1[l piv. für m_i^T] + 1[l piv. für m_i^S])dr). Summiert ändert sich X um δ_lX mit ‖δ_lX‖_r ≤ C_rn^{0,47} (Lemma 2). Decke die x_l nacheinander auf. Die Martingaldifferenzen haben L^r-Norm ≤ ‖δ_lX‖_r, und Burkholder mit Minkowski gibt
‖X − A₁‖_r ≤ C_r(Σ_l‖δ_lX‖_r²)^{1/2}.
**(ii)** Y = Σ_{i,j}Y_ij mit Y_ij = 1[x_j = m_j^T]x_j∫T_rD_jξ_i dr, |Y_ij| ≤ 1. Setze I_ll = 1 und Ī = I^T + I^S. Nach der Produktregel ist E|D_jξ_i| ≤ 2Ī_ij, also E|Y_ij| ≤ 2Ī_ij. Wegen |D_lD_jξ_i| ≤ A_j|D_lξ_i| ist außerdem

    E|D_lY_ij| ≤ C(Ī_jl + Ī_il).                                                                                             (4)

*Ferne Paare:* I^T_ij und I^S_ij beide < n^{−κ₁}. Sie tragen nach Lemma 1 zusammen im Mittel ≤ Cn^{1−0,05κ₁} bei. *Nahe Paare:* Jeder Index liegt in höchstens D = Cn^{2,41κ₁} davon. Nach (1) und (4) ist die Varianz ihrer Summe höchstens

    Σ_{Paare α, α'} Σ_l min(E|D_lY_α|, E|D_lY_α'|) ≤ C·D²·Σ_l Σ_{p,p'} min(Ī_pl, Ī_p'l) ≤ 2C·D²·Σ_{l,p'} Ī_p'l·#{p : Ī_pl ≥ Ī_p'l}.

Für Ī_p'l ≥ n^{−κ₂} ist die Anzahl ≤ Cn^{2,41κ₂}, das gibt mit ΣĪ ≤ Cn höchstens Cn^{1+2,41κ₂}. Für kleinere Ī_p'l ist sie ≤ n, das gibt nach Lemma 1 höchstens Cn^{2−0,05κ₂}. Mit κ₂ = 0,4 und κ₁ = 0,002 ist die Varianz ≤ Cn^{0,0097+1,98} ≤ Cn^{1,99}. ∎

## 4. Beweis von Satz 1

Nach Lemma 1 aus `../grosse-k-aus-m/BEWEIS.md` (ρ = 1) ist **A₁ ≥ c₀b ≥ cn**. Es sei n groß. Für n ≥ 4,25k + 12 ist a = 0 erledigt (geprüft).

**Nur wenige a.** Sei σ = n + 2a − 3k − 3 ≥ 0. Für a ≥ 1 und σ ≥ 2 ist [z^k](1+2z)^aΔ = [z^k](1+2z)^{a−1}Δ + 2[z^{k−1}](1+2z)^{a−1}Δ mit σ-Werten σ − 2 und σ + 1. Der zweite Term ist 0 für k = 1. Durch Induktion nach a genügen also a = 0 (jedes σ) und a ≥ 1 mit σ ∈ {0, 1}.

**Abfall.** Auf |z| = ρ ∈ [1/4, 1], z = ρe^{iθ}, |θ| ≤ π, ist |φ(z)| ≤ Cφ(ρ)e^{−cnθ²}, denn |1 + √(1+8z)| ≤ 1 + √|1+8z| und |1+8z| ≤ (1+8ρ)e^{−cθ²}. Ebenso |1+2z| ≤ (1+2ρ)e^{−cθ²}. Lemma 3 aus `../grosse-k-aus-m/BEWEIS.md`: |H(z)| ≤ C·H(ρ)(e^{−cnθ²} + e^{−cn}). Setze θ₀ = n^{−1/2}ln n.

### 4.1 Nahe am Rand

*Fall a = 0, k = n/3 − d mit 1 ≤ d ≤ n^{0,48}.* Sei p_k = P(t = k) = |A_k|/2^n. Aus der Formel für |A_{v+1}|/|A_v| (`../schranke-3k-eps/BEWEIS.md`, 2) folgt durch Entwickeln

    (p_k − p_{k−1})/p_k = (27/2n)(d + 4/9) + O(d²/n²),    (p_k − 2p_{k−1} + p_{k−2})/p_k = −27/2n + O(d²/n²),               (5)

und p_k ≥ cn^{−1/2}. Nimm in (2) den Koeffizienten bei z^k. Die ersten zwei Terme geben mit (3)

    A₁p_k·(27/2n)·[ (d + 4/9) − (13/9 − e) + O((1+|e|)d²/n) ] = A₁p_k·(27/2n)·[ (d − 1) + e + O((1+|e|)d²/n) ] ≥ c·δ·p_k.

Der dritte Term ist ein Integral über |z| = 1. Für |θ| ≤ θ₀ ist es nach Lemma 4 (ii) ≤ Cθ₀³n^{1−c₁} = Cn^{−1/2−c₁}ln³n. Für |θ| > θ₀ schreibe ihn als E[Wz^t] minus die ersten zwei Terme, alles ≤ Cn^Ce^{−c ln²n}. Beides ist o(p_k). Also ist E[W·1_{t=k}] > 0.

*Fall a ≥ 1, σ ∈ {0,1}.* Sei N' = n + 3a, φ_a = φ·((1+2z)/3)^a. Das ist die erzeugende Funktion von t plus einer unabhängigen Binomialzahl (a Versuche, Erfolg 2/3). Sie hat Mittel μ' = E t + 2a/3, Varianz V = 2N'/27 + O(1), dritte Kumulante −2N'/81 + O(1), und μ' − k = 7/9 + σ/3 (bis auf O(2^{−n})). Wie bei (8) in `../grosse-k-aus-m/BEWEIS.md`
geben die ersten zwei Terme von (2), mal ((1+2z)/3)^a, den Koeffizienten

    (2π)^{−1/2}V^{−3/2}·( A₁·[(μ' − k) + 1/2 + 1/6] − A₂ + O((A₁+|A₂|)N'^{−1/2}) ) = (2π)^{−1/2}V^{−3/2}A₁·( σ/3 + e + O((1+|e|)N'^{−1/2}) ) ≥ c·δ·n·N'^{−3/2}.

Dritter Term: Für a ≤ n wie eben ≤ Cn^{−1/2−c₁}ln³n + Cn^Ce^{−c ln²n} = o(n·N'^{−3/2}). Für a > n ist er ≤ Cn^{1−c₁}∫θ²e^{−caθ²}dθ ≤ Cn^{1−c₁}a^{−3/2} = o(n·N'^{−3/2}), gleichmäßig in a. ∎ (für diese Fälle)

### 4.2 Mittlerer Bereich: a = 0, n^{0,48} ≤ d ≤ K√(n ln n), K fest

Aus der ersten Gleichung in (2): E[W1_{t=k}] = A₁(p_k − p_{k−1}) + r_k, r_k = [z^k](1−z)E[(X − A₁)z^t]. Der erste Term ist ≥ c·d·p_k ≥ cn^{0,48}p_k.

Sei z_k = |A_k|/|A_{k+1}|, 1 − z_k zwischen cd/n und Cd/n. Unter dem Gewicht z_k^t hat t = k Wahrscheinlichkeit ≥ cn^{−1/2} (`../stichproben/BEWEIS.md`, Beweis von Lemma 8), also E z_k^t ≤ C√n·p_kz_k^k. Sei p > 1, 1/p + 1/p' = 1 und ρ = z_k^{1/p}. Dann ist

    ρ^{−k}(E ρ^{pt})^{1/p} ≤ (C√n·p_k)^{1/p} ≤ C√n·p_k·(√n·p_k)^{−1/p'} ≤ n^{0,501}·p_k,                                    (6)

wenn p' groß genug gewählt ist, denn p_k ≥ n^{−C(K)}. Auf |z| = ρ, |θ| ≤ θ₀ ist |1 − z| ≤ Cn^{−1/2}ln n. Hölder, Lemma 4 (i) mit r = p' und (6) geben für diesen Teil von r_k

    ≤ C·θ₀·n^{−1/2}ln n·n^{0,97}·n^{0,501}p_k = C·n^{0,471}ln²n·p_k.

Der Teil |θ| > θ₀ ist wieder E[Wz^t] minus A₁(1−z)φ, nach dem Abfall und (6) ≤ n^Ce^{−c ln²n}p_k. Zusammen ist r_k = o(n^{0,48})p_k. ∎ (für diesen Fall)

### 4.3 Weiter weg: a = 0, d ≥ K√(n ln n), n < 4,25k + 12

Nach Satz A (geprüft) darf man n ≤ (3 + ε₁)k annehmen, mit jedem festen ε₁ > 0. Dann ist ρ := z_k ∈ [1 − ε₀, 1), ε₀ so klein wie gewünscht. μ_ρ sei die Verteilung mit Gewicht ρ^t, E_ρ ihr Mittel.

> **Lemma 5.** Für ρ ∈ [1 − ε₀, 1] und jede Funktion f, die sich beim Umfärben eines Blatts um ≤ 2 ändert, ist E_ρ e^{λ(f − E_ρf)} ≤ e^{Cλ²n} für alle reellen λ.

*Beweis.* Man kann μ_ρ von oben nach unten würfeln: erst die zwei Nachrichten an einer Wurzelkante, dann an jedem Knoten mit Nachricht o die Nachrichten (o₁, o₂) der Kinder. Für o = a sind die Gewichte (aa, a∗, ∗a) ∝ (1, r₂, r₁), für o = ∗ sind sie (ab, ∗∗, ba) ∝ (ρ, r₁r₂, ρ), mit r_i = Y_{d_i}(ρ)/X_{d_i}(ρ).
Λ_v sei der kleinste erwartete Hamming-Abstand zwischen den Blättern unter v bei Nachricht a und bei ∗, in der besten Kopplung (am Blatt Λ = 1). Zwischen a und b ist er dann ≤ 2Λ_v.
Für r₁ = ρ = 1 stimmen beide Listen überein. Kopple aa mit ab, a∗ mit ∗∗, ∗a mit ba. Das kostet höchstens

    Λ_v ≤ (1+r₂)/(2+r₂)·Λ₁ + 2/(2+r₂)·Λ₂,   und (1+r₂)/(2+r₂) = β(d₂) ≤ 3/4 bei ρ = 1.

r_i hängt gleichmäßig in d_i stetig von ρ ab und geht für d_i → ∞, ρ → 1 gegen 1. Weichen die Listen um η ab, kommen ≤ 2η(Λ₁+Λ₂) dazu. Also gibt es L₀ und ε₀, so dass gilt: Haben beide Kinder ≥ L₀ Blätter, sind beide Faktoren ≤ 0,68, also Λ_v² ≤ 2·0,68²(Λ₁²+Λ₂²) ≤ 0,93(Λ₁²+Λ₂²).
Hat nur Kind 1 mindestens L₀, ist Λ_v ≤ 0,78Λ₁ + C, also Λ_v² ≤ 0,93Λ₁² + C. Sonst ist Λ_v ≤ 2L₀. Aufsummiert wie in Lemma 1: ΣΛ_v² ≤ Cn.
Beim Würfeln an einem Knoten ändert sich der bedingte Mittelwert von f um höchstens 4(Λ₁+Λ₂), weil gegeben die Nachrichten alles Übrige unabhängig ist. Azuma gibt die Behauptung. ∎

Nach Lemma 1 aus `../grosse-k-aus-m/BEWEIS.md` ist E_ρW ≥ c₀b(1−ρ) ≥ c·β₀·d. Unter μ_ρ hat {t = k} Wahrscheinlichkeit ≥ cn^{−1/2}, und dort ist μ_ρ gleichverteilt auf A_k(T). Für jedes λ > 0 ist nach Jensen und Lemma 5

    E_ρ[E_ρW − W | t = k] ≤ (1/λ)·( ln(C√n) + Cλ²n ),   mit λ = √(ln n/n) also ≤ C√(n ln n).

Damit ist E[W | t = k] ≥ cβ₀d − C√(n ln n) > 0, wenn K groß genug ist. Dieses K nimmt man in 4.2. ∎ (Satz 1)

## 5. Beweis von Satz 2

Sei τ = t − E t, σ = s − E s, q_i = Σ_{l≠i} min(I^T_il, I^S_il), also Σq_i = qn. Formel (2) aus `../versuche/m-stern.md`:

    e = 17/18 + E[τ³ − τ²σ]/E W² + O(2^{−n}).                                                                               (7)

Var t = 2n/27 + O(1), E τ³ = −2n/81 + O(1).

**(a) Kovarianz.** Nach (1) ist E[τσ] = ¼Σ_iE[m_i^TM_i^S], und nochmals nach (1) ist |E[m_i^TM_i^S]| ≤ q_i. Also |E τσ| ≤ qn/4 und E W² = 2(Var t − E τσ) ≥ (4/27 − q/2)n − C.

> **(b) Lemma 6.** |E[τ²σ]| ≤ ω(q)·n mit einer festen Funktion ω, ω(q) → 0 für q → 0.

*Beweis.* D_i(τ²) = −m_i^T·A_iτ. Zweimal (1), erst für σ und τ², dann für f_i = M_i^Sm_i^T und A_iτ, gibt mit m_ij := A_im_j^T und K = T_rm_ij

    E[τ²σ] = −¼ Σ_{i≠j} ∫₀¹ ( E[D_jM_i^S·A_jm_i^T·K] + E[A_jM_i^S·D_jm_i^T·K] ) dr.                                         (8)

Alle Faktoren sind im Betrag ≤ 1. D_jM_i^S ≥ 0 hat Mittel ≤ I^S_ij, D_jm_i^T ≥ 0 hat Mittel I^T_ij. Sei ε > 0. Paare mit I^S_ij ≤ ε (erster Term) oder I^T_ij ≤ ε (zweiter Term) tragen nach Lemma 1 zusammen ≤ Cε^{0,05}n bei. C_ε hängt nur von ε ab.
*Hilfe:* Ist I_ij > ε, dann I_il ≤ C_εI_jl für jedes l im selben Baum, denn die Wege unterscheiden sich in ≤ C_ε Knoten, und 1/2 ≤ β ≤ 3/4. Immer gilt I_ij ≥ ½I_ilI_jl. Zu i gibt es ≤ C_ε solche j.

*Erster Term, I^S_ij > ε.* Sei h = D_jM_i^S, V = A_jm_i^T·K. Dann ist E[hV] = E h·E V + E[(h − E h)V]. Es ist E|D_lh| ≤ E A_j|D_lM_i^S| ≤ I^S_il und E|D_lV| ≤ I^T_il + I^T_jl. Nach (1) ist

    |E[(h − E h)V]| ≤ Σ_l min(I^S_il, I^T_il + I^T_jl) ≤ q_i + Σ_l min(C_εI^S_jl, I^T_jl) ≤ q_i + C_εq_j.

Summiert über die ≤ C_ε Partner je Blatt gibt das ≤ C_εqn. Für E V, das Mittel eines Produkts zweier ungerader Funktionen, gilt |E V| ≤ Σ_l min(I^T_il, I^T_jl) nach (1). Sei ε' > 0. Paare mit I^S_ij > ε und I^T_ij > ε' gibt es höchstens qn/min(ε, ε'), jedes trägt ≤ 1 bei.
Ist I^T_ij ≤ ε', dann min(I^T_il, I^T_jl) ≤ √(2ε'), und nach Lemma 1 ist die Summe über alle diese (i, j) und l höchstens C_εε'^{0,025}n.

*Zweiter Term, I^T_ij > ε.* A_jM_i^S ist ungerade, also Mittel 0. Nach (1) ist der Term ≤ Σ_l min(I^S_il, I^T_il + I^T_jl) ≤ Σ_l min(I^S_il, C_εI^T_il) ≤ C_εq_i, wieder mit ≤ C_ε Partnern.

Zusammen |E[τ²σ]|/n ≤ Cε^{0,05} + C_εq(1 + 1/ε') + C_εε'^{0,025}. Wähle erst ε, dann ε', dann q klein. (Die Terme l = i, j fallen weg, weil keine der Funktionen in den Produkten von x_i oder x_j abhängt.) ∎

**(c) Überschuss.** Aus (7), (a), (b): e ≥ 17/18 − (2/81 + ω(q))/(4/27 − q/2) − C/n → 17/18 − 1/6 = 7/9. Für q ≤ q₀ und n ≥ N ist e ≥ 1/2.

**(d) b ≥ n/2.** Innerhalb eines Blocks mit d ≥ 2 Blättern stimmen Wege und seitliche Blattzahlen in T und S überein. Die Zahl der Knoten im Block, deren nächstes Blatt darunter ≥ r Stufen entfernt ist, halbiert sich mindestens mit jedem r. Also haben ≥ 3d/8 der d − 1 inneren Knoten unter jedem Kind ein Blatt in ≤ 3 Stufen.
Jeder gibt ein eigenes Blattpaar mit I^T = I^S ≥ 2^{−7}. In Blöcken mit ≥ 2 Blättern liegen also höchstens Cqn Blätter. Ein regulärer Block aus einem Blatt hat in T und S dieselben Nachbarblöcke in einer Kette. Ist einer davon ein einzelnes Blatt, ist I^T, I^S ≥ 1/4 für dieses Paar. Sonst grenzt er an einen großen Block, und jeder große Block grenzt an höchstens zwei.
Also gibt es ≤ Cqn reguläre Blöcke und ≥ n − Cqn Blöcke. Für kleines q₀ ist b ≥ n/2.

Satz 1 mit β₀ = δ = 1/2 gibt Satz 2. ∎

## 6. Beweis von Satz 3

Beide Zufallsmodelle ändern sich nicht, wenn man die Blattnamen in S zufällig vertauscht. Es genügt also eine feste Form mit zufälligen Namen. Für i ≠ j ist dann (i, j) in S ein zufälliges Paar von Plätzen. Nach Lemma 1 haben höchstens Cn/ε Paare I^S > ε, also E(I^S_ij)^{0,05} ≤ ε^{0,05} + C/(εn). Mit ε = n^{−0,9} ist das ≤ Cn^{−0,045}. Aus min(x, y) ≤ x^{0,95}y^{0,05} und Lemma 1 folgt

    E q(T,S) ≤ (1/n)·Σ_{i≠j}(I^T_ij)^{0,95}·Cn^{−0,045} ≤ C·n^{−0,045}.

Nach Markov ist q > q₀ höchstens mit Wahrscheinlichkeit Cn^{−0,045}/q₀. Für n ≥ N gilt Satz 2, für n < N mache C groß. (S = T hat q ≥ c, ist also mitgezählt.) ∎

## 7. Rechenprobe

Hinweis, kein Beleg. Programme von derselben Sitzung. Die Beispiele zeigen nur das Verhalten, sie sind **keine Fälle von Satz 2**: q₀ liegt nach grobem Überschlag des Prüfers unter 10⁻³⁰ und N hat über 100.000 Dezimalstellen. Eine unabhängige Rechnung steht in `../pruefungen/pr-091.py`.
Die Kommentare in `check_steps.py` nennen zum Teil andere Formelnummern als dieser Text.

- `check_steps.py`: Lemma 3 für W und X, A₁ = ½E W², (3), (7), E D_jm_i = I_ij, D_jm_i ≥ 0, die Schranke für die Kovarianz und die Zwischenformel vor (8), an 12 Zufallspaaren mit 6 bis 9 Blättern über alle Merkmale. (5) für n = 300 und 3000. M_1 ≤ L^{0,47} bis L = 160 über alle Formen.
- `examples.py`, exakt ausgezählt, P\* für a < 40 und alle erlaubten k:

| Paar | n, k | q | e | Vorsprung/\|A_k\| |
|---|---|---|---|---|
| Raupen, Zeilen gegen Spalten | 12, 3 | 0,45 | 0,95 | 0,68 |
| dasselbe | 24, 7 | 0,18 | 0,83 | 0,74 |
| zufällig gegen zufällig | 24, 7 | 0,56 | 0,87 | 0,59 |
| zum Vergleich: ein Nachbartausch | 24, 7 | 1,60 | 1,22 | 0,05 |

  Für unabhängige s, t erwartet man bei n = 3k + 3 für e und für den Vorsprung 7/9 = 0,78. P\* galt in allen gerechneten Fällen.
- X und Y schwankten bei Zufallspaaren mit 8 bis 16 Blättern um höchstens 0,19·√n und 0,16·√n. Bewiesen und gebraucht ist viel weniger (Lemma 4).
- **Nicht nachgerechnet:** Lemma 5, Lemma 6 und die Grenzübergänge. Bei balancierten Bäumen mit zufällig vertauschten Namen fällt q langsam (0,73 bei n = 1024).

```
cd stark-verschieden
python3 check_steps.py      # 1 s, numpy
python3 examples.py         # 20 s
```

## 8. Was ein Prüfer besonders ansehen sollte

1. Lemma 2: die Unabhängigkeit bei den reinen Termen, und dass a∗ nur als a∗ oder b∗ weiterläuft.
2. Lemma 4 (ii): die Schranke (4) und die Doppelsumme mit zwei Schwellen. Das ist der Kern.
3. 4.2: Hölder mit ρ = z_k^{1/p}. Hängen alle Konstanten nur von K ab?
4. Lemma 5: die Kopplung und ihre Stabilität für ρ < 1 und kleine Teilbäume.
5. Lemma 6: Unabhängigkeit der Faktoren von x_i, x_j und die Reihenfolge der Wahl von ε, ε', q.
6. Lemma 1 und 3 aus `../grosse-k-aus-m/BEWEIS.md` werden für **alle** Paare benutzt, ohne (S_δ) und (Λ).

## 9. Wie es weitergehen könnte

- Nach Satz 1 hängt P\* für dichte Paare und große n nur noch an e ≥ δ, also an einer Ungleichung ohne k: E[τ²(σ − τ)] ≤ (17/18 − δ)·E W². Dicht liegende Nachbartausche mit b ≥ β₀n fallen darunter.
- Lemma 4 zählt die Schwankung von Y über alle Blätter. Könnte man sie durch b statt n beschränken, fiele (Λ) ganz weg.
- Ein beziffertes N ist auf diesem Weg nicht zu erwarten, schon c₁ ist etwa 10⁻⁴.
