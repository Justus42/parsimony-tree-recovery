# Wie viele zufällig gezogene Merkmale reichen?

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4. **Status: Satz 1, 2 und 5 sind geprüft,
Satz 5 nur für Verfahren ohne eigenen Zufall. Alles andere ist behauptet, auch Satz 3 und 4.** Lean-Sätze in `../lean/Parsimony/` (`Sampling.lean`, `SampleOne.lean`, `SampleLower.lean`), Commit `5214173`,
Urteil in `../pruefungen/pr-055.md`. Den Papiertext hat eine zweite, unbeteiligte Sitzung mit Rechnung geprüft und keine Lücke gefunden (`../pruefungen/pr-042.md`), ihre fünf Anmerkungen sind eingearbeitet. Die Angaben zu Literatur und Neuheit und die Simulationstabellen in Abschnitt 8 gehören nicht zu dieser Prüfung. Kein Mathematiker hat geprüft.

## 1. Frage und Aussagen

T ist ein ungewurzelter binärer Baum mit n benannten Blättern, t(x) = l(x, T), A_k(T) = {x : t(x) = k}. X_1, …, X_m werden unabhängig und gleichverteilt
aus A_k(T) gezogen (mit Zurücklegen). **T gewinnt die Stichprobe**, wenn Σ_j l(X_j, T) < Σ_j l(X_j, S) für jeden anderen Baum S mit denselben Blättern.
Gesucht ist das kleinste m, für das das mit Wahrscheinlichkeit ≥ 1 − δ geschieht. Überall ist 0 < δ ≤ 1/2.

> **Satz 1 (k = 1, exakt).** Für n ≥ 4 ist P(T gewinnt) = Σ_{j=0}^{n−3} (−1)^j C(n−3, j)·(1 − j/(2n−3))^m. Es reicht m ≥ (2n−3)·ln((n−3)/δ).
>
> **Satz 2 (jedes feste k).** Für k ≥ 1 und n ≥ 16k² + 8k reicht m ≥ (32/9)·k·4^{k−1}·(2n−3)·(2 ln(2n) + ln(2/δ)).
>
> **Satz 3 (k in der Größenordnung von n).** Zu ε > 0 und K ≥ 3 + ε gibt es Zahlen C und n₀, nur von ε und K abhängig, so dass für alle n ≥ n₀, alle k mit
> n/K ≤ k ≤ n/(3+ε) und alle T gilt: **m ≥ C·ln(n/δ) reicht.**
>
> **Satz 4 (untere Schranke).** Sei 1 ≤ k ≤ n/10, π = k(n−k)/((n−2k+1)(2n−3k)) und 0 < η < 1. Für jedes T und jedes
> m ≤ (1−η)(1−π)·ln(n)/π ist P(T gewinnt) ≤ 2n^{−η} + exp(2,3·k·ln(n)/n) − 1.
>
> **Satz 5 (untere Schranke für jedes Verfahren).** Bestimmt irgendein Verfahren ohne eigenen Zufall (eine feste Regel, die nicht selbst würfelt) aus m gezogenen Merkmalen jeden Baum T mit n Blättern mit Wahrscheinlichkeit
> ≥ 1 − δ richtig, dann ist m ≥ ln((1−δ)(2n−5)!!) / ln(2^n/|A_k|). Für k ≤ n/2 ist das mindestens log₂ n − O(1).
> In Lean steht der letzte Satz als Aussage über m: m ≥ log₂ n − log₂ 12 für δ ≤ 1/2, n ≥ 3 und k ≤ n/2. Die Formel davor steht dort für 1 ≤ k ≤ n/2.

**In einfachen Worten.**

| Bereich | nötig | ausreichend | Ordnung geklärt? |
|---|---|---|---|
| k fest, n groß | etwa (2n/k)·ln n | c_k·n·ln n | ja, bis auf einen Faktor, der von k abhängt |
| k zwischen n/K und n/(3+ε), n groß | etwa log₂ n | C·ln n | ja, bis auf einen festen Faktor |
| dazwischen (k wächst, aber k/n → 0) | etwa (2n/k)·ln n, solange k·ln n viel kleiner als n ist | **keine brauchbare Schranke bewiesen** | nein |

Vermutung (nur Rechnung, Abschnitt 8): Für n ≥ (3+ε)k ist die richtige Ordnung überall **(n/k)·ln n**.

**Voraussetzungen, klar benannt.** Satz 1, 2, 4 und 5 brauchen aus dem Repo nur die Schranken (D) und die gleiche Verteilung (`../schranke-5k/BEWEIS.md`, 2 und 3).
Satz 3 benutzt in Lemma 9 zusätzlich die Ungleichungen (U) und (L) aus `../schranke-3k-eps/BEWEIS.md`, 6 und 7, und aus `../schranke-5k/BEWEIS.md`, 7. Für n ≤ 5k + 2 stammen
sie aus dem Papierbeweis von Satz A. In Lean geprüft ist dort nur die Schlussaussage, auf anderem Weg. Für n ≥ 5k + 3 stammen sie aus dem Beweis von Satz 2 in `../schranke-5k/BEWEIS.md`, und der ist selbst nur behauptet. Beide Texte sind gegengelesen. **Satz 3 steht also unter der
Voraussetzung, dass diese Papierbeweise stimmen.** Lemma 5 stützt sich auf eine endliche Rechnung (`check_windows.cpp`, 1.415.075 Fälle, eine Sekunde).

**Was die Sätze nicht sagen.**
- C und n₀ in Satz 3 sind nicht beziffert und nach diesem Beweis astronomisch groß. Die Simulation gegen Nachbarbäume braucht für n = 5k nur etwa 60 bis 90·ln n Merkmale (Abschnitt 8).
- Der Faktor 4^k in Satz 2 ist sicher nicht nötig. Bei k = 9 ist er schon wertlos.
- Der Rand n = 3k + 3 ist nicht erfasst. C muss für ε → 0 wachsen, nach Satz 5 mindestens etwa wie 12/ε² (Abschnitt 3).

**Einordnung.** Grundlage sind die Vorprüfung (`../literatur/2026-12-22-literaturwache-5k.md`, Abschnitt 3) und die Suche speziell zu diesem Text
(`../literatur/2026-12-22-literaturwache-stichproben.md`, dort auch der Suchumfang). „Neu“ heißt hier immer: nach unserer Suche nicht gefunden. Die Neuheit selbst ist nur behauptet, nicht geprüft.
- *Bekannt, der Bauplan von Satz 3:* **Roch und Sly**, „Phase transition in the sample complexity of likelihood-based phylogeny inference“ (2017, arXiv 1508.01964). Dort findet Maximum
  Likelihood den Baum mit C·ln n Merkmalen (Theorem 3), wenn die Merkmale durch zufällige Änderungen je Kante entstehen (CFN-Modell, beschränkte und gerasterte Kantenlängen unter einer
  Schwelle). Dass ln n Merkmale reichen können, ist also nicht neu, und der Weg dorthin auch nicht. Genauer nach der Idee zu Satz 3.
- *Bekannt, verwandte Schranken:* Mossel und Steel (arXiv q-bio/0406048, Theorem 5.1 (i)): Ändert sich jede Kante mit Wahrscheinlichkeit zwischen l und u < 1/2 und ist jeder neue Zustand noch nie dagewesen,
  reichen C_u·ln(n/√δ)/l Merkmale. Steel und Székely („Inverting random functions III“, arXiv math/0608273, Theorem 3.3): eine Schranke für Maximum Likelihood in beliebigen Zufallsmodellen, linear in der
  Zahl der möglichen Merkmale, bei uns bis zu 2^n. Vu-Le (<https://github.com/vltanh/phylogenetics-open-questions>, Stand a657f5fb, Apache 2.0, `steel2007-challenges.3` und `warnow1999.6`; nur über die
  Literaturnotiz): Schranken mit ln n gegen NNI- bzw. TBR-Nachbarn in einem anderen Zufallsmodell.
- *Bekannt, für Sparsamkeit:* Goloboff/Wilkinson 2018 beobachten am Computer etwa 3n Merkmale bei k = n/4, ohne Beweis. m ≥ (2n−3)/k folgt aus Radel/Sand/Steel (arXiv 1306.1339).
- *Bekannte Methoden:* Satz 1 ist das Sammelbilderproblem, Satz 5 das übliche Zählargument (Quellen dort). Chernoff-Schranke mit dem Hellinger-Koeffizienten, zweites Moment, gemeinsame Kirschen und
  Ketten zusammenfassen (Allen/Steel 2001). Dass Sparsamkeit bei Gewicht z^{t(x)} Maximum Likelihood ist, folgt in einer Zeile aus der gleichen Verteilung und ist verwandt mit Tuffley/Steel 1997.
- *Neu im Sinn von oben:* Satz 2, 3 und 4 als Aussagen über zufällige Merkmale aus A_k(T); die Prüfstellen aus Umfärbungen für Sparsamkeit (Lemma 3 bis 6), wobei die Idee getrennter Tests
  von Roch/Sly und früheren stammt; die Ungleichung in Abschnitt 7.
- *Nicht beantwortet* ist Steels Frage PC2 (bei Vu-Le als offen geführt; nur über die Literaturnotiz): Reichen C·ln(n)/a² Merkmale für Sparsamkeit gegen alle Bäume, wenn die Kantenlängen klein und
  vergleichbar sind? Das ist ein anderes Zufallsmodell als unseres.

**Idee zu Satz 3.** Der Bauplan steht schon bei Roch/Sly. Gewichtet man Merkmale mit z^{t(x)}, hat die Gesamtsumme für alle Bäume denselben Wert (gleiche Verteilung). Sparsamkeit ist dann genau Maximum
Likelihood, und die Wahrscheinlichkeit, dass S gegen T gewinnt, fällt mit der m-ten Potenz einer Zahl, die misst, wie ähnlich sich die beiden Verteilungen sind. Unterscheiden
sich T und S an vielen getrennten Stellen, ist diese Zahl exponentiell klein in der Zahl der Stellen. Und Bäume mit b Unterschieden gibt es nur etwa n^{8b} viele.
Beides zusammen gibt ln n.

| Baustein | bei Roch/Sly (nachgelesen: Abschnitt 2.3, 4.1, 5.1, 5.2, ohne die Beweise zu Proposition 3) | was hier anders ist |
|---|---|---|
| Lemma 2 (i): ≤ (2n)^{8b} Bäume mit b Unterschieden | Claim 5.1: ≤ (C·n²)^D Bäume im „blow-up“-Abstand D (Kanten entfernen und neu einsetzen, dem TBR-Abstand verwandt) | anderes Abstandsmaß |
| Lemma 6: ≥ c₁·b getrennte Prüfstellen | Proposition 3: ≥ c·D getrennte Tests, am Ende auch dort durch Ausdünnen | Tests dort: rekonstruierte Zustände an zwei inneren Knoten vergleichen, dafür die Schwelle. Hier: einen Block umfärben (Lemma 3 bis 5), ohne Rekonstruktion |
| Lemma 7: Ähnlichkeit ≤ (1 − c)^p | Lemma 1 und (6), (7): Fehler ≤ C·e^{−c·m·D} | Hellinger-Koeffizient auf Bahnen statt Konzentration einer Teststatistik |
| Summe über b | „refined union bound“, S. 8 | gleich |
| Lemma 8 und 9: Übergang zu genau k Änderungen, wenige Unterschiede | nicht vorhanden | nur hier nötig, weil aus A_k(T) gezogen wird |

Satz 3 folgt nach unserer Einschätzung nicht aus der Arbeit: Die Gleichverteilung auf A_k(T) ist kein CFN-Modell, und Sparsamkeit ist dort nicht Maximum Likelihood. Wer die Arbeit kennt, findet den Weg aber naheliegend.
Vorläufer der getrennten Stellen: Steel/Székely 2006 (arXiv math/0610323, Theorem 3.1) zeigen mit kantendisjunkten Wegen, dass die Verteilungen fast aller Baumpaare fast maximal weit auseinanderliegen. Dazu
Steel/Székely, „Teasing apart two trees“ (Comb. Probab. Comput. 16 (2007) 903–922; nur Kurzfassung, über die Literaturnotiz): Zwei gegebene Bäume zu unterscheiden braucht weniger Merkmale, als den richtigen zu finden.

## 2. Grundlagen

Nachrichten a, b, ∗ und join, Kosten, Umfärben, (D) und gleiche Verteilung wie in `../schranke-5k/BEWEIS.md`, 2 und 3. S ≠ T ist immer ein anderer Baum, s(x) = l(x, S),
W = s − t. T gewinnt genau dann, wenn Σ_j W_S(X_j) > 0 für alle S ≠ T.

**Polynome.** X_1 = 1, Y_1 = 0, X_{m+1} = X_m + Y_m, Y_{m+1} = 2zX_m. Für jeden gewurzelten Baum mit m Blättern zählt X_m die Belegungen mit Nachricht a (ebenso b) nach Kosten,
Y_m die mit ∗. „≤“ zwischen Polynomen heißt: in jedem Koeffizienten.

- Z_n = Σ_x z^{t(x)} = 2X_n + Y_n = X_n + X_{n+1}, |A_v| = [z^v] Z_n = 2^v (C(n−1−v, v) + C(n−v, v)), X_m = Σ_j C(m−1−j, j)(2z)^j.
- X_a·X_b ≤ X_{a+b}, denn X_{a+b} = X_aX_b + X_aY_b + Y_aX_b. Y_m ≤ 2z·X_m.
- R_v = |A_{v+1}|/|A_v| = 2(2n−3v−3)(n−2v)(n−2v−1)/((2n−3v)(v+1)(n−v−1)). Also R_v ≤ 2n/(v+1), und R_{v+1}/R_v ≤ (v+1)/(v+2). z_v = 1/R_v wächst in v, z_v ≥ (v+1)/(2n).

**Ganze Teilbäume umfärben.** Vertauscht man in einem gewurzelten Teilbaum alle Farben, bleiben seine inneren Kosten gleich, und die Nachricht a wird zu b. Ändert man **eine** Nachricht
beliebig, ändern sich die Kosten im Rest um höchstens 1.

## 3. Satz 1, 4 und 5

**Satz 1.** A_1(T) besteht aus den 2n − 3 Splits (Kanten) von T, jeder in zwei Färbungen. Jedes gezogene Merkmal kostet in T genau 1, weniger geht nicht. S ist also genau dann gleich
gut, wenn S alle gezogenen Splits hat. Sind alle n − 3 inneren Kanten gezogen, ist S = T. Fehlt eine, hat ein Nachbarbaum an dieser Kante alle übrigen Splits. T gewinnt also
genau dann, wenn alle inneren Kanten gezogen sind. Einschluss-Ausschluss gibt die Formel, und die Fehlerwahrscheinlichkeit ist höchstens (n−3)(1 − 1/(2n−3))^m. ∎

**Satz 4.** Eine innere Kante e trennt vier Teilbäume A, B | C, D. K(x) sei die Menge der inneren Kanten, an denen die vier Nachrichten (γ, γ | γ', γ') mit {γ, γ'} = {a, b} sind.

*(i) Gewinnt T, liegt jede innere Kante in einem K(X_j).* Sei S ein Nachbarbaum an e. Ist eine der vier Nachrichten ∗, sind t und s gleich. Sonst ist t = s bei drei gleichen Nachrichten,
s − t = 1 bei (γ, γ | γ', γ'), und bei zwei gleichen auf verschiedenen Seiten ist s − t ∈ {−1, 0}. Ein positiver Beitrag kommt also nur von e ∈ K(x).

*(ii) P(e ∈ K(X)) ≤ π.* Bei e ∈ K(x) senden beide Seiten entgegengesetzte Farben. Die Anzahl ist höchstens [z^{k−1}] 2X_aX_b ≤ [z^{k−1}] 2X_n = 2^k C(n−k, k−1) mit a + b = n. Geteilt durch
|A_k| ist das genau π. Für k = 1 ist π = 1/(2n−3).

*(iii) P(e, e' ∈ K(X)) ≤ |A_{k−2}|/|A_k| ≤ z_{k−1}² für e ≠ e'.* Beide Kanten ändern in jeder besten Fortsetzung, weil an jeder der beiden Kanten auf jeder Seite **beide** Nachrichten gleich sind. (Entgegengesetzte Nachrichten entlang der Kante allein genügen dafür nicht.) e und e' zerlegen T in Teile mit a, b, c Blättern (b ≥ 1 in der Mitte), und
k = t_a + t_b + t_c + 2 (t_a usw. sind die Kosten der Teile allein). Hätte die Mitte eine beste Fortsetzung mit der Farbe des a-Teils am Ende von e, ließe sich die Änderung an e sparen. Also legt die Färbung der
Mitte die Nachrichten der beiden äußeren Teile fest. Die Anzahl ist höchstens [z^{k−2}] X_a·X_c·Z_b ≤ [z^{k−2}](X_n + X_{n+1}) = |A_{k−2}|, wegen Z_b = X_b + X_{b+1}.

*Schluss.* U sei die Zahl der inneren Kanten, die in keinem K(X_j) liegen, p_e = P(e ∈ K). Es ist E U = Σ(1−p_e)^m ≥ (n−3)(1−π)^m, und für e ≠ e'

    P(e, e' beide unbedeckt) = (1 − p_e − p_{e'} + p_{ee'})^m ≤ (1−p_e)^m (1−p_{e'})^m · exp(m·z_{k−1}²/(1−π)²).

Mit Tschebyscheff ist P(U = 0) ≤ 1/E U + exp(m z_{k−1}²/(1−π)²) − 1. Für k ≤ n/10 (also n ≥ 10) ist k/(2n) ≤ π ≤ 0,067 und z_{k−1} ≤ k/n. Aus ln(1/(1−π)) ≤ π/(1−π) folgt (1−π)^m ≥ n^{−(1−η)},
also E U ≥ n^η/2. Weiter m ≤ 2n·ln(n)/k, also m z_{k−1}²/(1−π)² ≤ 2,3·k·ln(n)/n. ∎

**Satz 5.** Sei Tr(X_1, …, X_m) die Antwort. Summiert über alle (2n−5)!! Bäume ist

    (1−δ)(2n−5)!! ≤ Σ_T #{(x_j) ∈ A_k(T)^m : Antwort T}/|A_k|^m ≤ 2^{nm}/|A_k|^m,

weil jedes Tupel nur eine Antwort hat. (Das Argument ist bekannt: Steel/Székely, Mossel/Steel q-bio/0406048, Abschnitt 4.1, Roch/Sly, S. 2. Eigen ist nur das Einsetzen von |A_k|.) |A_k| hängt nicht von T ab. Mit (2n−5)!! ≥ (n−2)! und |A_k| ≥ 1 folgt der Rest. „T gewinnt“ ist so ein Verfahren. ∎

Für k/n nahe 1/3 ist |A_k| fast so groß wie 2^n geteilt durch √n, dann trägt ein Merkmal kaum Information. Mit I = lim ln(2^n/|A_k|)/n verlangt Satz 5 etwa ln(n)/I Merkmale:

| n/k | 3,1 | 3,3 | 3,5 | 4 | 5 | 10 |
|---|---|---|---|---|---|---|
| 1/I | 1302 | 168 | 70 | 23,5 | 9,6 | 3,2 |

Entwickelt um n = 3k ist I ≈ ε²/12 (nur gerechnet).

## 4. Satz 2

> **Lemma 1.** Höchstens (2n)^{2r} Bäume S haben genau r Splits von T nicht.

**Beweis.** Wähle die r inneren Kanten (≤ n^r) und ziehe sie in T zusammen. S verfeinert diesen Baum. Ein Knoten vom Grad d + 3 (Σd = r) hat (2d+1)!! ≤ (2n)^d binäre Verfeinerungen. ∎

Sei S ≠ T, r ≥ 1 die Zahl der Splits von T, die S fehlen, g_j = #{t = j, s ≥ j+1}. Es ist g_1 = 2r. Mit u_T, d_T und so weiter (Anzahl der Blätter, deren Umfärben erhöht bzw. senkt) sagt (D):
d ≤ 2v und n − u ≤ 4v, in jedem der beiden Bäume mit seiner Änderungszahl v ≥ 1.

**(a) g_{j+1} ≥ ((n−8j−4)/(2j+2))·g_j.** Sei t(x) = j, s(x) ≥ j+1. Färbe ein Blatt um, das t erhöht. Das Ergebnis zählt zu g_{j+1}, wenn s danach ≥ j+2 ist. Für s = j+1 muss auch s steigen, das geht mit
≥ n − 4j − 4(j+1) Blättern. Für s = j+2 darf s nicht fallen: ≥ n − 4j − 2(j+2). Für s ≥ j+3 reichen alle ≥ n − 4j. Jedes Ziel wird höchstens d_T ≤ 2(j+1) mal getroffen. ∎

Wegen R_j ≤ 2n/(j+1) verliert g_j/|A_j| je Schritt höchstens den Faktor (1 − (8j+4)/n)/4. Die Summe der (8j+4)/n für j < k ist 4(k²−1)/n ≤ 1/4. Also

    ḡ := g_k/|A_k| ≥ (3/4)·4^{−(k−1)}·r/(2n−3).                                                      (1)

**(b) N := Σ_{t=k}(k−s)_+ ≤ g_k/7.** Für k = 1 ist N = 0. Sei k ≥ 2 und h_j = #{t = j, s ≥ k}. Wie in (a), mit Zielen in {t = j+1, s ≥ k}: h_j ≤ (2k/(n−6k))·h_{j+1} für j ≤ k−2, und mit Zielen in
{t = k, s ≥ k+1}: h_{k−1} ≤ (2k/(n−8k))·g_k. Wegen n ≥ 16k² + 8k sind die Faktoren ≤ 1/(8k). Nach der gleichen Verteilung ist #{t ≥ k, s ≤ k−1} = #{t ≤ k−1, s ≥ k} = Σ_{j<k} h_j ≤ g_k/(8k−1) (t = 0 heißt s = 0).
Also N ≤ (k−1)·#{t = k, s ≤ k−1} ≤ g_k/7. ∎

**(c) Schluss.** Sei W' = min(W, 1) ≤ W. Für 0 ≤ u ≤ 1 ist e^u − 1 ≤ (e−1)u und 1 − e^{−u} ≥ (1−1/e)u. Also ist für X aus A_k(T)

    E e^{−W'/k} ≤ 1 − (1−1/e)·ḡ/k + (e−1)·N/(k|A_k|) ≤ 1 − (0,63 − 0,25)·ḡ/k ≤ 1 − (3/8)·ḡ/k.

Mit (1) ist P(Σ_j W(X_j) ≤ 0) ≤ (E e^{−W'/k})^m ≤ exp(−m·θ·r/(2n−3)) mit θ = 9/(32k·4^{k−1}). Nach Lemma 1 ist die Summe über alle S höchstens Σ_{r≥1}(2n)^{2r}e^{−mθr/(2n−3)} ≤ Σ_{r≥1}(δ/2)^r ≤ δ,
sobald mθ/(2n−3) ≥ 2 ln(2n) + ln(2/δ). ∎

## 5. Viele getrennte Prüfstellen

**Blöcke.** Solange T und S eine gemeinsame Kirsche haben, wird sie zu einem Blatt („Block“) zusammengefasst. Jeder Block ist in T und S derselbe gewurzelte Teilbaum. Übrig bleiben zwei verschiedene Bäume
𝒯, 𝒮 auf denselben Blöcken, ohne gemeinsame Kirsche, mit mindestens 4 Blöcken. e_𝒯, e_𝒮 ≥ 2 seien ihre Kirschenzahlen, e = max(e_𝒯, e_𝒮).

**Ketten.** Ein Block heißt *tief* in 𝒯, wenn alle inneren Knoten im Abstand ≤ 4 von seinem Knoten genau einen hängenden Block haben. Er sitzt dann mitten in einer Kette mit je 4 Blöcken auf beiden Seiten.
Ein Block heißt *regulär*, wenn er in 𝒯 und 𝒮 tief ist und in beiden dieselben zwei Nachbarblöcke hat. **b = b(S)** sei die Zahl der nicht regulären Blöcke.
Es gibt e_𝒯 Knoten mit zwei hängenden Blöcken und e_𝒯 − 2 mit keinem, also sind höchstens 18e_𝒯 Blöcke nicht tief in 𝒯. Mit b' = Zahl der in beiden tiefen, nicht regulären Blöcke ist

    b ≤ 36e + b'.                                                                                    (2)

> **Lemma 2.** (i) Zu T gibt es höchstens (2n)^{8b} Bäume S mit b(S) = b. (ii) |s − t| ≤ 2b. (iii) Der Abstand von T und S in TBR-Schritten ist höchstens 2b.

**Beweis.** Fasse aufeinanderfolgende reguläre Blöcke zu Läufen zusammen. An beiden Enden eines Laufs sitzt ein nicht regulärer Block der Kette, und jeder solche Block grenzt an höchstens zwei Läufe. Also gibt es höchstens b
Läufe. Läufe und einzelne nicht reguläre Blöcke geben c ≤ 2b Teile Y_1, …, Y_c der Blattmenge. Auf jedem Teil stimmen T und S überein, und in beiden Bäumen sind die aufgespannten Teilbäume verschiedener Teile
disjunkt. Zieht man jeden Teil zusammen, entsteht ein Baum, dessen Blätter Teile sind (nicht jeder Teil ist ein Blatt, Läufe mitten in einer Kette werden Knoten vom Grad 2). Man kann also jeden der Bäume mit c − 1 Schnitten in die Teile zerlegen, in jedem Schritt wird ein Teil abgetrennt, dessen Teilbaum die anderen nicht
trifft. (iii) ist die Beschreibung des TBR-Abstands durch gemeinsame Wälder (Allen/Steel). (ii): Jede Verbindung kostet 0 oder 1, also liegen t und s beide zwischen Σ_i t_{Y_i} und Σ_i t_{Y_i} + c − 1. (i): Es gibt
≤ (2n)^{c−1} Wahlen der Schnitte in T. S entsteht durch Anfügen der Teile in einer Reihenfolge (≤ c! ≤ n^c) mit je ≤ (2n)² Verbindungen. Zusammen ≤ (2n)^{4c}. ∎ (Zu (i) vergleiche Roch/Sly, Claim 5.1.)

**Prüfstelle.** Eine Prüfstelle ist eine Menge N von Blöcken, ein Block j ∈ N und eine Wahl ξ von Nachrichten aus {a, b} für N∖{j}, mit folgender Eigenschaft: Haben die Blöcke in N∖{j} die Nachrichten ξ und
wechselt j von a nach b, dann ändert sich t um eine feste Zahl τ und s um eine feste Zahl σ ≠ τ, **egal, welche Nachrichten (a, b oder ∗) die Blöcke außerhalb von N haben**.

**Erzwingen.** Ein gewurzelter Teilbaum D (von einem Knoten aus in eine Richtung gesehen) wird von einer Blockmenge F ⊂ D *erzwungen*, wenn D die Nachricht a schickt, sobald alle Blöcke in F Nachricht a haben. Regeln: Sind D_1, D_2
erzwungen, dann auch (D_1, D_2). Sind H_1, H_2 erzwungen, dann auch (H_1, (H_2, E)) für jedes E, denn join(join(m, a), a) = a für jede Nachricht m.

> **Lemma 3.** Hat D genau h ≥ 1 Kirschen, wird D von höchstens 3h − 1 Blöcken im Abstand ≤ 2h + 2 von der Wurzel erzwungen. Ein einzelner Block erzwingt sich selbst.

**Beweis.** Induktion. (Block, Block) und (Block, (Block, E)): zwei Blöcke reichen. (D_1, D_2) mit Kirschen in beiden: (3h_1 − 1) + (3h_2 − 1). Bleibt (Block, D') mit D' vom vorigen Typ: ein Block mehr, zusammen ≤ 3h − 1. ∎

Setze **Q = 384**. Eine Richtung heißt *schwer*, wenn sie mehr als Q Kirschen enthält, sonst *leicht*. Ein *Gabelknoten* hat drei schwere Richtungen.

> **Lemma 4.** (i) Ein Baum mit e Kirschen hat höchstens e/Q Gabelknoten. (ii) Gibt es in D im Abstand ≤ 3 von der Wurzel von D keinen Gabelknoten, wird D von höchstens 15Q Blöcken erzwungen, alle im Abstand ≤ 2Q + 6 von der Wurzel.

**Beweis.** (i) Seien h ≥ 1 Gabelknoten gegeben und d(v) ihr Grad im aufgespannten Teilbaum (h = 1: d = 0). Alle Blätter dieses Teilbaums sind Gabelknoten, seine übrigen Knoten haben Grad ≥ 2. Über alle seine Knoten summiert ist
Σ(2 − d) = 2, also **nur über die h Gabelknoten summiert** Σ_v (2 − d(v)) ≥ 2 und Σ_v (3 − d(v)) ≥ h + 2. So viele schwere, paarweise disjunkte Richtungen
zeigen nach außen. Also e > Q(h + 2).
(ii) Ist D leicht, gilt Lemma 3. Sei D = (D_1, D_2) schwer.
*Fall 1, beide leicht:* Lemma 3 für beide. *Fall 2, beide schwer:* Betrachte D_1 = (G_1, G_2). An seiner Wurzel ist die Richtung zurück schwer (sie enthält D_2), also ist G_1 oder G_2 leicht, sagen wir G_1. Ist auch G_2 leicht, sind beide erzwingbar. Sonst ist G_2 = (H_1, H_2), und
aus demselben Grund ist etwa H_1 leicht. Dann erzwingen G_1 und H_1 die Richtung D_1. Genauso D_2. Zusammen vier leichte Teile. *Fall 3, D_1 leicht, D_2 = (E_1, E_2) schwer:* Ist ein E_i leicht, genügen D_1 und E_i (oder beide E). Sind
beide schwer, erzwinge E_1 und E_2 wie in Fall 2, dazu D_1. Zusammen höchstens fünf leichte Teile mit je < 3Q Blöcken. ∎

> **Lemma 5 (Fenster).** Sei i in 𝒯 und 𝒮 tief, mit verschiedenen Nachbarpaaren. N bestehe aus i und den je 4 nächsten Blöcken auf beiden Seiten in 𝒯 und in 𝒮 (|N| ≤ 17). Dann gibt es Nachrichten aus {a, b} für N∖{i}, so dass die bei i ankommende
> Nachricht in 𝒯 und in 𝒮 nicht von außen abhängt und in 𝒯 eine andere ist als in 𝒮. Also ist (N, i) eine Prüfstelle.

**Beweis.** Endliche Rechnung. Ein 𝒮-Platz ist entweder von einem der acht Blöcke des 𝒯-Fensters besetzt oder von einem anderen Block. Das gibt 1.415.075 Zuordnungen mit verschiedenen Nachbarpaaren. `check_windows.cpp` findet zu jeder eine passende
Färbung und probiert dabei alle 9 Paare äußerer Nachrichten. Mit 2 oder 3 statt 4 Blöcken je Seite bleiben 36 bzw. 148 Zuordnungen ohne Färbung (das Programm kann also auch nein sagen). Umfärben von i ändert die Kosten um +1, −1, 0, wenn a, b, ∗ ankommt. ∎

> **Lemma 6.** Es gibt feste Zahlen G und c₁ > 0, so dass es zu allen S ≠ T mindestens p ≥ max(1, c₁·b(S)) paarweise disjunkte Prüfstellen mit je höchstens G Blöcken gibt.

**Beweis.** *Kirschen.* Sei etwa e_𝒯 ≥ e_𝒮 (sonst Rollen tauschen). {i, j} sei eine Kirsche von 𝒯, D die dritte Richtung an ihrem Knoten. In 𝒮 habe der Knoten von j die Richtungen D_1 ∋ i und D_2. Weil {i, j} keine Kirsche von 𝒮 ist, ist D_1 = (E, E') mit
i ∈ E. Gibt es im Abstand ≤ 6 von j in 𝒯 und in 𝒮 keinen Gabelknoten, sind D (in 𝒯), D_2 und E' (in 𝒮) nach Lemma 4 erzwingbar. Alle dafür nötigen Blöcke bekommen a, und i bekommt b. Das widerspricht sich nicht, weil überall dieselbe Farbe a verlangt wird und i und j
in keiner der drei Mengen liegen. In 𝒯 kommt bei j join(b, a) = ∗ an, also τ = 0. In 𝒮 schickt D_1 = (E, E') eine Nachricht join(·, a) ∈ {a, ∗}, also kommt bei j join(·, a) = a an, und σ = 1. Das ist eine Prüfstelle mit höchstens 45Q + 2 Blöcken.
Im Abstand ≤ 6 von einem Knoten liegen höchstens 96 Blätter. Nach Lemma 4 fallen also höchstens 96·(e_𝒯 + e_𝒮)/Q ≤ e/2 Kirschen aus, mindestens e/2 ≥ 1 bleiben.
*Ketten.* Jeder der b' Blöcke gibt nach Lemma 5 eine Prüfstelle.
*Disjunkt.* Jeder Block einer Prüfstelle hat in 𝒯 oder in 𝒮 einen beschränkten Abstand zu ihrem Block j. Also trifft jede Prüfstelle nur beschränkt viele andere, und gieriges Auswählen lässt einen festen Anteil von max(e/2, b') übrig. Mit (2) folgt die Behauptung. ∎ (Gegenstück bei Roch/Sly: Proposition 3.)

## 6. Beweis von Satz 3

Sei n/K ≤ k ≤ n/(3+ε), z = z_k = |A_k|/|A_{k+1}|. Dann ist 1/(2K) ≤ z ≤ 1 − κ mit κ = κ(ε) > 0 für großes n (`../schranke-3k-eps/BEWEIS.md`, (7); für kleineres k/n ist z kleiner). C_1, c_2, … hängen nur von ε und K ab. μ_T(x) = z^{t(x)}/Z_n(z). Wegen der gleichen
Verteilung ist Z_n für alle Bäume gleich. Sei

    B(T, S) = Σ_x √(μ_T(x)μ_S(x)) = Σ_x z^{(s(x)+t(x))/2}/Z_n.

> **Lemma 7.** Bei p disjunkten Prüfstellen mit je ≤ G Blöcken ist B(T, S) ≤ (1 − c_2)^p.

**Beweis.** Für Prüfstelle l sei ι_l das Umfärben des ganzen Blocks j_l. A(x) sei die Menge der l, bei denen die Blöcke in N_l∖{j_l} die Nachrichten ξ_l haben und j_l eine aus {a, b}. A(x) ändert sich nicht unter den ι_l mit l ∈ A(x), diese vertauschen, und auf
der Bahn von x (2^{|A|} Merkmale) sind t und s Summen fester Änderungen τ_l, σ_l. Auf jeder Bahn O ist also

    Σ_{x ∈ O} √(μ_Tμ_S) = √(μ_T(O)μ_S(O))·Π_{l ∈ A} (1 + z^{(τ_l+σ_l)/2})/√((1+z^{τ_l})(1+z^{σ_l})).

Mit u = z^{τ/2}, v = z^{σ/2} ist der Faktor cos(arctan u − arctan v), und wegen τ ≠ σ ∈ {−1, 0, 1} höchstens β = (1+√z)/√(2(1+z)) < 1. Mit Cauchy-Schwarz ist B ≤ (E_T β^{|A|}·E_S β^{|A|})^{1/2}. Unter μ_T hat das Ereignis l ∈ A, gegeben alle Nachrichten außerhalb von N_l,
mindestens Wahrscheinlichkeit (z/4)^G: Eine Nachricht γ ∈ {a, b} eines Blocks mit m Blättern hat Gewicht X_m von 2X_m + Y_m ≤ (2+2z)X_m, und der Rest der Kosten schwankt je Block um höchstens 1. Die N_l sind disjunkt, also E_T β^{|A|} ≤ (1 − (z/4)^G(1−β))^p. Ebenso für S. ∎ (Gegenstück bei Roch/Sly: Lemma 1.)

> **Lemma 8.** Für X gleichverteilt auf A_k(T) ist E z^{W(X)/2} ≤ C_1·B(T, S).

**Beweis.** Sei ν(x) = z^{(s+t)/2}/(Z_n·B). Die linke Seite ist Σ_{t=k} z^{(s−k)/2}/|A_k| = B·ν(t = k)/μ_T(t = k).

*μ_T(t = k) ≥ c/√n.* Mit z = 1/R_k ist μ_T(t=k+h)/μ_T(t=k) = Π_{i<h} R_{k+i}/R_k ≤ e^{−h(h−1)/(2n)}, weil R_{v+1}/R_v ≤ e^{−1/n}, und nach unten genauso. Die Summe über h ist ≤ C√n.

*ν(t = k) ≤ C/√n.* Wende Lemma 3 und 4 auf T und S selbst an, mit Blättern als Blöcken. Beide haben höchstens n/2 Kirschen, also gibt es für mindestens n − 2·96·n/(2Q) ≥ n/2 Blätter j im Abstand ≤ 6 keinen Gabelknoten, weder in T noch in S. Für so ein j erzwinge man in T und in S
beide Richtungen am Knoten von j. Haben diese ≤ 60Q Blätter N_j Farbe a, dann erhöht das Umfärben von j von a nach b sowohl t als auch s um 1. Wie in Lemma 6 bleiben ≥ cn disjunkte solche Stellen. A(x) sei die Menge der Stellen, deren N_j ganz Farbe a hat. Auf einer Bahn der zugehörigen Umfärbungen ist t
unter ν eine Konstante plus eine Binomialzahl mit |A| Versuchen und Erfolgswahrscheinlichkeit z/(1+z). Gegeben alles andere ist j ∈ A mit ν-Wahrscheinlichkeit ≥ (z/2)^{60Q}, weil t und s sich beim Ändern von g Blättern um höchstens g ändern. Also ist |A| ≥ c'n bis auf ein Ereignis der Wahrscheinlichkeit
e^{−c'n}, und kein Wert einer Binomialzahl mit |A| Versuchen hat mehr als C/√|A|. ∎

**Viele Unterschiede.** Nach Lemma 6 bis 8 ist E z^{W/2} ≤ C_1 e^{−c_3 b}. Wähle b₁ so, dass das für b ≥ b₁ höchstens e^{−c_3b/2} ist. Dann ist P(Σ_j W(X_j) ≤ 0) ≤ e^{−c_3bm/2}, und mit Lemma 2 ist die Summe über alle S mit b(S) ≥ b₁ höchstens Σ_b (2n)^{8b}e^{−c_3bm/2} ≤ δ/2 für m ≥ C ln(n/δ).

**Wenige Unterschiede.** Für b < b₁ stört C_1. Es bleiben aber nur ≤ b₁(2n)^{8b₁} Bäume, und |W| ≤ 2b₁.

> **Lemma 9.** Für n ≥ n₀ und alle S mit b(S) < b₁ ist E W(X) ≥ c_4 > 0.

**Beweis.** Sei c_j = #{t ≤ j, s ≥ j+1} = #{t ≥ j+1, s ≤ j}, P_j = Σ_{t=j}(s−j)_+, N_j = Σ_{t=j}(j−s)_+. „Winzig“ heißt ≤ Cn^Ce^{−γn}|A_k|.

*Benutzt wird:* (1+η)c_{j−1} ≤ P_j + winzig und N_j ≤ c_{j−1} + winzig für alle j mit k − C ≤ j ≤ k, mit η = η(ε) > 0. Für n ≤ 5k+2 ist das (U) und (L) aus `../schranke-3k-eps/BEWEIS.md`, 6 und 7. Für n ≥ 5k+3 steht es in `../schranke-5k/BEWEIS.md`, 7 (Beweis von Satz 2 dort, behauptet), mit ε = 1, ohne winzige Terme.

*η hängt nicht von n und k ab.* Für n ≤ 5k+2 ist η die Zahl δ aus `../schranke-3k-eps/BEWEIS.md`, 6, die nur von ε abhängt. Für n ≥ 5k+3 wähle dort δ = 1/4, E = 29 und η = 1/1000. Dann ist δ²E = 29/16 > 7/4 = 1 + 3δ. Für j ≥ 800 und n ≥ 5j+3 ist
ρ_{j+E} = (n−2j−58)/(2j+60) ≥ (3j−55)/(2j+60) ≥ 1,41 > 1,251 = 1 + η + δ, denn der Bruch wächst in j. Und A = (1 + η + 2qδ)/(1 − q) mit q = 1/1,251 ist kleiner als 6,99 < 7,25 = δE. Das sind alle Bedingungen dort.

*Ein Niveau mit vielen Unterschieden.* Nimm eine Prüfstelle N mit g ≤ G Blöcken der Größen m_1, …, m_g (Lemma 6). In der Algebra w² = w + 2z ist w^m = Y_m + X_mw ≤ X_m(2z + w), und ein zusätzliches Blatt verkleinert keinen Koeffizienten der Zählung. Ersetzt man die Blöcke durch einzelne Blätter, folgt

    Z_n ≤ (1+2z)^g · Π_l X_{m_l} · Z_{n − Σm_l + g}.

Rechts zählt Π X_{m_l}·Z die Merkmale, bei denen alle Blöcke von N eine Nachricht aus {a, b} haben. Mit v = k − 1 − g gibt es also ein i ≤ g, so dass mindestens 3^{−g}|A_v| Merkmale in A_{v−i}(T) diese Eigenschaft haben. Färbe in jedem davon Blöcke von N ganz um, bis ξ und an j diejenige Nachricht erreicht ist, für die s ≠ t ist (für eine
der beiden ist es so, denn τ ≠ σ). Jedes Ergebnis kommt höchstens 2^g mal vor, und t ändert sich um höchstens g. Also gibt es ein v' ∈ [k−1−3g, k−1] mit #{t = v', s ≠ v'} ≥ |A_v|/(6^g(2g+1)). Merkmale mit s > t = v' zählen zu c_{v'}, die mit s < t = v' zu c_{v'−1}. Weil z nach unten
beschränkt ist, folgt c_{j₀} ≥ c|A_k| für ein j₀ mit k−2−3g ≤ j₀ ≤ k−1.

*Hinauf bis k − 1.* c_{j+1} ≥ #{t = j+1, s ≥ j+2} ≥ P_{j+1}/(2b₁) ≥ (c_j − winzig)/(2b₁). Nach höchstens 3G+1 Schritten ist c_{k−1} ≥ c'|A_k|.

*Schluss.* |A_k|·E W = P_k − N_k ≥ η·c_{k−1} − winzig ≥ c_4|A_k|. ∎

Nach Hoeffding ist P(Σ_j W(X_j) ≤ 0) ≤ exp(−m c_4²/(8b₁²)), und die Summe über die ≤ b₁(2n)^{8b₁} Bäume ist ≤ δ/2 für m ≥ C ln(n/δ). ∎

## 7. Was nebenbei herauskommt (ebenfalls nur behauptet)

- **T gewinnt deutlich, nicht nur knapp.** Im Bereich von Satz 3 ist E W ≥ c·b(S) für jedes S ≠ T, also Σ_{A_k(T)} s − t ≥ c·b(S)·|A_k|. Für b ≥ b₁ folgt das aus z^{E W/2} ≤ E z^{W/2} (Jensen), sonst aus Lemma 9. Für b ≥ b₁ werden (U) und (L) dabei nicht gebraucht.
- **Zwei Farben messen den TBR-Abstand bis auf einen festen Faktor.** Bei p disjunkten Prüfstellen lässt sich s − t um mindestens p verschieben, also gibt es ein Merkmal x mit |s(x) − t(x)| ≥ p/2. Mit Lemma 2 (iii) und 6 folgt d_TBR(T, S) ≤ C·max_x |l(x, T) − l(x, S)| über Merkmale mit
  zwei Zuständen (dieses Maximum heißt d_2, bei beliebig vielen Zuständen d_MP). Stand der Literatur: Für d_MP ist so eine Ungleichung bekannt (Jones/Kelk/Stougie, arXiv 2004.02298); im Schlusskapitel steht dort,
  es sei unklar, wie viel kleiner d_2 sein kann. Für d_2 beweisen Deen u. a. (arXiv 2211.00378, J. Comput. Syst. Sci. 140 (2024) 103477, Theorem 13) d_TBR ≤ 54·d_2·(log₂ n + 1) und fragen am Schluss, ob der Faktor
  log echt ist (als Frage nach einem linearen Kern, also einer Verkleinerung der Bäume auf Größe O(d_2)). Dempsey u. a. (arXiv 2409.08440, Inf. Process. Lett., doi 10.1016/j.ipl.2025.106572, Abschnitt 6) führen
  den Faktor auf die Lücke zwischen zwei ganzzahligen Programmen zurück und beschränken eine der beiden nötigen Größen (Theorem 4.3), die andere bleibt offen. **Die gefundenen Quellen nennen die Frage also offen, und unsere
  Ungleichung ist nur behauptet. Wir sagen deshalb nicht, dass sie gelöst ist.** Das wäre ein eigenes Ergebnis außerhalb unseres Ziels und braucht vor jeder weiteren Verwendung eine eigene Prüfung. (U) und (L) werden dafür nicht gebraucht, die Rechnung zu Lemma 5 schon.

## 8. Rechenprobe

Numerik ist ein Hinweis, kein Beleg. Ausgaben in `ergebnisse/`.

| Programm | prüft | Ergebnis |
|---|---|---|
| `check_windows.cpp` | Lemma 5, vollständig (Teil des Beweises) | 0 von 1.415.075 Fällen ohne Färbung |
| `check_steps.py` | Formel für \|A_k\|, (ii), (iii) und Blockungleichung (n ≤ 60 bzw. alle Merkmale bis n = 13); Satz 2 (a), (b), (1), (c) mit allen Merkmalen aus A_2 bei n = 80; Lemma 2 (ii); 2506 Kirschen-Prüfstellen | keine Abweichung |
| `check_disjoint_places.py` | Lemma 3 bis 6 zusammen: baut disjunkte Prüfstellen für ganze Baumpaare bis n = 400, prüft unabhängige Verschiebung | keine Abweichung; bei zwei Zufallsbäumen mit 400 Blättern 27 oder 28 Stellen |
| `simulate_all_trees.cpp` | kleinstes m gegen **alle** Bäume, n = 7, 9, 10 | unten |
| `simulate_neighbours.cpp` | dasselbe nur gegen Nachbarbäume, n = 50 bis 800. Das ist eine **Unterschätzung** von m | unten |

Positivkontrolle: Bei k = 1 gibt Satz 1 für 50 % bzw. 90 % Erfolg m = 20 und 39 (n = 7) und m = 33 und 59 (n = 9). Die Simulation gegen alle Bäume findet 20 bis 21 und 39 bis 40, sowie 32 bis 33 und 57 bis 60.

Gegen alle Bäume, k = 2, 90 % Erfolg (300 bzw. 60 Versuche, also grob): n = 9 je nach Baumform m = 106 bis 572, n = 10 m = 89 bis 273.

Gegen Nachbarbäume, 90 % Erfolg, m geteilt durch (n/k)·ln n (Spannweite über drei Baumformen, 100 Versuche):

| | n = 50 | n = 100 | n = 200 | n = 400 | n = 800 |
|---|---|---|---|---|---|
| k = n/100 | | 2,8–3,1 | 2,8–3,0 | 2,6–3,1 | |
| k = n/10 | 5,5–5,8 | 5,2–6,4 | 4,9–6,2 | 5,2–5,8 | 5,0–6,2 |
| k = n/5 | 12,1–16,1 | 12,7–18,1 | 12,7–18,3 | 13,2–17,9 | 11,9–17,2 |
| k = ⌊(n−3)/3⌋ | in keinem Fall bis m = 12·(n/k)·ln n + 200 erreicht | | | | |

Bei festem n/k ändert sich der Wert mit n kaum. Das passt zur Ordnung (n/k)·ln n, auch im offenen Zwischenbereich. Dieselbe Ordnung hat die Schranke von Mossel/Steel (Abschnitt 1), wenn man l ≈ k/(2n) setzt. Das ist nur ein Vergleich: anderes Modell, anderes Verfahren. Für k = n/5 heißt das m ≈ 60 bis 90·ln n, wenigstens gegen Nachbarn.

```
g++ -O2 -std=c++17 -o /tmp/win check_windows.cpp; /tmp/win 2; /tmp/win 3; /tmp/win 4
python3 check_steps.py; python3 check_disjoint_places.py
g++ -O3 -march=native -std=c++17 -o /tmp/sim simulate_all_trees.cpp; /tmp/sim 9 2 300 800 1
g++ -O3 -march=native -std=c++17 -o /tmp/nni simulate_neighbours.cpp; ./run_neighbours.sh /tmp/nni
```

## 9. Was offen ist

1. **Zwischenbereich** k → ∞, k/n → 0. Lemma 7 verliert dort Potenzen von z ≈ k/(2n), weil die Prüfstellen viele Blöcke festlegen. Nötig wäre, dass jede Prüfstelle mit Wahrscheinlichkeit ≥ c·z wirkt. Näheres in `../versuche/stichproben.md`.
2. **Der Rand** n = 3k + 3 und eine brauchbare Zahl C.
3. **Lean.** Satz 1, 2 und 5 stehen in Lean und sind geprüft (`../pruefungen/pr-055.md`), Satz 3 und 4 nicht.
