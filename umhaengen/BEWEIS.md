# T gewinnt gegen jeden Baum, der durch einmaliges Umhängen entsteht

**Status: behauptet.** Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4 (Teilfrage A aus `nachbarweg/BEWEIS.md`, Abschnitt 6).
Eine frische, unbeteiligte Sitzung hat Text und Rechnung geprüft und keine Lücke gefunden (`pruefungen/pr-027.md`).
Satz A ist inzwischen in Lean geprüft, mit einem anderen Beweis (`LEAN.md`, Urteil in `../pruefungen/pr-080.md`). Der Papierbeweis hier bleibt behauptet.
Der Beweis ist rechnergestützt: Zwei Abschätzungen (Lemma K und T) und die Fälle k ≤ 19 stehen auf Programmen in diesem Ordner. Dieser Beweisweg ist nicht in Lean.

> **Satz A.** Sei k ≥ 1 und n ≥ 3k + 3. Entsteht S ≠ T aus dem binären Baum T, indem man einen Teilbaum abschneidet und irgendwo anders ansetzt, dann ist
> Σ_{x ∈ A_k(T)} l(x,S) > Σ_{x ∈ A_k(T)} l(x,T).

Der Satz sagt nichts über Bäume S, die weiter als ein Umhängen von T entfernt sind. Was zur ganzen Vermutung fehlt, steht in Abschnitt 7.

**Vorarbeit.** Formel (6) und die Polynome stammen aus `nachbarweg/BEWEIS.md`. Die Nachbarbäume (drei Teile) hat Vu-Le behandelt, siehe die Quellenangabe dort.
Die Fälle mit drei und vier Teilen folgen auch aus dem Satz dort. Der Beweis hier benutzt das nicht.

**Verwandt.** Vu-Le, `steel2006.1-short-edges-tbr` (<https://github.com/vltanh/phylogenetics-open-questions>, Commit a657f5fb, Apache 2.0, nicht begutachtet),
geht ebenfalls den Weg entlang und rechnet mit Fitch-Mengen, aber in einem anderen Modell (zufällige Änderungen je Kante). Unser Satz folgt daraus nicht.
Gelesen wurden dort README und der größere Teil des Manuskripts. Schon M. A. Steel, Dissertation, Massey University 1989, Theorem 7.28 (S. 144–145), vergleicht einen speziellen Baum
mit einem Nachbarbaum über Fitch-Mengen, ebenfalls bei zufälligen Änderungen je Kante.

**Neuheit.** Den Satz für weites Umhängen und Formel (7) für mehr als drei Teile haben wir nach unserer Suche nirgends gefunden. Steels Arbeit von 1993 ist ganz
gelesen, seine Dissertation von 1989 nur in den einschlägigen Kapiteln, der Rest nach Stichworten bei schlechter Texterkennung. Lücken: dieser Rest, MathSciNet und Google Scholar
(`literatur/2026-12-22-literaturwache-3k-eps.md`, Abschnitt 2a).

## 1. Bezeichnungen

Δ(z) = Σ_x z^{l(x,T)}(l(x,S) − l(x,T)), [z^k] ist der Koeffizient bei z^k. Zu zeigen ist [z^k]Δ > 0.

- X_1 = X_2 = 1, X_{d+1} = X_d + 2zX_{d−1}, und Y_d = 2zX_{d−1} für d ≥ 2, Y_1 = 0. Also X_d + Y_d = X_{d+1}. Zusätzlich X_0 = 0, Y_0 = 1.
  Es ist [z^i]X_d = 2^i·C(d−1−i, i) und X_d(1) = (2^d − (−1)^d)/3.
- Der umgehängte Teil hat B Blätter. Der Weg von der alten zur neuen Stelle trägt Teilbäume der Größen d_0, …, d_l, m = l + 1 Teile, A = Σd_i, n = A + B.
  Bei m ≤ 2 ist S = T. Also ist m ≥ 3.
- J sei ein Symbol mit J² = z. Für d = (d_1, …, d_m) schreibe Π(Y_{d_i} + X_{d_i}J) = δ + (γ/z)J. Das sind δ und γ aus (6): δ' = δY + γX, γ' = γY + zδX.
- Π(d) = Π X_{d_i+1}, V(d) = Π − γ − δ, P_A = X_{A+1} − 2zX_A und **Φ(d) = P_A − Π(d) + 2γ(d)**.

Alle diese Größen hängen nur von der Multimenge der d_i ab. Ein Teil der Größe 0 ändert nichts (X_1 = 1, Y_0 + X_0J = 1).

## 2. Die geschlossene Form (7): Δ = X_B·Φ(d)

(6) lautet Δ = 2z(1−z)·X_B·Σ_{i=0}^{l−2} U(d_0..d_i)·X_{d_{i+1}}·X_{d_{i+2}+…+d_l}.

**(a) (1−z)U = V.** Nach (6) gilt für W = (1−z)U: W(∅) = 0 und W' = W(X+Y) + (1−z)Xδ. Für V gilt V(∅) = 1 − 0 − 1 = 0 und
V' = Π(X+Y) − (γY + zδX) − (δY + γX) = (Π − γ − δ)(X+Y) + (1−z)δX. Das ist dieselbe Rekursion.

**(b) Zerlegen eines Teils.** Für Teile a, b ≥ 1 und eine Restfamilie r gilt

    Φ(a, b, r) − Φ(a+b, r) = 2z·X_aX_b·V(r).                                                                  (1)

Aus X_{a+b+1} = X_{a+1}X_{b+1} + 2zX_aX_b folgt Π(a+b, r) − Π(a, b, r) = 2zX_aX_bΠ(r). Aus X_{a+b} = X_aX_b + X_aY_b + Y_aX_b und Y_{a+b} = Y_aY_b + 2zX_aX_b folgt
(Y_{a+b} + X_{a+b}J) − (Y_a + X_aJ)(Y_b + X_bJ) = X_aX_b(z + J). Mal δ + (γ/z)J gibt als Änderung von γ den Wert X_aX_b(zδ + zγ). Zusammen: 2zX_aX_b(Π − γ − δ)(r).

**(c)** Φ(A) = X_{A+1} − 2zX_A − X_{A+1} + 2zX_A = 0 für einen einzelnen Teil, und mit (1) auch Φ(a, b) = 0, weil V(∅) = 0. Fasse in (d_0, …, d_l) erst die letzten beiden Teile
zusammen, dann die letzten beiden des Ergebnisses und so fort. Die Summe von (1) über diese Schritte ist genau (6) ohne X_B. ∎

## 3. Zurückführen auf den Rand

**Rekursion.** Jedes Φ(d) erfüllt als Funktion eines einzelnen Teils f(d) = f(d−1) + 2zf(d−2) für d ≥ 2, denn X, Y und X_{·+1} tun es, und P_A als Funktion von A auch.

**Satz B.** Für k ≥ 1, m ≥ 3 und A ≥ 3k + 1 ist [z^k]Φ(d) > 0.

**(a) Satz B folgt aus dem Fall A = 3k + 1.** Induktion nach A, sei A ≥ 3k + 2. Gibt es ein d_i ≥ 2, so ist [z^k]Φ(d) = [z^k]Φ(…, d_i−1, …) + 2[z^{k−1}]Φ(…, d_i−2, …). Der erste
Term ist nach Induktion positiv. Der zweite ist ≥ 0: A − 2 ≥ 3(k−1) + 1, bei k = 1 ist er 0, und mit nur noch zwei Teilen ist Φ = 0. Sind alle d_i = 1, so ist γ = 0 oder z^{(A+1)/2}
und Π = 1, also [z^k]Φ ≥ [z^k]P_A = 2^k(C(A−k, k) − C(A−k, k−1)) > 0 wegen A ≥ 3k.

**(b) Satz A folgt aus Satz B, wenn B ≤ 2 oder ein d_i ≥ 2 ist.** Für B ≤ 2 ist X_B = 1 und A ≥ 3k + 1. Sei B ≥ 3 und d_1 ≥ 2. Für jede Lösung f der Rekursion auf d ≥ 0 gilt

    X_B·f(d) = f(d+B−2) + 4z²·X_{B−2}·f(d−2)      (B, d ≥ 2).                                                  (2)

Es genügt, das für f = X (Identität von Vu-Le) und f = Y nachzurechnen, die Lösungen mit Startwerten (0,1) und (1,0). Für Y: Y_d = 2zX_{d−1}, Fall d = 2 ist
2zX_B = 2zX_{B−1} + 4z²X_{B−2}. Also X_BΦ(d) = Φ(d_1+B−2, …) + 4z²X_{B−2}Φ(d_1−2, …). Der erste Term hat Gesamtgröße n − 2 ≥ 3k + 1 und ist nach Satz B positiv. Der zweite trägt
4[z^{k−2}]X_{B−2}Φ(d_1−2, …) bei, mit n − 4 ≥ 3(k−2) + 5. Er ist ≥ 0, per Induktion nach B. (Sind dort alle Teile 1, greift (c), das unabhängig bewiesen wird. Bei
k − 2 ≤ 0, B − 2 = 0 oder höchstens zwei Teilen ist er 0.)

**(c) Alle d_i = 1, B ≥ 3.** [z^k]X_BΦ(1^A) =: g(B, k) erfüllt g(B, k) = g(B−1, k) + 2g(B−2, k−1). Wie in (a) genügt n = 3k + 3, denn bei B ≤ 2 greift Satz B.

Es bleiben zwei Randfälle:
**(R1)** m ≥ 3, A = 3k + 1: [z^k]Φ(d) > 0. **(R2)** A ≥ 3, B ≥ 3, A + B = 3k + 3: [z^k]X_BΦ(1^A) > 0.

**k ≤ 19:** beide exakt mit ganzen Zahlen durchgezählt (`finite_check.py`, zusammen 1,9 Millionen Multimengen). Ab jetzt ist **k ≥ 20**.

## 4. Sehr viele Teile

Sei P = [z^k]P_{3k+1} = 2^{k+1}·C(2k+1, k)/(k+2).

**(R1)** Wegen γ ≥ 0 ist [z^k]Φ ≥ P − [z^k]Π ≥ P − Π(1). Aus X_{d+1}(1) ≤ (3/4)·2^d folgt Π(1) ≤ (3/4)^m·2^{3k+1}. Sei m(k) das kleinste m mit (3/4)^m·2^{3k+1} < P. Für m ≥ m(k) ist (R1) bewiesen.

**(R2)** Mehrfaches Anwenden von (2) auf X_BP_A gibt Terme 4^i z^{2i}P_{n−2−4i} und einen Endterm. Mit j = k − 2i ist n − 2 − 4i = 3j + 1 + 2i, also sind die Beiträge aller P_N ≥ 0, der erste ist P. Das Ende
ist 0 (B aufgebraucht, X_0), 4^s z^{2s}P_N mit N = 3(k−2s) + 2 + 2s (X_1, Beitrag ≥ 0), 4^s z^{2s}X_b (Beitrag ≥ 0) oder 4^s z^{2s}X_b(1−2z) mit 2s = A − 1, b = B − A + 1. Der letzte Beitrag ist
≥ −2·2^{A−1}·X_b(1) ≥ −2^B. Mit [z^k]X_B ≤ 2^{B−1} folgt [z^k]X_BΦ(1^A) ≥ P − 1,5·2^B. Sei a(k) das kleinste A mit 1,5·2^{3k+3−A} < P. Für A ≥ a(k) ist (R2) bewiesen.

P/2^{3k+1} ändert sich von k nach k+1 um den Faktor (2k+3)/(2k+6) ≥ 3/4. Also wachsen m(k) und a(k) je Schritt höchstens um 1. Es ist m(20) = 16, a(20) = 10.

## 5. Integralformel

Setze z = −q/(2(1+q)²), nahe q = 0 umkehrbar, und N_d = 1 + q + … + q^{d−1}. Dann ist X_d = N_d/(1+q)^{d−1} (Rekursion nachrechnen) und Y_d = −qN_{d−1}/(1+q)^d = (1−N_d)/(1+q)^d.
Sei H = (1+q)·J, also H² = (1+q)²z = −q/2, und Π(1 − N_{d_i} + N_{d_i}H) = δ̂ + ηH. Dann ist (1+q)^A·2γ = −qη/(1+q), und mit dz/z = (1−q)/(q(1+q))·dq folgt für A = 3k + 1

    [z^k](Π − 2γ) = (−2)^k/(2πi)·∮ w(q)/((1+q)²·(q(1+q))^{k+1}) dq,   w = (1−q)·( (1+q)·Π N_{d_i+1} + qη ).           (3)

Der Integrationsweg läuft einmal um 0 und nicht um −1. Ebenso ist P = (−2)^k/(2πi)·∮ (1+2q)/((1+q)²(q(1+q))^{k+1}) dq. Die Terme mit q^{A+1} fallen weg, weil A > k.

Auf q = −1/2 + iy ist q(1+q) = −(1/4 + y²) reell. Führe den Weg von −1/2 + iY_0 gerade hinunter nach −1/2 − iY_0 und dann rechts um 0 herum zurück. Mit

    G(q) = (1 + 2q − w(q))/(1+q)²

ist der Realteil des P-Integranden 2y²/(1/4+y²)² ≥ 0. P selbst ist das Integral über die ganze Gerade, also

    [z^k]Φ(d) ≥ (2^k/2π)·( ∫_{−Y_0}^{Y_0} Re G(−1/2+iy)·(1/4+y²)^{−k−1} dy − R ),                             (4)

wobei R das Integral des Betrags von w/((1+q)²(q(1+q))^{k+1}) über den rechten Wegteil ist. Der Gewinn: **G hängt nicht von k ab.**

An der Stelle q = −1/2 ist H = 1/2 und 1 − N_d + N_d/2 = N_{d+1}, 1 − N_d − N_d/2 = (−1/2)^d. Daraus folgt G(−1/2) = −3·(−1/2)^A.

**Für (R2)** gibt dieselbe Rechnung mit X_B = N_B/(1+q)^{B−1} statt G die Funktion

    F_A(q) = ( 1 + 2q − 2q^{A+1} − q^{A+2} − (1−q)((1+q)^{A+1} + qη_A) ) / ((1−q)(1+q)³),

η_A = (−q/2)^{(A−1)/2} für ungerades A, sonst 0. Hier ist N_B durch 1/(1−q) ersetzt, das ändert wegen B > k nichts. Es ist F_A(−1/2) = 0. In (4) steht dann überall F_A, und R enthält ganz F_A.

## 6. Die beiden Abschätzungen

Y_0 = 0,54, Y_1 = 0,1, C = 1/8.

**Lemma K** (`kernel_check.py`). Für alle Multimengen mit m ≥ 5 Teilen, für alle mit m = 3 oder 4 und größtem Teil ≥ 15 und für alle F_A mit A ≥ 3 gilt

- für 0 ≤ y ≤ Y_1: d²/dy² Re G(−1/2+iy) ≥ 2C, also Re G(−1/2+iy) ≥ G(−1/2) + C·y² (gerade Funktion in y),
- für Y_1 ≤ y ≤ Y_0: Re G(−1/2+iy) ≥ C·y².

*So prüft das Programm unendlich viele Fälle.* Das y-Intervall wird in kleine Zellen zerlegt. Gerechnet wird mit Kreisscheiben: Jede Zahl ist ein Mittelpunkt mit einem Radius, der Zellbreite und Rundung einschließt.
Teile der Größe 1 bis 14 werden einzeln behandelt, alle größeren als eine Klasse, denn N_d unterscheidet sich von 1/(1−q) um höchstens |q|^d/|1−q|. Die Multimengen werden Teil für Teil aufgebaut. Alle Faktoren
N_{d+1}, 1 − N_d ± N_dH sind auf den Zellen kleiner als 0,98. Sobald die Schranke für **jede** Fortsetzung durch beliebig viele weitere Teile reicht, endet der Zweig. Das geschieht überall nach
höchstens 13 Teilen. Die kleinste gefundene Konstante ist 2,1 für m ≥ 5 und 0,18 für m = 3, 4 (nötig 0,125).

**Lemma T** (`tail_check.py`). Für k ≥ 20 und 3 ≤ m < m(k) bzw. 3 ≤ A < a(k) ist R kleiner als M(k) − 3·2^{−3k−1}·2Y_1·4^{k+1}, mit M(k) = 2∫_0^{Y_0} C·y²·(1/4+y²)^{−k−1} dy.
Der rechte Weg geht von −1/2 + 0,54i über 0,1 + 0,55i nach 1/2 und gespiegelt zurück.

*Beweis.* Für k = 20 gerechnet: R ist höchstens 4 % von M. Der Schritt k → k+1 vergrößert m(k), a(k) höchstens um 1. Auf jedem Wegstück ändert er die Schranke für R, in Einheiten von 4^{k+1}, höchstens um den Faktor
max(1, ϱ)/(4|q(1+q)|) ≤ 0,686, wobei ϱ die Faktoren N_{d+1}, 1 − N_d ± N_dH und 1+q beschränkt. In denselben Einheiten ist M(k+1)/M(k) wachsend in k (Cauchy–Schwarz) und bei k = 20 mindestens 0,927. Der Term
mit 3·2^{−3k−1} schrumpft um den Faktor 1/8. ∎

**Schluss.** Sei k ≥ 20. In (R1) ist entweder m ≥ m(k) (Abschnitt 4), oder Lemma K gilt: Bei m ≤ 4 ist der größte Teil mindestens 61/4 > 15. Mit |G(−1/2)| = 3·2^{−3k−1} ist die Klammer in (4)
mindestens M(k) − 3·2^{−3k−1}·2Y_1·4^{k+1} − R > 0. (R2) geht genauso mit F_A, dort ist B = 3k + 3 − A > k. Mit Abschnitt 3 folgt Satz A. ∎

## 7. Reicht das für die ganze Vermutung? Nein

Behauptung D (`versuche/nachbarweg.md`): Für n ≥ 3k + 3 hat jedes S ≠ T durch einmaliges Umhängen einen Baum S' mit kleinerer Summe über A_k(T). Aus D folgt die Vermutung.

**Für k = 1 ist D bekannt:** E. Urheim, E. Ford, K. St. John, *Characterizing local optima for maximum parsimony*, Bull. Math. Biol. 78 (2016) 1058–1075, Theorem 2.
Passen Merkmale ohne Mehrfachänderung auf genau einen binären Baum, dann hat jeder andere Baum durch ein Umhängen einen Nachbarn mit kleinerer Summe. A_1(T) erfüllt die Voraussetzung
(eigene Folgerung). Für k ≥ 2 sagt die Arbeit nichts. Gelesen wurde die Autorenfassung in Auszügen, nicht die Druckfassung (`literatur/2026-12-22-literaturwache-3k-eps.md`, Abschnitte 3 und 5).

**Warum Satz A dafür nicht genügt.** Satz A vergleicht S mit T, und die Merkmale kommen aus A_k(T). In D vergleicht man S mit S', die Merkmale kommen aber aus A_k(T) für einen dritten, vielleicht weit entfernten Baum T.
Satz A auf das Paar (S, S') angewandt sagt nur etwas über A_k(S'), also über die falschen Merkmale. Auch die Rechnung überträgt sich nicht: (6) braucht, dass T selbst entlang des Wegs D_0, …, D_l gebaut ist.
Nur dann zerfällt die Zählung in ein Produkt der X_{d_i}, Y_{d_i}. Satz A liefert D genau für die S, die einen Schritt von T entfernt sind (S' = T).

**Naheliegende Regel, die fällt.** „Ein Umhängen, das S näher an T bringt (weniger nötige Umhängeschritte), senkt die Summe.“ Dann wäre Satz A der letzte Schritt einer Kette. `check_distance_rule.py` testet, ob es immer mindestens
einen solchen Schritt gibt: ja für 5 und 6 Teilbäume (n, k) = (9,2), (12,3), (15,4) und für 7 Teilbäume bei (9,2), (15,4), (18,5). **Nein bei 7 Teilbäumen, n = 12, k = 3**, in 4 von 103.590 Paaren mit Abstand 2:
T = ((((((0,2),3),4),5),6),1), S = (((3,1),6),(4,(2,(0,5)))), Größen (2,2,2,1,2,1,2). Die Summe für S liegt 118 über der von T. Die beiden Bäume, die von S und T je einen Schritt entfernt sind, liegen bei 122. Mit einem zweiten Programm
nachgezählt (`verify_distance_counterexample.py`). D selbst fällt hier nicht: Ein anderes Umhängen gibt 94.

Ein Beweis von D braucht also eine Regel für S', die nicht am Abstand zu T hängt, und eine Zählung für Paare (S, S') mit fremdem T. Beides habe ich nicht.

## 8. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 3 (b) und (c): sind alle Sonderfälle abgedeckt (Teile der Größe 0, 1, 2)?
2. Formel (3) und (4): Vorzeichen, Weg, weggelassene Terme. `selftest.py` prüft die Koeffizientenformel exakt für alle Fälle bis k = 6.
3. `balls.py` und `kernel_check.py`: sind die Radien wirklich obere Schranken? Gerechnet wird mit gewöhnlichen Gleitkommazahlen und einem Zuschlag von 10^−14 je Schritt, nicht mit gerichteter Rundung. Die Abstände in Lemma K
   sind viel größer als dieser Fehler. Eine zweite, unabhängig geschriebene Rechnung wäre trotzdem sinnvoll.

## 9. Wiederholen

```
cd umhaengen
python3 kernel_check.py            # Lemma K, etwa 20 s
python3 tail_check.py              # Lemma T, etwa 10 s
python3 finite_check.py 19         # k <= 19 exakt, etwa 15 s
python3 selftest.py                # Formeln (1), (2), (3), (7) und die Kreisscheiben, etwa 10 s
python3 check_distance_rule.py 7 12 3
python3 verify_distance_counterexample.py
```
Nötig sind Python 3 und numpy. Zeiten für 4 Kerne. Ausgaben liegen in `ergebnisse/`.
