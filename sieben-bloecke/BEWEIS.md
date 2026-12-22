# T gewinnt gegen jeden Baum mit höchstens sieben gemeinsamen Teilbäumen

**Status: behauptet.** Von einer frischen Sitzung auf Papier und Rechnung geprüft, keine Lücke gefunden (`pruefungen/pr-035.md`), ohne Lean.
Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4 (Auftrag: Behauptung D angreifen).
Rechnergestützt wie `umhaengen/BEWEIS.md`. Nichts davon ist in Lean. **Behauptung D und die ganze Vermutung sind damit nicht bewiesen**, siehe Abschnitt 5.

*Block* heißt: Eine Kante schneidet in T und in S dieselbe Blattmenge ab, und der abgeschnittene **gewurzelte** Teilbaum ist in beiden Bäumen gleich (wie in `nachbarweg/BEWEIS.md`, Abschnitt 1).
Dass nur die Einschränkungen von T und S auf die Blattmenge übereinstimmen, genügt nicht. Zerlegt man die Blattmenge in m Blöcke, so sind T und S zwei Bäume mit denselben m Blöcken als Blättern.

> **Satz C.** Sei k ≥ 1, n ≥ 3k + 3 und S ≠ T. Lässt sich die Blattmenge in höchstens sieben gemeinsame Blöcke von T und S zerlegen, dann ist
> Σ_{x ∈ A_k(T)} l(x,S) > Σ_{x ∈ A_k(T)} l(x,T).

Bisher ging das bis fünf Blöcke (`nachbarweg/BEWEIS.md`). S darf hier mehrere Umhängungen von T entfernt sein, das deckt Satz A aus `umhaengen/BEWEIS.md` nicht ab.
Umgekehrt enthält Satz C den Satz A nicht: Ein einziges weites Umhängen kann beliebig viele Blöcke haben.

## 1. Formel

X_d, Y_d wie in `umhaengen/BEWEIS.md`, Abschnitt 1. Ein Block mit d Blättern gibt Nachricht a, b oder ∗ weiter, gezählt nach Änderungen durch X_d, X_d, Y_d. Für Größen d_1, …, d_m, Summe n, ist

    Δ(z) = Σ_x z^{l(x,T)}(l(x,S) − l(x,T)) = Σ_σ z^{c_T(σ)}·(c_S(σ) − c_T(σ))·Π_i w_{d_i}(σ_i),   w_d = (X_d, X_d, Y_d),

Summe über alle 3^m Nachrichtenmuster σ, c_T und c_S die Kosten in den beiden Bäumen auf den Blöcken. Zu zeigen: [z^k]Δ > 0.

Setze wieder z = −q/(2(1+q)²) und N_d = (1 − q^d)/(1 − q). Dann ist (1+q)^d·w_d = ((1+q)N_d, (1+q)N_d, 1 − N_d) und dz/z = (1−q)/(q(1+q))·dq. Für **n = 3k + 3** folgt

    [z^k]Δ = (−2)^k/(2πi)·∮ G(q)/(q(1+q))^{k+1} dq,
    G(q) = (1−q)/(1+q)³·Σ_σ z^{c_T(σ)}(c_S(σ) − c_T(σ))·Π_i (1+q)^{d_i}w_{d_i}(σ_i),                                       (1)

Weg einmal um 0, nicht um −1. Multipliziert man aus, ist G(q) = Σ_{M ⊆ {1..m}} C_M(q)·q^{Σ_{i∈M} d_i}. **Die C_M hängen nur von den beiden Bäumen auf m Blöcken ab, nicht von k und nicht von den Größen.**

Bei q = −1/2 ist z = 1 und Δ(1) = Σ_x (l(x,S) − l(x,T)) = 0, weil l(·,S) und l(·,T) gleich verteilt sind. Also G(−1/2) = 0.

*Bemerkung.* Dieselbe Formel gilt mit l(x,S) − l(x,S') statt l(x,S) − l(x,T), also auch für den Vergleich in Behauptung D. Die Methode überträgt sich, solange m fest ist.

## 2. Zurückführen

**(a) Gemeinsame Kirschen.** Bilden zwei Blöcke in T und S eine Kirsche, so sind sie zusammen ein Block. Man darf also annehmen, dass T und S auf den Blöcken **keine gemeinsame Kirsche** haben. Dann ist m ≥ 4.
Bei m = 4 sind T und S Nachbarn, und Satz A aus `umhaengen/BEWEIS.md` gilt (Status dort: behauptet). Satz C hängt davon nicht ab: Das Prüfprogramm hat das eine Paar bei m = 4 mit demselben Verfahren
mitgerechnet, k ≤ 13 exakt und k ≥ 14 mit der Abschätzung, und beides hält (`pruefungen/pr-035.md`, Befund 2). Es bleiben m = 5, 6, 7. Bis auf Umbenennen sind das 2, 18 und 146 Paare (T, S) (`pairs.py`).

**(b) n = 3k + 3 genügt.** Induktion nach m und bei festem m nach n. Sei n > 3k + 3. Ist ein d_i ≥ 2, so gilt w_{d_i} = w_{d_i−1} + 2z·w_{d_i−2} mit w_0 = (0, 0, 1), also
[z^k]Δ(d_i) = [z^k]Δ(d_i−1) + 2[z^{k−1}]Δ(d_i−2). Der erste Term ist nach Induktion positiv (n − 1 ≥ 3k + 3). Der zweite ist ≥ 0: n − 2 ≥ 3(k−1) + 3, bei k = 1 zählt er nur konstante Merkmale und ist 0,
und bei d_i = 2 fällt der Block weg (Nachricht ∗ ändert nichts), es bleiben zwei Bäume auf m − 1 Blöcken, die gleich sein können. Sind alle d_i = 1, so ist n = m ≤ 7, und n > 3k + 3 geht nur bei m = 7, k = 1. Das
ist direkt gerechnet (`finite.cpp`, kleinster Wert 4).

**(c) k ≤ 13** bei n = 3k + 3 ist für alle Paare und alle Größen exakt mit ganzen Zahlen gerechnet (`finite.cpp`). Ab jetzt ist **k ≥ 14**.

## 3. Die Abschätzung

Der Weg in (1) geht von −1/2 + 0,54i gerade nach −1/2 − 0,54i, dann über 0,1 − 0,55i nach 1/2 und gespiegelt zurück. Auf dem geraden Stück ist q(1+q) = −(1/4 + y²) reell, also

    [z^k]Δ ≥ (2^k/2π)·( ∫_{−0,54}^{0,54} Re G(−1/2+iy)·(1/4+y²)^{−k−1} dy − R ),                                           (2)

R ist das Integral von |G|/|q(1+q)|^{k+1} über den Rest des Wegs. `kernel.cpp` zeigt für jedes der 166 Paare und **alle** Blockgrößen mit Summe ≥ 45 (= 3·14 + 3):

- **small:** Re G(−1/2+iy) ≥ y²/2 für 0 ≤ y ≤ 0,13.
- **middle:** Re G(−1/2+iy) ≥ y²/2 für 0,13 ≤ y ≤ 0,4, und Re G(−1/2+iy) ≥ 0 für 0,4 ≤ y ≤ 0,54.
- **tail:** R < M(k) := 2∫_0^{0,4} (y²/2)(1/4+y²)^{−k−1} dy für alle k ≥ 14.

Damit ist die Klammer in (2) positiv, also Satz C bewiesen. ∎

**Wie das Programm alle Größen auf einmal erfasst.** Gerechnet wird mit Kreisscheiben (Mittelpunkt und Radius), die Zellbreite, Rundung und unbekannte Größen einschließen. G hängt von d_i nur über q^{d_i} ab. Zu jedem d gibt es eine Scheibe,
die q^e für alle e ≥ d enthält. Das Programm geht die Blöcke der Reihe nach durch: Reicht die Schranke für „Block i hat mindestens d Blätter, alle späteren beliebig“, ist der Zweig fertig. Sonst wird d einzeln behandelt und d + 1
versucht, bis d = 16. Größere Blöcke bilden eine Klasse.

*Zellen.* q liegt in einer Zelle −1/2 + i(y_0 ± r). Die Werte an der Mitte werden ohne Zellbreite gerechnet, die Abweichung mit dem Satz von Taylor abgeschätzt, das Restglied über die ganze Zelle.

*small.* G(−1/2) = 0, und Re G ist gerade in y. Auf 52 Zellen wird die halbe zweite Ableitung von Re G nach unten beschränkt und E(y) = Re G − y²/2 mit E(0) = E'(0) = 0 daraus im schlechtesten Fall aufsummiert. In jeder Zelle ist diese untere
Schranke eine Parabel. Ist sie nach unten offen, genügen die Endpunkte, sonst zusätzlich die Tangente am linken Ende. Die zweite Ableitung selbst darf also negativ werden.

*tail.* |G| ≤ Σ_M |C_M|·|q|^{|M|}, unabhängig von den Größen. Gerechnet für k = 14. Von k nach k+1 ändert sich R, in Einheiten von 4^{k+1}, höchstens um den Faktor max 1/(4|q(1+q)|) ≤ 0,464 und M um einen Faktor, der mit k wächst
(Cauchy–Schwarz) und bei k = 14 mindestens 0,901 ist.

| m | Paare | M(14)/4^15 ≥ | R/4^15 ≤ | kleinster Wert bei k = 13, n = 42 |
|---|---|---|---|---|
| 5 | 2 | 1,08·10⁻³ | 0,06·10⁻³ | 2.556.051.456 |
| 6 | 18 | 1,08·10⁻³ | 0,22·10⁻³ | 2.892.095.488 |
| 7 | 146 | 1,08·10⁻³ | 0,64·10⁻³ | 1.772.830.720 |

Zum Vergleich: Der knappste Nachbarbaum hat bei k = 13 den Wert 852.017.152.

## 4. Eine Umformung, die für alle Bäume gilt

**Lemma H.** Für beliebige T, S ist Δ(z) = (1 − z)·H(z), H hat nur nichtnegative Koeffizienten, und H(1) = ½·Σ_x (l(x,S) − l(x,T))².

*Beweis.* Schreibe t = l(x,T), u = l(x,S) − t. Weil l(·,S) und l(·,T) gleich verteilt sind, ist Σ_x z^t(z^u − 1) = 0. Also Δ = Σ_x z^t·(u + (1 − z^u)/(z − 1)) = (1 − z)·Σ_x z^t·(z^u − 1 − u(z−1))/(z−1)².
Für u ≥ 0 ist der Bruch Σ_{i=0}^{u−2} (u−1−i)z^i. Für u = −v < 0 ist z^t mal Bruch gleich z^{t−v}·Σ_{i=0}^{v−1}(i+1)z^i. Beides hat nichtnegative Koeffizienten, die Werte bei z = 1 sind u(u−1)/2 und v(v+1)/2.
Die Summe ist ½Σ(u² − u) = ½Σu², weil Σu = 0. ∎

Die Vermutung sagt also genau: **Die Koeffizienten von H wachsen von k − 1 nach k, solange n ≥ 3k + 3 ist.** Das verallgemeinert die Formel für Zerschneiden und neu Verbinden aus `versuche/nachbarweg.md` auf beliebige Paare.

## 5. Was für Behauptung D und die ganze Vermutung fehlt

Der Beweis behandelt endlich viele Baumpaare je Blockzahl. Für jede weitere feste Blockzahl kann man ihn wiederholen, falls die Schranken dort halten. Ein Beweis für alle Bäume entsteht so nicht:

1. **Kein gleichmäßiges Argument in m.** In `umhaengen/BEWEIS.md` schrumpfen die Produkte mit jedem weiteren Teil, deshalb genügten endlich viele Fälle. Hier fehlt das: T und S sind auf den Blöcken beliebig, und G zerfällt nicht in Produkte.
   Die Zahl der Paare wächst schneller als exponentiell (m = 8: 2.237).
2. **Der Rest R wächst mit m** (Tabelle), die Hauptschranke nicht. Mit mehr Blöcken beginnt der Bereich der großen k also später.
3. **Für D ist es schwerer als für Satz C.** Der Gewinn durch ein Umhängen kann nach PR 29 bei wachsender Blockzahl kleiner werden (Familie „Leiter“, etwa 0,025), obwohl S sehr viel schlechter als T ist. Der Abstand zu T selbst bleibt in
   allen Fällen, die ich gerechnet habe, mindestens so groß wie beim knappsten Nachbarn. Für die Vermutung reicht der Vergleich mit T, D ist nur einer der möglichen Wege.

Mit dem knappsten Nachbarn als Einheit (k → ∞, alle Blöcke zwei Blätter bis auf einen sehr großen) ist der kleinste Abstand zu T ohne gemeinsame Kirsche 3,00 bei fünf, 3,47 bei sechs, 2,06 bei sieben und 2,03 bei acht Blöcken. Das ist nur gerechnet und gilt
nur für diese Größen. Er wächst also nicht mit der Blockzahl. Ab sieben Blöcken gehört er zu zwei fast unabhängigen Umbauten an verschiedenen Enden von T, deren Abstände sich ungefähr addieren.

## 6. Was ein Prüfer besonders ansehen sollte

1. Formel (1): Exponent von (1+q), Vorzeichen, Weg. `selftest.py` vergleicht sie exakt mit direktem Auszählen aller Merkmale bis n = 11.
2. Abschnitt 2 (b): Wegfall eines Blocks und Induktion.
3. `kernel.cpp`: Sind die Radien obere Schranken (Zuschlag 10^−14 je Schritt statt gerichteter Rundung)? Stimmen `lower` (Taylor) und `enough` (Aufsummieren)?
4. `pairs.py`: Fehlt kein Paar? Die Liste stützt sich auf `nachbarweg/blocklib.py`.

## 7. Wiederholen

```
cd sieben-bloecke
./run_all.sh 5 6        # etwa 25 s
./run_all.sh 7          # etwa 5 min auf 4 Kernen
```
Nötig sind g++ mit OpenMP, Python 3 und numpy. Ausgaben in `ergebnisse/`.
