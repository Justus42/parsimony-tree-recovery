# Freie Ideensuche zur ganzen Vermutung

Stand 23.12.2026. Verfasst von einer KI-Sitzung (Claude Code) im Auftrag von Justus, ohne Vorarbeit im Projekt, Stand `main` 2fe920d.
**Nicht gegengelesen, kein Mathematiker hat etwas davon geprüft, nichts steht in Lean.** Statuswörter wie im Protokoll:
„behauptet“ heißt, es steht ein kurzer Handbeweis da und die Aussage ist exakt nachgerechnet. „Vermutet“ heißt nur gerechnet.

Auftrag: eine neue Beweisidee, ein Beweis oder ein Gegenbeispiel, Weg frei.

## 0. Kurz

- **Kein Beweis, kein Gegenbeispiel.** Für kein neues n und k ist die Vermutung entschieden.
- **Eine Idee, die das Hindernis wirklich umgeht, habe ich nicht gefunden.** Sechs eigene Ansätze habe ich bis zu einem Test getrieben,
  alle sechs sind gefallen (Abschnitt 5 und `../versuche/freie-ideensuche.md`).
- **Neu und brauchbar** sind drei Dinge:
  1. fünf exakte Umformungen (Abschnitt 2, behauptet). Die wichtigste: Am Rand ist k·D_k genau ein Koeffizient von
     G = (1+2z)H′ − (n−5)H, und M sagt genau G(1) ≥ 0.
  2. eine neue Vermutung, der **Binomialvergleich BV** (Abschnitt 3, vermutet). Sie enthält Fischers Vermutung als oberste Stufe (genau am Rand mit „≥“ statt „>“),
     gibt im Bereich eine untere Schranke für den Vorsprung und sagt als erste Aussage etwas über n = 3k + 2, also über genau
     die Größe, zu der der kleinere Fall bisher schweigt. Kein Verstoß in allen Paaren bis 10 Blätter, allen Größenmustern von
     Nachbarbäumen bis 60 Blätter und den bekannten harten Paaren.
  3. ein Grund, warum der Weg über BV und über jede andere Aussage mit Bereichsgrenze die Induktion **nicht** schließt
     (Abschnitt 4). Das spart Folgeaufträge.
- **Schnellster Test gegen BV:** Abschnitt 6.

## 1. Bezeichnungen

T ≠ S sind binäre Bäume auf denselben n Blättern, t = l(x,T), s = l(x,S), W = s − t. Summen laufen über alle 2ⁿ Färbungen x.

```
D_k = Σ_{t = k} (s − t)        Δ(z) = Σ_k D_k zᵏ        h_j = D_0 + … + D_j = Σ_{t ≤ j} (s − t)        H(z) = Σ_j h_j zʲ = Δ/(1 − z)
```

h_j ≥ 0 ist Lemma H des Repos. FV ist Fischers Vermutung: D_k > 0 für 1 ≤ k ≤ (n − 3)/3, also „h wächst bis zur Stufe k“.
A(T,S;k,a) = `[zᵏ](1+2z)ᵃΔ`, „Bereich“ heißt n + 2a ≥ 3k + 3, Λ = Σ (−3t² + (2n−7)t)·W, M heißt Λ ≥ 0, alles wie in
`../lageanalyse/BERICHT.md`.

## 2. Exakte Umformungen (behauptet)

Nachgerechnet mit `check_identities.py`: (U1) bis (U3) an 60 Zufallspaaren mit 7 bis 11 Blättern, (U4) an 25 Bäumen aus vier Teilbäumen mit
beliebigem g. Alles in ganzen Zahlen und Brüchen, nur (U2) in Gleitkomma. (U5) ist nur der Handbeweis.

**(U1) Jede Aussage über den Vorsprung ist eine Aussage über das Profil h.** Für jede Funktion f gilt

```
Σ f(t)·(s − t) = − Σ_j (f(j+1) − f(j))·h_j
```

*Beweis:* f(t) = f(0) + Σ_{j<t} (f(j+1) − f(j)), dazu Σ(s − t) = 0 und Σ_{t>j}(s − t) = −h_j. ∎
Für wachsendes f ist die linke Seite also nie positiv. FV sagt dasselbe für eine Funktion mit **einer** Delle bei k. M sagt es für
die Parabel mit Scheitel c = n/3 − 7/6:

```
M   ⟺   Σ (t − c)²·(s − t) ≤ 0   ⟺   Σ W²·(s + t − 2c) ≥ ⅓·Σ W³   ⟺   Σ_j (3j − (n−5))·h_j ≥ 0
```

(Es ist Λ = −3·Σ(t−c)²W = 2·Σ_j(3j−(n−5))h_j.) In Worten: Gewichtet man die Färbungen mit W², liegt der Mittelwert von (s+t)/2
höchstens 7/6 unter n/3, bis auf den kleinen Term mit W³.

**(U2) Der Vorsprung als Summe über W².** Für 0 < z < 1 ist

```
Δ(z) = ln(1/z) · Σ W² · ∫₀¹ (1 − u) z^{t + uW} du
```

*Beweis:* Das Integral ist (z^W − 1 + W·L)/(W·L)² mit L = ln(1/z). Einsetzen gibt (1/L)·Σ(z^s − z^t) + Σ z^t·W, und die erste Summe ist 0,
weil s und t gleich verteilt sind. ∎ Daraus folgt H′(1)/H(1) = E[(2t+s)/3] − ½ unter dem Gewicht W², also wieder M.

**(U3) Am Rand ist der Vorsprung ein Koeffizient einer Ableitung.** Sei

```
G(z) = (1 + 2z)·H′(z) − (n − 5)·H(z),      g_j = (j+1)·h_{j+1} − (n − 5 − 2j)·h_j .
```

Ist n + 2a = 3K + 3, dann gilt `K·[z^K](1+2z)ᵃΔ = [z^{K−1}](1+2z)ᵃG`. Für a = 0, also n = 3K + 3, heißt das **K·D_K = g_{K−1}**.
Außerdem ist G(1) = Λ/2.
*Beweis:* Q = (1+2z)ᵃ(1−z)H. Aus `K[z^K]Q = [z^{K−1}]Q′` und `K[z^{K−1}](1+2z)ᵃH = [z^{K−1}](z(1+2z)ᵃH)′` folgt, dass
`[z^{K−1}](Q′ − (1+2z)ᵃG)` gleich `(2a + n − 3 − 3K)·[z^{K−1}](1+2z)ᵃH` ist. ∎
FV am Rand und M sind also dieselbe Funktion G, einmal ein einzelner Koeffizient, einmal die Summe aller.

**(U4) Den Gewichtsbaum bewegen statt S.** T = ((A,B),(C,D)) und T′ = ((A,C),(B,D)) seien Nachbarn. τ(x) sei die Zahl der Änderungen
innerhalb der vier Teilbäume. Für **jede** Funktion g auf den Färbungen gilt

```
Σ (z^{t(x)} − z^{t′(x)})·g(x) = z(1 − z)·[ Σ_{Muster AB|CD} z^τ g − Σ_{Muster AC|BD} z^τ g ]
```

„Muster AB|CD“ heißt: Alle vier Teilbäume melden eine eindeutige Farbe, A und B dieselbe, C und D die andere.
*Beweis:* t und t′ unterscheiden sich nur auf diesen beiden Mustern, dort ist (t, t′) = (τ+1, τ+2) oder (τ+2, τ+1). ∎
Mit g = l(·,S): Von den drei Bäumen an einer Kante ist der beste der, auf dessen Muster S im Mittel am wenigsten zahlt.

**(U5) Jede Zerlegung des Vorsprungs braucht ausgeglichene Gruppen.** Liegt ein Polynom p im Bereichskegel (`[zᵏ](1+2z)ᵃp ≥ 0`
für n + 2a ≥ 3k + 3), dann ist p(1) ≥ 0. *Beweis:* Für a → ∞ und k ≈ 2a/3 geht `[zᵏ](1+2z)ᵃp / [zᵏ](1+2z)ᵃ` gegen p(1). ∎
Weil Δ(1) = 0 ist, muss in jeder Zerlegung Δ = Σ p_G mit Stücken im Kegel **jedes** Stück p_G(1) = 0 haben. Teilt man die
Färbungen in Gruppen, muss also in jeder Gruppe Σ(s − t) = 0 sein. Solche Gruppen kenne ich nur aus gemeinsamen Teilbäumen.
Eine Zerlegung nach Eigenschaften von T allein, etwa nach Kirschen von T, kann es nicht geben.

## 3. Der Binomialvergleich (vermutet)

**BV.** Für T ≠ S und alle j ≥ 0 mit 3j ≤ n − 6 gilt g_j ≥ 0, also

```
(j + 1)·h_{j+1} ≥ (n − 5 − 2j)·h_j .
```

**BV⁺.** Dasselbe gilt auch für 3j = n − 5, außer für das bekannte Paar aus vier gemeinsamen Kirschen (n = 8).

Drei gleichwertige Lesarten von BV (jeweils eine Zeile Rechnung):

1. **Vorsprung:** Mit j = k − 1 heißt BV **k·D_k ≥ (n − 3k − 3)·h_{k−1}** für n ≥ 3k + 3. BV⁺ sagt dasselbe für n = 3k + 2.
2. **Vergleichsfolge:** b_j sei der Koeffizient von zʲ in (1+2z)^{(n−5)/2}. Dann ist b_{j+1}/b_j = (n−5−2j)/(j+1), und b wächst genau bis
   zur Stufe (n−3)/3. BV sagt: h_j / b_j fällt bis dorthin nie.
3. **Bild:** (n−5)/2 unabhängige Kirschen, jede einfarbig (ein Zustand) oder zweifarbig (zwei Zustände, kostet 1). Ein Umfärben erzeugt eine
   Änderung mit Rate n−5−2j und löscht eine mit Rate j. BV sagt, dass das Profil h diesem Gleichgewicht voraus ist.

**Was aus BV folgt (behauptet, eine Zeile):** Im Bereich ist D_k ≥ ((n − 3k − 3)/k)·h_{k−1}. Für n > 3k + 3 ist das FV mit einer
Schranke, die mit dem Abstand zum Rand wächst. Genau am Rand n = 3k + 3 ist BV an der obersten Stufe gleich FV mit „≥“ statt „>“, wegen (U3).
BV⁺ gibt für n = 3k + 2, wo FV falsch sein kann, **D_k ≥ −h_{k−1}/k**.

**Für Nachbarbäume mit Größen (2,2,2,m) ist BV richtig (behauptet).** Dort ist h_{j+1} = 2·C(m−j−1, j)·2ʲ mit m = n − 6, und BV wird zu
m(j+2) ≥ j(3j+4). Das gilt für m ≥ 3j. BV⁺ wird zu j ≥ 2, mit Gleichheit bei (2,2,2,5), n = 11.

**Gerechnet (`check_bv.py`, exakt, Ausgabe in `ergebnisse/check_bv.txt`):**

| Was | Umfang | Verstöße | knappster Quotient (j+1)h_{j+1} / ((n−5−2j)h_j) |
|---|---|---|---|
| alle Paare, n = 8 und 9 | jede Form von T gegen jeden Baum S | 0 | 2 bei n = 9 |
| alle Paare, n = 10 | 11 Formen gegen 2.027.025 Bäume | 0 | 2,5 bei j = 1, also h_2 ≥ 3,75·h_1 (BV verlangt 1,5·h_1, FV nur h_2 > h_1) |
| Nachbarbäume, alle Größenmuster, n = 8 bis 60 | 24.728 Muster, alle Stufen | 0 | im Bereich immer die oberste Stufe, also FV selbst |
| harte Paare aus früheren Gegensuchen (Dreierschritt 15, D₁ 11, Umhängen 13, V-Familie bis 20, dichte Stellen 17 und 18) | 8 Paare | 0 | 1,087 (zwei dichte Stellen, n = 17, erweiterte Stufe) |
| Zufallspaare, Nachbarn, 1 bis 7 Umhängungen, n = 11 bis 17 | 5.056 Paare | 0 | 1 bei (2,2,2,5), sonst über 1,45 |
| zwei und drei dichte Stellen, n = 20, 23, 26 (Abschnitt 6) | 4 Paare | 0 | 1,062 bei n = 26 |

**Einordnung, ehrlich.** Im Bereich ist BV unterhalb der obersten Stufe viel lockerer als nötig (Quotienten um 2). Knapp ist BV nur dort, wo
auch FV knapp ist. BV⁺ verlangt für große n mehr als FV: Nach der üblichen Näherung (h sieht um seine Spitze wie eine Glockenkurve
mit Varianz 2n/27 aus) ist BV⁺ gleichwertig damit, dass der Vorsprung am Rand mindestens halb so groß ist wie beim knappsten Nachbarbaum.
Die knappsten bekannten Paare liegen bei 92 % (`../versuche/rand-additivitaet.md`). Diese Näherung ist nicht bewiesen.

**Was nicht gilt:**

- **BV ohne Bereichsgrenze ist falsch.** Nachbar (2,2,2,6), n = 12, j = 3: 4·0 < 1·24. Schon zwei Stufen über dem Rand (n = 3k + 1) ist
  die Ungleichung für jedes (2,2,2,m) falsch. BV⁺ ist also genau eine Stufe breiter als FV und nicht mehr.
- **„Die Quotienten fallen mit j“ (h/b log-konkav) ist falsch**, n = 11, Quotienten 29/9 und 96/29 (`check_killed.py`, K6).

## 4. Warum BV das Hindernis nicht umgeht

Das Hindernis hat zwei Teile. Bei einer **gemeinsamen** Kirsche gilt exakt H_n = H′ + 2z·H° (H′: Kirsche zu einem Blatt verschmolzen, H°: Kirsche
entfernt). Am Rand liegt das Paar mit n − 1 Blättern eine Stufe außerhalb. Bei einer Kirsche, die S nicht hat, kommt der Kopplungsterm dazu.

1. **Zur Kopplung sagt BV nichts.** Das bleibt wie in `../lageanalyse/BERICHT.md`.
2. **Auch bei gemeinsamen Kirschen schließt BV die Induktion nicht.** Aus H_n = H′ + 2z·H° folgt exakt

   ```
   g_j(n) = g_j′ + 2·g°_{j−1} + (2·h°_j − h′_j) .
   ```

   (nachgerechnet an 39 Paaren). Gebraucht wird g_j′ an einer Stufe, die für das Paar mit n − 1 Blättern wieder eine Stufe außerhalb liegt: BV braucht BV⁺ des kleineren
   Paars, BV⁺ bräuchte eine dritte Fassung, und die ist nach Abschnitt 3 falsch. Der Rest 2h°_j − h′_j hat kein festes Vorzeichen: In einer
   Zufallssuche mit 10 Blättern war h′_j bis zum 6-Fachen von 2h°_j (`check_killed.py`, letzte Zeile), weil das gemeinsame Blatt in T und S an
   verschiedenen Stellen sitzen kann.
3. **Das trifft jede Aussage mit einer Bereichsgrenze der Form j ≤ n/3 + c.** Der Schritt von n nach n − 1 bei gleichem j verlässt jeden solchen
   Bereich. Eine Induktionsannahme muss also für **alle** Stufen gelten, wie P⁺ oder J★ mit dem Faktor (1+2z)ᵃ. Eine Aussage ohne Bereich über die
   Quotienten h_{j+1}/h_j getrennt für H′ und H° kann es auch nicht sein: Sie ließe die Quotienten mit n nur fallen, sie wachsen aber.
   Man braucht eine Beziehung **zwischen** dem Paar mit gemeinsamem Blatt und dem Paar ohne, also M★ oder J★.

Mein Schluss: BV ist ein schärferes und einfacheres Ziel als FV, aber kein Weg am Hindernis vorbei. Brauchbar ist es als Prüfstein
(Abschnitt 6) und, falls jemand BV⁺ beweist, als erste Schranke für die Größe außerhalb des Bereichs.

## 5. Was gefallen ist

Alle sechs mit `check_killed.py` nachzurechnen, Ausgabe in `ergebnisse/check_killed.txt`. Kurzfassung in `../versuche/freie-ideensuche.md`.

| Idee | Woran sie scheitert |
|---|---|
| K1: l ist auch getrennt nach der Zahl der Blätter einer Farbe für alle Bäume gleich verteilt | falsch bei n = 6: Raupe 2, drei Kirschen 3 Färbungen mit zwei Blättern einer Farbe und einer Änderung |
| K2: Die gemeinsame Verteilung von (t, s) ist symmetrisch, also Δ(T,S) = Δ(S,T) | falsch bei n = 7 |
| K3: S fest, den Gewichtsbaum T mit Nachbartauschen nach (U4) verbessern, bis T = S ist | bei (8,1) gibt es je nach Form von S 492 bis 640 Bäume T ≠ S ohne besseren Nachbarn, bei (9,2) 174 bis 378 |
| K4: FV ist linear in Δ. Vielleicht wird der Kegel aller Δ bei festem n von einfachen Paaren aufgespannt | bei n = 9 hat er acht Extremstrahlen, darunter Paare mit 7, 8 und 9 gemeinsamen Teilbäumen. Seine Facetten zeigen kein Muster |
| K5: Δ(T,S) ist mindestens das Mittel der beiden Paare, in denen die Kirsche von T in S „repariert“ ist (j neben i, i neben j) | falsch bei n = 11: Liegen i und j in S drei Kanten auseinander, sind beide Reparaturen derselbe Baum. Das einseitige Gegenbeispiel aus `../j-unendlich/` trifft also auch das Mittel |
| K6: h/b ist log-konkav | falsch bei n = 11 |

K5 hielt in 4.182 zufälligen Fällen mit 8 bis 12 Blättern und fiel erst am gezielten Beispiel. Das passt zur Warnung der Lageanalyse, dass
„kein Gegenbeispiel in Stichproben“ wenig trägt. Dasselbe gilt für BV.

## 6. Der schnellste Test, der BV widerlegen könnte

BV⁺ ist am knappsten bei n = 3k + 2 an Paaren mit vielen Stellen, die wie vier Kirschen aussehen. Mit den Bausteinen aus
`../gegensuche-v-und-m/BERICHT.md` (Stelle aus drei Kirschen, an der getauscht wird, und einer vierten darüber) gab es:

| Paar | n | Quotient an der erweiterten Stufe |
|---|---|---|
| eine Stelle = Nachbar (2,2,2,m) | 11, 14, 17, 20, 59 | 1, 1,067, 1,071, 1,067, 1,025 |
| zwei Stellen und ein Blatt | 17 | 1,087 |
| zwei Stellen und zwei Kirschen, oder vier Blätter in Kette | 20 | 1,077 und 1,069 |
| zwei Stellen und sieben Blätter | 23 | 1,065 |
| drei Stellen und eine Kirsche | 26 | 1,062 |

**Test:** dieselbe Familie mit vielen Stellen bei n = 3k + 2 und großem n mit `dense.cpp` aus `../gegensuche-v-und-m/` rechnen und
k·h_k gegen (k−1)·h_{k−1} vergleichen. Fällt der Quotient unter 1, ist BV⁺ tot, BV und FV sind davon nicht berührt. Nach der Näherung aus
Abschnitt 3 müsste er für große n bei etwa 1 + 0,4/k bleiben. Für BV selbst gibt es keinen schnelleren Test als für FV: An der obersten
Stufe sind beide dieselbe Ungleichung.

## 7. Programme

Python 3 mit numpy, alles exakt bis auf (U2). Jedes Programm beginnt mit einer Positivkontrolle (n = 8, k = 2 liefert D_2 = −2, außerhalb
des Bereichs muss etwas fallen). `ptools.py` zählt mit zwei unabhängigen Verfahren (Fitch und Kosten je Wurzelfarbe), die in der
Positivkontrolle verglichen werden.

| Programm | Inhalt | Dauer |
|---|---|---|
| `check_identities.py` | (U1) bis (U4) und die Rekursion für gemeinsame Kirschen aus Abschnitt 4 | 30 s |
| `check_bv.py [--n10]` | BV und BV⁺, Tabelle aus Abschnitt 3 | 30 s, mit `--n10` rund 10 Minuten |
| `check_killed.py` | K1 bis K6 und die Bemerkung zum gemeinsamen Blatt aus Abschnitt 4 | 1 Minute |
| `dense.py [26]` | Tabelle aus Abschnitt 6 | wenige Sekunden, mit `26` rund eine halbe Minute und 6 GB |
