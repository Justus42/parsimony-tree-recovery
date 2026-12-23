# Moonshot „unkonventionell“: den Vorsprung von T durch falsche Vierergruppen nach unten abschätzen

Stand 23.12.2026, Claude Opus 5.6, vierter Auftrag der Runde 10. **Die Vermutung ist nicht bewiesen, auch für kein neues Paar.** Kein Mathematiker hat geprüft, niemand hat gegengelesen, nichts steht in Lean.
Satz 1 und 2 sind kurze Handbeweise von Wenn-dann-Aussagen (behauptet). Alles andere ist Rechnung. Nichts aus fremden Repos übernommen.

> **Nachtrag vom 23.12.2026:** **QS_β mit β = 1/2 ist widerlegt durch Rechnung** (`../dreierschritt-gegensuche/BERICHT.md`, Abschnitt 4, Pull Request 168), bei n = 18, k = 169, a = 246 und mit a = 0 bei n = 144, k = 47. Mit einem kleineren festen β bleibt sie offen. Der kleinste Wert dort ist 0,414 (Gleitkomma).
> **Die Werte unten gelten nur für die angegebenen kleinen k.** Bei großen k ist der Quotient schon bei n = 8 kleiner: 0,611 bei k = 7, 0,503 bei k = 301, im Grenzwert genau 1/2 (Rechnung des Schriftführers über alle Paare, Grenzwert auch in 168). Das knappste Paar ist T = Raupe 0 bis 7, S = ((((0,(((4,5),6),7)),1),2),3).

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| **Vierer-Schranke QS_β** | Der Vorsprung von T ist mindestens β mal eine gewichtete Zahl der Vierergruppen von Blättern, die S anders verzweigt als T (Abschnitt 2) | **vermutet für ein festes β > 0, offen,** für β = 1/2 widerlegt (Nachtrag oben). Kleinster hier gefundener Wert 0,586, nur kleine k |
| Satz 1 | Aus QS_β mit irgendeinem β > 0 folgt die ganze Vermutung für alle k | behauptet |
| Dieselbe Schranke mit β = 1 und Gewichten aus der Kirschen-Rekursion | | **widerlegt durch Rechnung**, n = 9 |
| **(I)** „Zwei Nachbarblätter von T darf man auch in S zusammensetzen, im Mittel gewinnt T dadurch nichts dazu“ | | **widerlegt durch Rechnung**, n = 12, k = 3. Bis n = 8 stimmt sie für alle Paare |
| **(I′)** Dasselbe, wenn i und j in S an verschiedenen Kanten hängen | | vermutet, kein Verstoß in Suchen bis n = 18 |
| Satz 2 | (I′), M★ und J★ für direkt benachbarte Plätze ergeben zusammen J★ | behauptet |
| Feste Bausteine („Fenster“) und Rechner-Beweis ohne S | | gescheitert, siehe `../versuche/vierer-schranke.md` |

**Einschätzung.** QS_β ist eine neue Form der Aufgabe: Statt „Vorsprung > 0“ steht da eine konkrete positive Untergrenze. Ein Beweis fehlt, auch ein Ansatz, der für alle k trägt. Der kleinste Wert von β sinkt mit n langsam. Ob er über 0 bleibt, ist offen.

## 1. Bezeichnungen

t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t(s − t) über alle 2ⁿ Färbungen, A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S). *Im Bereich* heißt n + 2a ≥ 3k + 3, k ≥ 1, a ≥ 0. Die Vermutung ist A(T,S; k,0) > 0 im Bereich. Alles wie in `../jede-kirsche/BERICHT.md`.

An jeder inneren Kante e von T hängen vier Teilbäume mit n₁, …, n₄ Blättern. NNI_e ist T nach einem Nachbartausch an e. Bekannt ist Δ(T, NNI_e) = 2z(1 − z)·P_{n₁}P_{n₂}P_{n₃}P_{n₄} mit P₁ = P₂ = 1, P_m = P_{m−1} + 2zP_{m−2}.

## 2. Die Vierer-Schranke

Ziehe aus jedem der vier Teilbäume an e zufällig ein Blatt: von e aus weglaufen und an jeder Verzweigung eine faire Münze werfen. p_e(T,S) sei die Wahrscheinlichkeit, dass S diese vier Blätter anders verzweigt als T.

> **QS_β.** Für alle T ≠ S und alle (k, a) im Bereich ist
>
>     A(T,S; k,a) ≥ β · Σ_e A(T, NNI_e; k,a) · p_e(T,S)      (Summe über die inneren Kanten e von T).

> **Satz 1.** Gilt QS_β für irgendein β > 0, das nicht von n und k abhängen muss, dann gilt Fischers Vermutung.

*Beweis.* Sei n ≥ 3k + 3, k ≥ 1, a = 0. Für Nachbarbäume ist die Vermutung bekannt (Lean, Teilfall „einmaliges Umhängen“), also ist A(T, NNI_e; k,0) > 0 für jedes e. Ist S ≠ T, so hat T eine innere Kante e, deren Aufteilung S nicht hat. Dann gibt es vier Blätter, je eins aus den vier Teilbäumen an e, die S anders verzweigt. Das ist die übliche Beschreibung: Wären alle solchen Vierergruppen gleich verzweigt, hätte S die Aufteilung von e. Jedes Blatt wird mit positiver Wahrscheinlichkeit gezogen, also p_e > 0, und die Summe ist positiv. ∎

**Warum gerade diese Gewichte.** Mit Münzwürfen gilt für eine Kirsche {i,j} von T und jede innere Kante e, die nicht direkt an der Kirsche liegt: p_e(T,S) = ½[p_e(T−i, S−i) + p_e(T−j, S−j)]. Gleichverteilte Blätter geben schlechtere Werte (0,49 statt 0,70 bei n = 9).

**Quellenhinweis, Nachtrag vom 23.12.2026.** Die Münzwurf-Gewichte dieser Vierergruppen sind genau viermal die Gewichte w_ext aus Waddell, „BME-like Quartet Weights for Phylogenetic Trees“ (arXiv 2609.00614, September 2026): je Verzweigung auf den vier Wegen ein Faktor 1/2. Das ist eine Bemerkung des Schriftführers von Hand, kein Prüfurteil. Um Parsimonie geht es dort nach der Literaturwache nicht (`../literatur/2026-12-23-literaturwache-runde-11.md`).

**Rechnung.** Angegeben ist der kleinste Quotient A(T,S; k,a) / Σ_e, also das größte β, das noch passt.

| Umfang | Programm | kleinster Quotient |
|---|---|---|
| n = 7, 8, 9: alle Formen von T, alle S, k ≤ 6, je kleinstes a | `qs_exhaustive.cpp` | 0,778, 0,647, 0,701 |
| k = 1 in denselben Läufen | ebenso | genau 1 (als Minimum) |
| n = 12, k = 3 (Suche) | `qs_climb.cpp` | 0,688 |
| n = 12, k = 5, a = 3 | ebenso | 0,637 |
| n = 13, k = 4, a = 1 | ebenso | 0,620 |
| **n = 14, k = 5, a = 2** | ebenso | **0,586** |
| n = 15, k = 4 (mehrere Startwerte, derselbe Fund) | ebenso | 0,588 |
| n = 17, k = 4 (kurz) | ebenso | 0,732 |
| ein Tausch an allen Enden zugleich, bis n = 192 | `qs_doubled.py` | 0,684 |
| ein Teilbaum wandert an einer langen Kette entlang, bis n = 69 | `qs_chain.py` | 0,754 |

Die Suche findet die vollständig bestimmten Minima bei n = 8 (k = 6) und n = 9 (k = 6) selbst wieder. Vier Funde rechnet `check.py` exakt und unabhängig nach.
**Grenzen:** Ab n = 10 sind es nur Suchen, ab n = 16 dünne. Frühere Hilfsaussagen fielen erst bei n = 15, 20 oder 33. Bei großen k gibt es nur die beiden Familien.

**Die naheliegende Verschärfung ist falsch.** Wendet man (I) aus Abschnitt 3 immer wieder an, bis nur Vierergruppen übrig sind, entsteht eine Schranke derselben Art ohne Bruchteil β. Sie fällt bei n = 9, k = 2 (Wert 2, Schranke 2,037) und bei n = 13, k = 4, a = 1 (24 gegen 25,107). Einzelne ihrer Gewichte sind außerdem negativ (`quartet_recursion.cpp`, `check.py`).

## 3. Zwei Nachbarblätter zusammensetzen

{i,j} sei eine Kirsche von T. S_i sei S, nachdem j neben i gehängt wurde, S_j umgekehrt.

> **(I).** A(T,S; k,a) ≥ ½[A(T,S_i; k,a) + A(T,S_j; k,a)] im Bereich.

In S_i und S_j ist {i,j} eine Kirsche. Die bekannte Rekursion für gemeinsame Kirschen gibt die gleichwertige Form

    Δ(T,S) − ½[Δ(T−i, S−i) + Δ(T−j, S−j)] − 2zΔ(T−ij, S−ij)   hat im Bereich Koeffizienten ≥ 0.

`../versuche/nachbarweg.md` (Punkte 1 und 2) kennt diese Regel für Kirschen aus größeren Blöcken, dort ist sie falsch. Für zwei **einzelne Blätter** war sie offen.

**Sie ist auch dort falsch.** n = 12, k = 3, a = 0, Kirsche {10,11}:

    T = ((1,(7,((8,(((4,0),3),((5,2),6))),9))),(10,11))
    S = ((1,((((4,((((3,(8,9)),6),0),2)),5),11),10)),7)

A(T,S) = 370. Setzt man 10 und 11 in S zusammen, was hier in beiden Richtungen denselben Baum gibt, steigt der Vorsprung auf 384. Das Suchprogramm und das getrennt geschriebene `check.py` stimmen überein. Ein weiterer Fall ist n = 13, k = 4, a = 1 (−28).
Bis n = 8 stimmt (I) für alle Paare und alle Kirschen, und außerhalb des Bereichs fällt sie sofort. Das sah sehr überzeugend aus und war falsch. Für Fischers Vermutung ist das **kein** Gegenbeispiel, T gewinnt hier klar.

**Was bleibt, (I′).** In den Fällen, die ich angesehen habe, sitzen i und j in S direkt hintereinander auf derselben Kante. Verlangt man, dass i und j in S − ij an **verschiedenen** Kanten hängen, fand die Suche keinen Verstoß: n = 12 (1,3 Mio. Auswertungen), 13 (0,47 Mio.), 14 (0,16 Mio.), 15 (0,1 Mio.), 16 (49.000), 18 (10.000). Ohne die Einschränkung findet dasselbe Programm bei n = 12 in Sekunden Zehntausende Verstöße (`cherry_anneal.cpp`, letzter Parameter 4 oder 0).

> **Satz 2.** Gelten (I′), M★ und J★ für alle S, in denen i und j direkt hintereinander auf einer Kante sitzen, dann gilt J★.

*Beweis.* Der Gewinn von J★ ist g(S) = Δ(T,S) − (1+2z)Δ(T−ij, S−ij). S, S_i und S_j haben dasselbe S − ij, also ist g(S) = [Δ(T,S) − ½Δ(T,S_i) − ½Δ(T,S_j)] + ½[g(S_i) + g(S_j)]. In S_i und S_j ist {i,j} gemeinsame Kirsche, dort ist J★ dasselbe wie M★ für ein Blatt weniger (`../mstern-blatt/BERICHT.md`, Abschnitt 1). Hängen i und j an verschiedenen Kanten, ist die erste Klammer nach (I′) im Bereich ≥ 0. Sonst sind sie eine gemeinsame Kirsche (M★) oder sitzen hintereinander auf einer Kante (Voraussetzung). ∎

Der Nutzen: J★ handelt von zwei beliebigen Plätzen in S. Zwei der drei Teile handeln nur noch von **einem** Platz. Alle drei Teile sind offen.

**Eine schärfere Form von (I′) ist falsch.** Bis n = 11 verhält sich die Differenz als Funktion der beiden Plätze wie ein quadrierter Abstand im gewöhnlichen Raum. Das hätte (I′) sofort gegeben. Bei n = 12, k = 3 fällt es knapp (`cherry_matrix.cpp`, kleinster Eigenwert −0,012, nur Gleitkomma).

## 4. Empfehlung

1. QS_β zuerst angreifen: n = 16 bis 24 und große k. Sinkt der kleinste Quotient weiter, ist die Schranke mit festem β tot. Für Satz 1 würde auch ein β reichen, das mit n fällt, solange es positiv ist, dann sagt QS_β aber kaum mehr als die Vermutung.
2. (I′) nur weiterverfolgen, wenn M★ gelingt. Allein bringt sie nichts.

## 5. Nachrechnen

Python 3 mit numpy, scipy und python-flint, g++ mit C++17.

```
python3 check.py                                   # exakt, rund 1 s: alle Einzelbeispiele oben
g++ -O3 -march=native -std=c++17 X.cpp -o X        # für jedes Programm X
./qs_exhaustive 8 1 1 0 1                          # n, Gewicht (1 = Münzwurf), Anteil, Teil, Teile
./qs_climb 15 4 0 300 1                            # n, k, a, Sekunden, Startwert
./cherry_exhaustive 8 1                            # n, Anteil der Bäume S; rho = n + 2a − 3k
./cherry_anneal 12 3 0 25 1 0                      # n, k, a, Sekunden, Startwert, 4 = nur (I′)
./cherry_matrix e 12 3 0 50 1
./quartet_recursion 13 4 1 22 1
python3 qs_doubled.py; python3 qs_chain.py; python3 blocks.py; python3 window_family_sign.py
```
Ausgaben in `ergebnisse/`. Die Programme zu den gescheiterten Ansätzen heißen `window_*` und `lp_*`.
