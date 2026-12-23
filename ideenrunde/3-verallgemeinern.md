# Ideenrunde, Punkt 3: die Aussage verallgemeinern

Stand 23.12.2026, Claude Opus 5.6. Status: höchstens **vermutet**. Kurze Handbeweise sind als solche genannt, niemand hat
gegengelesen, kein Mathematiker hat geprüft. Nichts aus fremden Repos übernommen.

**Kurz.**
- Keine Verallgemeinerung macht die Vermutung leichter. Zwei Farben sind unter allen Farbzahlen der **knappste** Fall. Drei
  der sechs Ideen waren schon gefallen, zwei fallen hier, eine bleibt, aber nur verwandelt.
- **Übrig bleibt die „Brücke“ (Abschnitt C):** Der Vorsprung von T bei zwei Farben scheint nie kleiner zu sein als ein fester
  Bruchteil einer einfachen Größe aus der Welt der vielen Farben. Diese Größe ist aus einem trivialen Grund positiv und hat
  beim Abschneiden einer Kirsche **keinen Kopplungsterm**. Aus der Brücke folgt Fischers Vermutung. Offen, nur gerechnet.
- Ihre schärfste Form (Bruchteil 1) ist hier selbst widerlegt, der Bruchteil sinkt langsam mit n. Sie ist vom gleichen Typ wie QS_β
  in `../vierer-schranke/`.

Bezeichnung: `D_k(T,S) = Σ_{x: l(x,T)=k} (l(x,S) − k) = [zᵏ]Δ(T,S)`, `N_k = #{x : l(x,T)=k}`, `μ` = Mittelwert von l
über alle Färbungen, ungefähr n/3 − 2/9.

## A. Eigene Ideen vor dem Lesen

Unverändert aus dem ersten Commit, geschrieben nur nach `lageanalyse/BERICHT.md`, Abschnitt 5, vor jedem Blick in `versuche/`.
Was davon hält, steht in Abschnitt B.

**Beobachtung vorweg.** Die Vermutung sagt: Der bedingte Mittelwert von l(x,S) bei l(x,T) = k ist größer als k, solange
k knapp unter μ liegt. Das ist „Rückkehr zum Mittelwert“. Die aufsummierte Fassung Σ_{j≤k} D_j ≥ 0 folgt schon
aus der gleichen Verteilung von l(·,T) und l(·,S) (Umordnungsungleichung). Schwer ist nur die einzelne Schicht.

### V1. Mehr als zwei Farben
- Kernaussage: dieselbe Ungleichung für r Farben. Zerlegt nach der Zahl m der benutzten Farben:
  `D_k^r = Σ_m (r)_m D_{k,m}` mit (r)_m = r(r−1)…(r−m+1), D_{k,m} über Zerlegungen der Blätter in genau m Klassen.
- Warum: Für m = k+1 ist die Färbung auf T ohne Mehrfachänderung, und l(x,S) ≥ m−1 = k gilt immer. Also ist D_{k,k+1} ≥ 0
  trivial, und für r → ∞ ist die Aussage leicht. Schwer ist m = 2. Hoffnung: Abstieg von m = k+1 nach m = 2.
- Folgt Fischer? Ja aus „alle m ≥ 2“ oder „alle r ≥ 2“, nein aus „r groß“.
- Test: D_{k,m} für kleine n vollständig, Vorzeichen und Schwelle in n. J★ für r = 3, 4.

### V2. Bäume mit Vorzeichen (verschobene Färbungen)
- Kernaussage: Für jedes s ∈ {0,1}ⁿ gilt Σ_{l(x,T)=k} (l(x+s,S) − k) ≥ 0 für n ≥ 3k+3, auch für S = T.
- Warum: Im Mittel über s ist das N_k(μ−k) > 0, also trivial. Die Klasse ist beim Abschneiden einer Kirsche
  abgeschlossen, und Fourier zerlegt sie in unabhängige Teile. Haben Fourierkoeffizienten von l(·,T) und
  l(·,S) stets gleiche Vorzeichen, ist s = 0 der schlimmste Fall.
- Folgt Fischer? Ja, s = 0 (bis auf die Strenge).
- Test: alle s für kleine n, dann Fouriervorzeichen, S = T mit einem gekippten Blatt für n bis 33 rekursiv.

### V3. Alle Bäume zugleich (Kernmatrix)
- Kernaussage: Die Matrix Φ(T,S) = Σ_{l(x,T)=k} (μ − l(x,S)) über alle Bäume hat einen positiv semidefiniten
  symmetrischen Teil.
- Warum: Die Diagonale ist konstant N_k(μ−k). Aus Semidefinitheit folgt sofort (Φ(T,S)+Φ(S,T))/2 ≤ Diagonale, ohne jede
  Induktion.
- Folgt Fischer? Nur die symmetrische Fassung D_k(T,S)+D_k(S,T) ≥ 0. Für Fischer fehlt der schiefe Teil.
- Test: Eigenwerte für n = 6, 7, 8, dann zufällige Baummengen bei größerem n.

### V4. Gewichtete Blätter
- Kernaussage: Jedes Blatt i darf mit Gewicht τ_i ≥ 0 „frei“ sein (beide Farben erlaubt). Δ wird dann multiaffin in τ:
  Δ^τ = Σ_A Π_{i∈A} τ_i · Δ(T ohne A, S ohne A). Ein gemeinsamer Zweierblock ist τ = 2z.
- Warum: Die Faktoren (1+2z)ᵃ und die Teilbäume aus J★ werden zu Ableitungen derselben Funktion, die Induktion läuft über τ
  statt über Bäume.
- Folgt Fischer? Ja, τ = 0. Zu klären ist, welche Schwelle bei τ ≠ 0 gilt, denn Weglassen verkleinert n.
- Test: kleinste zulässige Schwelle für τ = cz mit verschiedenen c.

### V5. Gewichtete Kanten in S, Wälder
- Kernaussage: Kanten von S haben Kosten c_e ∈ [0,1]. l ist konkav in c, also ist der schlimmste Fall ein Wald (Kosten 0
  oder 1). Behauptung: Σ_{l(x,T)=k} (l(x,S_c) − E l(·,S_c) + μ − k) ≥ 0.
- Warum: Ein Wald ist eine Summe kleiner Bäume; Induktion über die Zahl der Schnitte statt über Kirschen.
- Folgt Fischer? Ja, c = 1.
- Test: alle Wälder aus S für kleine n, Startfall „alles zerschnitten“ ist trivial.

### V6. S durch eine beliebige Funktion ersetzen
- Kernaussage: Welche Eigenschaften von l(·,S) braucht man? Kandidat: ganzzahlig, ändert sich je umgefärbtem Blatt höchstens um 1,
  unverändert beim Farbtausch, gleiche Verteilung wie l(·,T).
- Warum: Reichen diese Eigenschaften, verschwindet der zweite Baum. Reichen sie nicht, zeigt das Gegenbeispiel,
  welche Baumeigenschaft ein Beweis benutzen muss.
- Folgt Fischer? Ja.
- Test: ganzzahliges oder lineares Programm bei n = 6; einfacher Kandidat: h(x) = l(x+s,T) (das ist V2 mit S = T).

## B. Abgleich mit dem Repo und Tests

| Idee | Ergebnis | Grund |
|---|---|---|
| V1 mehr Farben | **gefallen als Weg**, Aussage selbst hält | Zwei Farben sind der knappste Fall. Daraus entstand die Brücke (C) |
| V2 Vorzeichen | schon gefallen | `versuche/verschobene-fassung.md`: Fouriervorzeichen gemischt, s = 0 nicht immer der schlimmste Fall |
| V3 Kernmatrix | schon gefallen | `methodentransfer/BERICHT.md` (quadrierter Abstand). Hier direkt: n = 6, k = 1, kleinster Eigenwert −1,87 (Gleitkomma) |
| V4 gewichtete Blätter | **gleichwertig**, kein Gewinn | Handbeweis unten |
| V5 Wälder | **widerlegt** | Gegenbeispiel unten, exakt |
| V6 beliebige Funktion statt S | schon gefallen | `versuche/neuer-zugang.md`: lineares Programm am Rand negativ |

**V1, Zahlen.** D_{k,m} zählt Zerlegungen der Blätter in genau m Farbklassen. Alle Baumpaare bis n = 10 (m ≤ 4 bei n = 10),
darüber Paare aus 4 oder 6 gemeinsamen Blöcken mit 12 bis 33 Blättern (rund 174.000, exakt; m = 4 nur mit 4 Blöcken). Größtes K, sodass D_{k,m} > 0 für
alle k ≤ K und alle versuchten Paare:

| n | 9 | 10 | 12 | 15 | 18 | 21 | 24 | 27 | 30 | 33 |
|---|---|---|---|---|---|---|---|---|---|---|
| m = 2 (Fischer) | 2 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| m = 3 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 13 | 15 |
| m = 4 | 4 | 5 | 6 | 7 | 9 | 11 | 12 | 14 | 15 | 17 |

Bis n = 10 sind das vollständige Werte, ab n = 12 nur obere Schranken aus der Suche. m = 2 endet überall genau bei (n−3)/3.

- „Alle r ≥ 2“ enthält Fischer, ist aber nicht leichter, weil r = 2 selbst dabei ist. „r groß“ ist leicht, enthält Fischer aber nicht.
- Eine Gleichung, die m = 2 aus den höheren m gewinnt, gibt es nicht: Bei n = 6, 7, 8 liegt keine Spalte D_{k,2} im Aufspann der
  Spalten mit m ≥ 3 (Rang modulo einer Primzahl).
- Die Kirscheninduktion wird schwerer: Eine zweifarbige Kirsche ist nur bei zwei Farben ein „freies“ Blatt.

**V4, Handbeweis.** Sei n ≥ 3k+3 und τ_i = c_i z mit c_i ≥ 0. Dann ist [zᵏ]Δ^τ = Σ_A (Π_{i∈A} c_i)·D_{k−|A|}(T−A, S−A), und
n − |A| ≥ 3(k−|A|) + 3. Jeder Summand ist also schon nach Fischer ≥ 0. Umgekehrt ist c = 0 Fischer. Freie Blätter bringen im Bereich
nichts Neues. Gewichte, die eine **Farbe** bevorzugen, machen die Aussage sogar falsch, für jedes n ≥ 5 und k = 2: Zählt man nur
Färbungen mit genau zwei Blättern der Farbe 1, ist l(x,S) ≤ 2 immer. Ist {i,j} Kirsche von S, aber nicht von T, wird die Summe negativ.
Der Farbtausch ist also wesentlich.

**V5, Gegenbeispiel.** n = 9, k = 2, T = ((((((0,1),(2,6)),(3,7)),4),5),8), der Wald aus {4,5,8}, {0,1}, {2,6}, {3,7}, also T an
drei Stellen zerschnitten. Mittelwerte 711/256 und 9/4, 144 Färbungen, Summe über den Wald 212. Der behauptete Ausdruck ist
**−1/16** (`forest_check.py`). Außerdem war „der schlimmste Fall ist ein Wald“ falsch begründet: Auch der abgezogene Mittelwert ist konkav.

## C. Was bleibt: die Brücke

**Kernaussage.** Sei C_k(T,S) = D_{k,k+1}(T,S) = Σ (l(x,S) − k) über alle Zerlegungen x in k+1 Farbklassen, die auf T genau k
Änderungen brauchen (jede Farbe entsteht nur einmal). Sei q_NNI(n,k) der kleinste Wert von D_{k,2}/C_k unter Nachbarbäumen.

> **Brücke_β.** Es gibt ein festes β > 0, sodass für alle S ≠ T, k ≥ 1, n ≥ 3k+3 gilt: D_{k,2}(T,S) ≥ β · q_NNI(n,k) · C_k(T,S).

**Folgt Fischer?** Ja, für jedes β > 0. D_k = 2·D_{k,2}. q_NNI > 0 ist der Nachbarfall (in Lean). C_k > 0 für 1 ≤ k ≤ n−3 (Handbeweis):
k+1 Farben kosten auf jedem Baum mindestens k, also ist jeder Summand ≥ 0. Ist S ≠ T, gibt es vier Blätter, die T als ab|cd
verzweigt und S nicht. Eine Zerlegung mit a, b in einer und c, d in einer anderen Klasse, die auf T ohne Mehrfachänderung auskommt, gibt es
für jede Klassenzahl von 2 bis n−2, und sie kostet auf S mehr als k.

**Warum sie das Hindernis umgeht, und wo nicht.** Bei C_k verschwindet die Kopplung. Für eine Kirsche {i,j} von T gilt (Handbeweis: ein
Blatt mit eigener Farbe kostet in jedem Baum genau 1; an 6.489 Fällen mit n = 8 nachgerechnet)

    C_k(T,S) ≥ C_k(T−j,S−j) + C_{k−1}(T−i,S−i) + C_{k−1}(T−j,S−j) − C_{k−2}(T°,S°),

mit Gleichheit, wenn {i,j} auch Kirsche von S ist. Die Untergrenze ist also unter dem Abschneiden abgeschlossen, anders als „Vorsprung > 0“.
Zudem hängt C_k bei gemeinsamen Blöcken nur von deren Größen ab. **Nicht** umgangen ist, dass D_{k,2} selbst
die Terme (A) und (B) behält. Die Brücke ist eine stärkere Induktionsannahme, kein Induktionsschritt.

**Tests** (exakte ganze Zahlen, n = 3k+3, wenn nichts anderes dasteht; Wert = Quotient geteilt durch q_NNI, gebraucht wird ≥ β):

| Umfang | kleinster Wert |
|---|---|
| n = 9, alle Paare | 1 (nur bei zwei Paaren) |
| n = 12 bis 33, je n rund 1,4 bis 3,3 Mio. Auswertungen (lokale Suche, mit Wiederholungen), 5 bis 9 Blöcke | 1, immer der Nachbartausch mit Blöcken (2,2,2,n−6) |
| dieselben, ohne gemeinsame Aufteilung | 1,23 |
| n = 48 und 63, 6 oder 8 Blöcke | 1 |
| Paar, an dem QS_β viel verlor (8 Blöcke, acht Größenmuster, bei n = 96 und 144 nur drei), n = 18 bis 144 | 2,54 |
| nicht am Rand, n = 11 bis 48, 6 Blöcke | 0,736 (n = 12, k = 2) |
| **gleicher Umbau an allen Enden**, n = 48 / 144 / 288 | **0,987 / 0,954 / 0,935** |
| Tausch (2,2,2) an allen Enden, n = 96 / 192 / 384 / 576 | 1,012 / 0,984 / 0,959 / 0,946 |

- **β = 1 ist damit widerlegt**, schon bei n = 11, k = 2 (0,824) und am Rand bei n = 48, k = 15. Umbau dort: Cluster aus vier Kirschen a, b, c, d,
  in T (a,(d,(b,c))), in S (((c,d),b),a), sechsmal unter einem gleichmäßig verzweigten Baum.
- **Größtes Risiko:** Der Wert sinkt mit n weiter, die Schritte je Verdopplung werden kleiner (0,029, dann 0,025). Ob er über 0
  bleibt, ist offen. Drei Programme mit verschiedenen Rechenwegen geben bei n = 9 und 12 dasselbe Minimum, bei n = 9 auch das vollständige Auszählen, die Werte
  ab n = 48 bei vielen Umbauten stammen aber nur aus einem (`bridge_many.py`, sechs Kontrollen gegen volles Auszählen bei n = 9 und 10).
- Verglichen mit QS_β (dort 0,49 bei n = 144, 0,48 bei n = 288, andere Normierung) ist der Verlust hier kleiner, und die Untergrenze hat
  eine Abschneideregel. Die Bauart ist dieselbe.

**Schnellster nächster Test.** (1) Grenzwert für viele gleiche Umbauten ausrechnen: Fällt er auf 0, ist die Brücke mit festem β tot. (2) Erst dann
prüfen, ob der Gewinn aus J★ (D_{k,2} minus seine beiden Kirschenteile) selbst durch den Gewinn von C_k nach unten beschränkt ist.
Ohne (2) bleibt die Brücke nur eine Umformulierung.

## D. Einschätzung für den Skeptiker

Von Punkt 3 kommt höchstens die Brücke in Frage, und nur nach Test (1). Alles andere ist erledigt: Mehr Farben, Blattgewichte und
Wälder machen die Aufgabe nicht leichter. Zur Vermutung selbst fand sich kein Gegenbeispiel.

**Programme** in `3-programme/`: `colours.cpp` (alle Paare, nach Farbzahl), `blocks.cpp` (Blöcke, bis 4 Farben), `small.py`, `small2.py`
(V3, V4, V5, Rang), `forest_check.py`, `bridge*.cpp`, `bridge_*.py` (Brücke), `convex_step.py` (Abschneideregel). Aufruf steht jeweils oben in der Datei.
