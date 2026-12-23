# Behauptung D: Mitteln über mehrere Umhängungen, und welche Umhängungen genügen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **D ist weder bewiesen noch widerlegt.** Kein Mathematiker hat geprüft. Programme und Ausgaben: `umhaengen-regeln/`.
E(S) = Σ s − t über A_k(T), t = l(x,T), s = l(x,S). *Block*: größter gemeinsamer Teilbaum. *Gewinn* eines Umhängens: um wie viel E sinkt. *Normiert*: mal n/|A_k(T)|. Überall n = 3k + 3, soweit nichts anderes dasteht.

| Aussage | Status |
|---|---|
| Aus D folgt die ganze Vermutung (Abschnitt 1) | geprüft in Lean als Wenn-dann-Satz (`pruefungen/pr-080.md`), D selbst ist offen |
| Feste Gewichte je Zugart, über die man mittelt (2a, 2b) | **widerlegt durch Rechnung**, exakt nachgerechnet |
| „Ein Block an seinen richtigen Platz oder höchstens einen Knoten daneben“ (3) | **widerlegt durch Rechnung** für k = 4 und 5, zweifach gezählt |
| Dieselbe Regel **ab k = 6** (Vermutung D₁) | **inzwischen widerlegt durch Rechnung**, siehe `d1-widerlegt.md` |
| Kirschen-Umhängen bei „höchstens k“ statt „genau k“ Änderungen (4) | vermutet, nur Suche. Teilfall Lemma F behauptet |
| Formel für zwei Blätter (5) | behauptet |

## 1. Der Schluss von D auf die Vermutung

Zu festem T, k gibt es endlich viele S. Eines hat das kleinste E. Wäre es nicht T, gäbe es nach D ein S' mit kleinerem E, Widerspruch. Also ist T das einzige Minimum. ∎
**Der Satz aus `umhaengen/BEWEIS.md` wird dafür nicht gebraucht**, er ist nur der Fall von D, in dem T selbst einen Schritt entfernt ist. Die Umkehrung (Vermutung ⇒ D) folgt nicht: Bei (20, 6) scheitert D an einem S, gegen das T gewinnt (`umhaengen-suche/BERICHT.md`).

## 2. Mitteln mit festen Gewichten geht nicht

Idee: Jede Umhängung bekommt ein Gewicht ≥ 0, das nur von ihrer *Art* abhängt. Ist die gewichtete Summe der Gewinne für jedes S ≠ T positiv, folgt D. Für gegebene Arten ist das ein lineares Programm: Entweder gibt es Gewichte, oder es gibt eine
Mischung von Baumpaaren, bei der die Summe der Gewinne für **jede** Art negativ ist. Eine solche Mischung schließt alle Gewichte auf einmal aus.

- **(a) Block i neben Block j hängen.** Art = Abstand von i und j in T (2, 3, 4, ≥ 5), Abstand in S (3 bis 7, ≥ 8), Blockgrößen (1, 2, ≥ 3). Bis 7 Blöcke und k = 4 fand das Programm brauchbare Gewichte.
  Bei 8 und 9 Blöcken **unmöglich**: vier Paare mit k = 4 und 5, alle 37 vorkommenden Arten negativ (`certificate.txt`).
- **(b) Block i an eine Stelle hängen, die es in S ohne i und in T ohne i gibt** (gleiche Blattaufteilung). Art = Abstand vom richtigen Platz in T (0 oder 1 Knoten) und Weg in S (1, 2, ≥ 3). Bei 9 Blöcken und **k = 12 unmöglich**: vier Paare, alle 6 Arten negativ (`certificate_place.txt`).
  Es liegt also nicht nur an kleinem k.

Beide Mischungen prüft `check_certificate.py` mit Brüchen statt Gleitkomma. *Nicht* ausgeschlossen sind Gewichte, die mehr von T und S sehen. Mit 1.920 feineren Arten (auch: liegt i in einer Kirsche von T oder S?) blieb das Programm bis 8 Blöcke, k = 4 lösbar,
aber der Spielraum fiel in zehn Runden von 9·10⁻⁴ auf 4·10⁻⁶, bei 143 benutzten Gewichten. Das sieht nach Auswendiglernen aus, nicht nach einem Satz.

## 3. Welche Umhängungen genügen?

**Regel R_r:** Ein einzelner Block B kommt an eine Stelle, die es in S − B und T − B gibt, höchstens r innere Knoten neben seinem richtigen Platz in T. r = 0 ist der richtige Platz selbst, dazu gehört jede Kirsche von T.

Gegenbeispiele, alle Blöcke haben 1 oder 2 Blätter. `check_radius.py` zählt alle Merkmale mit Sankoffs Algorithmus und ist unabhängig vom Suchprogramm geschrieben:

| (n, k) | T | S | Größen | bester Gewinn nach Abstand 0, 1, 2, … |
|---|---|---|---|---|
| (12, 3) | (0,((5,(6,(3,2))),(4,1))) | (0,(6,(5,(2,(1,(3,4)))))) | 1,2,2,2,2,2,1 | **−2**, 14, 0, 0, 0 |
| (15, 4) | (0,((7,(((2,6),1),3)),(4,5))) | (0,(1,(((6,4),(5,2)),(3,7)))) | 1, sonst 2 | **−8, 0**, 8, 0, −6, 12 (0 heißt: kein echter Gewinn) |
| (18, 5) | (0,((7,2),((8,(4,(3,(1,6)))),5))) | (0,(3,(((4,5),8),((1,7),(2,6))))) | alle 2 | **−40, −40, 0, −108, 0, −84**, 64 |

- Beim dritten Paar hilft **nur** die weiteste Stelle. (1,6) und (2,7) sind Kirschen an entgegengesetzten Enden von T, S enthält ((1,7),(2,6)). Es hilft, Block 1 neben Block 2 zu hängen, also zwei Blöcke, die in T fast maximal weit auseinanderliegen. Näher an T kommt S dadurch nicht erkennbar.
  E(S) = 2736, die beste Umhängung eines einzelnen Blocks gewinnt 64.
- r = 0 fällt auch bei großem k: k = 12, n = 39, T = (0,((5,(1,(3,(6,4)))),(2,7))), S = (0,(5,(3,((6,(2,(7,4))),1)))), Größen 1,1,2,28,2,1,2,2, bester Gewinn normiert −0,0139 (exakt gerechnet), mit r = 1 dagegen +0,247.
- **r = 1 hielt ab k = 6** in allen Suchen (8 bis 11 Blöcke, k = 6 bis 14), kleinster normierter Gewinn 0,023 bis 0,044. Zum Vergleich: Der knappste Nachbarbaum hat im Grenzfall 0,031. Die Gegenbeispiele oben verschwinden, sobald ein Block groß wird.
  Bei 10 und 11 Blöcken ist die Suche dünn (einige Tausend Paare).

> **Vermutung D₁ (inzwischen widerlegt, siehe `d1-widerlegt.md`).** Für k ≥ 6, n ≥ 3k + 3 und S ≠ T gibt es einen Block, den man an seinen richtigen Platz oder einen Knoten daneben hängen kann, so dass E echt sinkt.

D₁ ist schärfer als D und nennt höchstens etwa zehn Stellen je Block statt aller. Offen blieben dann k = 4 und 5 unterhalb der geprüften Schranke (`STATUS.md`), das sind endlich viele n. Welcher Block es ist, sagt D₁ nicht, und Abschnitt 2 zeigt, dass Mitteln mit einfachen Gewichten das nicht ersetzt.

## 4. Mit „höchstens k“ wird die Kirschenregel richtig

{i, j} sei eine Kirsche aus **zwei einzelnen Blättern** von T, die S nicht hat. S' entsteht aus S, indem man i neben j hängt. Über A_k(T) kann das schaden (−2 bei (12, 3)). Aber in jeder Rechnung galt

> **Vermutung K.** Σ_{t(x) ≤ j} (s − s') ≥ 0 für alle j und alle n, ohne die Bedingung n ≥ 3k + 3.

Geprüft: Zufallspaare für n = 8 bis 12 und gezielte Suche bis (21, 6). Das ist D für „höchstens k“ in Reichweite einer einfachen Regel. **Für Fischers Vermutung reicht es nicht:** Dass T bei „höchstens k“ gewinnt, folgt schon aus Lemma H. Gebraucht wird, dass die Summe von j = k − 1 nach j = k *wächst*, und genau das
geht verloren. Bei größeren Blöcken gilt K nicht für jede Richtung, schon bei n = 7 schadet manchmal eine der beiden.

> **Lemma F (behauptet).** Liegt zwischen i und j in S nur ein Nachbarschritt, S = ((i,C),(j,R)), S' = ((i,j),(C,R)), dann ist Σ_x z^{t(x)}(s − s') ≥ 0 für jedes reelle 0 < z < 1.

*Beweis.* T₀ sei T ohne i und j, y eine Färbung der übrigen Blätter, c(y) = l(y,T₀), r die Nachricht von T₀ an der Stelle der Kirsche, u_C, u_R ∈ {1, −1, 0} die Nachrichten von C und R in S. s − s' ist 1, wenn x_i = x_j ≠ u_C = u_R ≠ 0 (T-Gewicht z^c, falls r ≠ u_C, sonst z^{c+1}),
−1, wenn x_i = u_C ≠ x_j = u_R, beide ≠ 0 (Gewicht z^{c+1}), sonst 0. Die Summe ist also Σ_y z^{c(y)}·( z·u_Cu_R + (1−z)·[u_C = u_R ≠ 0, r ≠ u_C] ).
Der zweite Teil ist ≥ 0. Für den ersten: c ist ein kleinster Schnitt, also submodular in der Menge der a-Blätter, das Gewicht z^c erfüllt damit die Voraussetzung der FKG-Ungleichung (Fortuin, Kasteleyn, Ginibre 1971). u_C und u_R wachsen, wenn man Blätter auf a setzt, und haben wegen der Symmetrie a ↔ b Mittel 0.
Also ist Σ z^c u_Cu_R ≥ 0. ∎

Die FKG-Ungleichung war im Projekt bisher nicht benutzt. Für weiter entfernte i, j genügt sie nicht: Der Teil ohne den Faktor (1 − z) wird dann manchmal negativ (n = 8, gerechnet), und nur beide Teile zusammen blieben positiv.

## 5. Warum sich das nicht auf „genau k“ überträgt

**Formel.** Hängen am Weg zwischen den Blättern i und j in T die Teilbäume mit d_1, …, d_l Blättern und ist x = ±1, dann ist

    Σ_x z^{t(x)}·x_i·x_j = 2(1 − z)·X_{d_1+1}·…·X_{d_l+1}.

*Beweis.* Laufe den Weg von i nach j. Die Differenz „Nachricht a minus Nachricht b“, gewichtet mit x_i, ist am Anfang 2. Jeder Teilbaum multipliziert sie mit X_d + Y_d = X_{d+1} (`grosse-k-aus-m/BEWEIS.md`, (4)), der Schluss bei j mit 1 − z. ∎ An 40 zufälligen Raupen mit direktem Auszählen verglichen. Dass die Summe (1 − z) mal ein Produkt ist, stand schon in `nachbarweg.md`.

Für jedes reelle z < 1 und für „höchstens k“ sind zwei Blätter also nie negativ gekoppelt. Für „genau k“ steht da 2·([z^k] − [z^{k−1}]) des Produkts, und das kippt: Bei n = 3k + 3 und l gleich großen Teilbäumen ist es für k = 30, 100, 300 positiv bis l = 8 und **negativ ab l = 9**.
Sind alle Teilbäume bis auf einen einzelne Blätter, ist es schon ab l = 4 negativ. Weit entfernte Blätter von T haben in A_k(T) also lieber *verschiedene* Farben.
Damit fällt jedes Argument, das nur „die Blätter ziehen sich an“ benutzt (FKG, Submodularität). Ein Beweis von D muss den Einfluss der festen Zahl k selbst abschätzen. Das ist derselbe Verlust der Ordnung 1/n, an dem auch die Wege über H hängen (`rand-3k3.md`).

## 6. Was brauchbar bleibt

1. *Erledigt, D₁ ist widerlegt (`d1-widerlegt.md`).* Vermutung D₁ als neues, engeres Ziel. Sinnvoller nächster Schritt wäre ein Gegenspieler für D₁ bei k = 6 bis 8 mit 11 bis 13 Blöcken aus je zwei Blättern, denn dort lagen die Gegenbeispiele für kleinere k.
2. Vermutung K. Ein Beweis gäbe eine Kette S → … → T, auf der alle Koeffizienten von H fallen, vorerst nur, solange die Kirschen aus einzelnen Blättern bestehen.
3. Die exakten Mischungen aus Abschnitt 2 als schneller Test für neue Mittelungsregeln.

## 7. Wiederholen

```
cd umhaengen-regeln
python3 check_radius.py                                          # Abschnitt 3, Tabelle, 2 s
python3 check_certificate.py certificate.txt                     # Abschnitt 2a, 2 s (numpy, scipy)
python3 check_certificate.py certificate_place.txt place         # Abschnitt 2b, 3 s
g++ -O3 -march=native -ffast-math -std=c++17 moves.cpp -o /tmp/moves
/tmp/moves radius 9 6 21 1 100 1                                 # Blöcke, k, n, r, Sekunden, Startwert
/tmp/moves cherry 9 18 5 0 50 1                                  # Blöcke, n, k, z (0 = höchstens k), Sekunden, Startwert
python3 pair_sign.py                                             # Abschnitt 5
```
Ausgaben in `ergebnisse/`. Die Suchen laufen in Gleitkomma und sind Stichproben.
