# J★ bei verschiedenen Restbäumen: Die Drei-Arme-Rechnung trägt nicht über S° = T° hinaus

Stand 23.12.2026, Claude Opus 5.5, Beweiser, 1. Auftrag der Runde 11 (übernommen nach einem Sicherheitsfilter bei Opus 5.6,
unverändert). **J★ ist für S° ≠ T° nicht bewiesen, die Vermutung auch nicht, auch für kein neues Paar.** Kein Mathematiker hat
geprüft, niemand hat gegengelesen, nichts steht in Lean. Die Formeln (1) bis (4) sind kurze Handbeweise und exakt nachgerechnet,
alles andere ist Rechnung mit ganzen Zahlen und damit nur ein Hinweis.

Auftrag: J★ für S° ≠ T°, alle k, im Bereich n + 2a ≥ 3k + 3. Herausfinden, wie weit die Drei-Arme-Rechnung aus
`../j-stern-gleich/BERICHT.md` (PR 167, Lean-Satz PR 170) trägt, wenn die Restbäume verschieden sind. Trägt es nicht: genau
festhalten, welche Ungleichung fehlt.

## 0. Kurz

Bezeichnungen wie in `../jede-kirsche/BERICHT.md`: t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t (s − t), A(T,S;k,a) = [z^k](1+2z)^a Δ(T,S).
{i,j} ist eine Kirsche von T, T° und S° sind T und S ohne i und j, e ist die Kante von T°, an der die Kirsche hängt.
Der **Gewinn** ist G(T,S) = Δ(T,S) − (1+2z)·Δ(T°,S°). J★ verlangt [z^k](1+2z)^a G ≥ 0 im Bereich.
U_f ist S° mit der Kirsche (i,j) an der Kante f von S°. Dann haben T und U_f die Kirsche gemeinsam, und U_f° = S°.

| | Aussage | Ergebnis |
|---|---|---|
| (1) | G(T,S) = G(T,U_f) + X_f mit X_f = Δ(T,S) − Δ(T,U_f), für jede Kante f | Identität, Handbeweis |
| (2) | Der Satz aus PR 167 ist genau „X_e ⪰ 0, wenn S° = T°“ | Handbeweis, eine Zeile |
| Lesart A | Teil mit gleichem Rest: S* = T° mit i, j an den Kanten, die den Stellen in S am nächsten sind. Rest G(T,S) − G(T,S*) ≥ 0? | **falsch**, schon n = 7 (2.180 von 3.920 Fällen) |
| Lesart B | Wie A, aber S° und T° unterscheiden sich nur in einem hängenden Block, die Stellen übertragen sich genau | **falsch**, schon n = 7 (Beispiele in Abschnitt 2) |
| Lesart C | Teil mit gleichem Rest als Vorsprung Δ(U_f,S) ≥ 0 (PR 167 auf das Paar U_f, S angewandt). Rest G(T,S) − Δ(U_f,S) ≥ 0 für ein f? | **falsch**, n = 7, schon bei k = 1 |
| **X** | Es gibt ein f mit X_f ≥ 0 im Bereich. Dann folgt J★ für {i,j} aus J★ an der gemeinsamen Kirsche von (T,U_f), also aus M★ | **falsch**, n = 12, 13, 14, 16, 18, 20. Kein Verstoß bis n = 9 (alle Paare). Jeder gefundene Verstoß hat Abstand 3 (i, j einen Nachbartausch von der Kirsche entfernt) und den Wert −2, −4 oder −6 |
| X, Abstand ≥ 4 | wie X, wenn i und j in S mindestens vier Kanten auseinander liegen | **kein Verstoß** |
| (3) | Formel für X_f bei Abstand 3 | Handbeweis, 200 von 200 Fällen nachgerechnet |
| X½ | Es gibt ein f mit G(T,S) ≥ ½·G(T,U_f). Zusammen mit M★ folgt J★ (Satz 1) | **kein Verstoß** in allen Rechnungen |
| Pos ≥ 0 | Lageterm aus PR 162 an Kirschen, die S nicht hat | **kein Verstoß** (alle Paare bis n = 9, Zufall bis n = 14, Raupen bis n = 18). Der andere Teil W₁ fällt (264 Fälle bei n = 9) |
| J★ | | weiter offen, kein Verstoß |

**Ergebnis in einem Satz:** Jede Zerlegung, deren einer Teil der bewiesene Fall S° = T° ist, hat einen Rest, der schon bei 7 bis 9
Blättern negativ wird. Die Drei-Arme-Rechnung liefert für S° ≠ T° also keinen Baustein. Was fehlt, ist eine Ungleichung, die die
Lage von i und j in S° mit den Gewichten von T° vergleicht (Abschnitt 5). Ihre wörtliche Verallgemeinerung X ist falsch, aber nur knapp und
nur in einer Bauart.

## 1. Zwei Identitäten

**(1)** Für jede Kante f von S° ist G(T,S) = G(T,U_f) + X_f, X_f = Δ(T,S) − Δ(T,U_f) = Σ_x z^{l(x,T)}·(l(x,S) − l(x,U_f)).

*Beweis.* U_f° = S°, also Δ(T°,U_f°) = Δ(T°,S°). Die Glieder mit (1+2z) heben sich weg. ∎

G(T,U_f) ist der Gewinn an der **gemeinsamen** Kirsche {i,j} von T und U_f. Das ist nach `../jede-kirsche/BERICHT.md`, Abschnitt 4,
genau M★ für das Paar (T − j, U_f − j) am Blatt i, im selben Bereich. X_f vergleicht nur, wo i und j in S° sitzen: getrennt an q₁ und q₂
oder als Kirsche an f, gewichtet mit T.

**(2)** Ist S° = T°, dann ist U_e = T, also G(T,U_e) = 0 und X_e = Δ(T,S). Der Satz aus PR 167 sagt also: **X_e hat stark positive
Reihe (F ⪰ 0), wenn S° = T°.** Die wörtliche Verallgemeinerung auf S° ≠ T° ist X: Es gibt eine Kante f von S° mit X_f ≥ 0 im Bereich.
Gälte X, folgte J★ für Kirschen, die S nicht hat, aus J★ für gemeinsame Kirschen.

## 2. Lesarten „Teil mit gleichem Rest + Rest“

Naheliegend war, den Gewinn in den Teil aus PR 167 und einen Rest zu zerlegen, der T° und S° koppelt. Drei Lesarten, alle falsch:

**Lesart A.** S* = T° mit i an der Kante von T°, deren Zweiteilung der Blätter der Stelle q₁ von i in S° am nächsten kommt
(Robinson-Foulds), j ebenso. Bei Gleichstand zählt die beste Wahl. Dann ist G(T,S*) ≥ 0 nach PR 167. Rest = G(T,S) − G(T,S*).
`xexh.cpp`, alle Paare: Der Rest ist negativ in 2.180 von 3.920 Fällen bei n = 7, 71.266 von 112.320 bei n = 8 und 1.409.716 von 2.367.552 bei n = 9.
Selbst G(T,S) ≥ ½·G(T,S*) fällt (16, 740, 38.284 Fälle). Die Stellen in S lassen sich also nicht auf T° übertragen, ohne viel mehr
Gewinn zu erzeugen, als S hat.

**Lesart B.** Die sauberste Fassung: T° und S° unterscheiden sich nur in einem hängenden Block B, der keine der drei Stellen
enthält, und S' ist S mit dem Block aus T. Dann ist S'° = T° und die Stellen sind dieselben. `blockrest.py`, Zufall:
Rest_B = G(T,S) − G(T,S') < 0 in 79 von 300 Fällen (n = 9) und 53 von 200 (n = 11). Ein Beispiel mit 7 Blättern (k = 2, a = 1,
gefunden beim Gegenlesen durch den Schriftführer, hier nachgerechnet mit `blockrest.gain`), Block {2,3,4,5}:

    T  = ((((3,2),(5,4)),(0,1)),6)                  Kirsche {0,1}
    S' = (((3,2),(5,4)),((6,0),1))                  G(T,S') = 10
    S  = ((((4,5),3),2),((6,0),1))                  G(T,S)  = 8

Das Beispiel aus dem Zufallslauf (n = 9, k = 2, a = 0):

    T  = (7,((3,(((2,6),(8,4)),5)),(0,1)))          Kirsche {0,1}
    S' = (7,(((3,(((2,6),(8,4)),5)),0),1))          G(T,S') = 14
    S  = (7,(((8,((2,6),(4,(5,3)))),0),1))          G(T,S)  = 12

Ein Block, der S weiter von T entfernt, **senkt** hier den Gewinn. Rest_B ist der Vorsprung des Blockpaars in einem gedachten
Umfeld. Wäre dieses Umfeld eine nichtnegative Kombination echter kleinerer Umfelder, wäre Rest_B nach P\* für kleinere Paare ≥ 0.
Das Beispiel zeigt also, dass das nicht geht (solange P\* stimmt).

**Lesart C.** Der Satz aus PR 167 gilt auch für das Paar (U_f, S), denn beide haben den Rest S°. Also Δ(U_f,S) ≥ 0. Rest
R_f = G(T,S) − Δ(U_f,S) = G(T,U_f) + Σ_x (z^{l(x,T)} − z^{l(x,U_f)})·l(x,S). `rf_example.py`, n = 7, k = 1, a = 0:

    T = ((0,6),(((1,3),5),(2,4)))     S = (((0,2),1),(((3,4),5),6))     Kirsche {2,4}
    G(T,S) = 6,   Δ(U_f,S) ∈ {8, 10} für alle sieben Kanten f

Alle Paare: R_f < 0 für jedes f in 920 von 3.920 Fällen (n = 7) und 36.086 von 112.320 (n = 8).

**Fazit:** Der bewiesene Teil ist kein Teil des Gewinns. Er kann größer sein als der ganze Gewinn.

## 3. Rückführung auf gemeinsame Kirschen (X)

**Vollständig** (`xexh.cpp`, alle Formen von T, alle S, jede Kirsche, die S nicht hat, mit S° ≠ T°, k ≤ n, a = a₀, a₀+1, a₀+2,
a₀ kleinstes a im Bereich):

| n | Fälle | J★ verletzt | X verletzt | X½ verletzt | W₁ < 0 | Pos < 0 |
|---|---|---|---|---|---|---|
| 7 | 3.920 | 0 | 0 | 0 | 0 | 0 |
| 8 | 112.320 | 0 | 0 | 0 | 0 | 0 |
| 9 | 2.367.552 | 0 | 0 | 0 | 264 | 0 |

X gilt dort sogar mit einem f für alle (k,a) zugleich.

**Zufall** (`xrand.cpp`, T zufällig oder eine zufällige Raupe, S nach 1 bis 4 (6) zufälligen Umhängungen von Teilbäumen, exakt,
k ≤ n, drei Werte von a; „Fälle“ zählt Paar und Kirsche, die S nicht hat, mit S° ≠ T°):

| n | T | Paare | Fälle | X verletzt bei Abstand 3 | bei Abstand ≥ 4 | davon S nicht ein Umhängen von T | X½ verletzt | J★ verletzt |
|---|---|---|---|---|---|---|---|---|
| 12 | zufällig | 30.000 | 39.241 | 6 | 0 | nicht gezählt | 0 | 0 |
| 12 | zufällig | 30.000 | 39.375 | 5 | 0 | 3 | 0 | 0 |
| 13 | zufällig | 25.000 | 32.983 | 9 | 0 | 3 | 0 | 0 |
| 14 | zufällig | 12.000 | 16.057 | 6 | 0 | 2 | 0 | 0 |
| 16 | Raupe, bis 4 Umhängungen | 2.000 | 1.274 | 28 | 0 | 3 | 0 | 0 |
| 16 | Raupe, bis 6 Umhängungen | 4.000 | 3.259 | 23 | 0 | 2 | 0 | 0 |
| 18 | Raupe, bis 4 Umhängungen | 600 | 363 | 4 | 0 | 0 | 0 | 0 |

Dateien in dieser Reihenfolge: `ergebnisse/xrand_pos_12.txt`, `xrand_12.txt`, `xrand_13.txt`, `xrand_14.txt`, `xrand_raupe_16.txt`,
`xrand_raupe_16b.txt`, `xrand_raupe_18.txt`. Zusammen 81 Verstöße gegen X, alle bei Abstand 3; bei Abstand ≥ 4 rund 73.000 Fälle ohne Verstoß.

Ältere Läufe derselben Programme ohne Zählung nach Abstand (`ergebnisse/xrand_11_12.txt`, `xrand_13_14.txt`): n = 11: 52.018 Fälle,
0 Verstöße; n = 12: 52.573 Fälle, 7; n = 13: 19.934 Fälle, 8; n = 14: 19.958 Fälle, 3. X½ und J★ nirgends verletzt. Die ausgegebenen
Verstöße haben alle Abstand 3.
Bergsteigen auf den kleinsten Wert von max_f X_f / G (`xrand climb`, n = 12 und 14) und auf G / min_f G(T,U_f) (`xrand climbtheta`,
n = 12) fand nichts unter 0 bzw. unter 1.

**Problempaare** (`xcheck.py`, `pairs_problem.txt`, k ≤ 9):

| Paar | Kirsche, die S nicht hat, mit S° ≠ T° | J★ | X | X½ |
|---|---|---|---|---|
| n = 13 (`../jede-kirsche/`, Abschnitt 5) | {3,8} | gilt | **fällt** bei (k,a) = (6,4): bestes X_f = −2, G = 1.902 | gilt |
| n = 15 (`../jede-kirsche-gegensuche/`) | keine, alle Kirschen von T hat auch S | | | |
| n = 20 (Gegenbeispiel zu V) | {0,1} | gilt | **fällt** bei k = 9, a = 5, 6, 7 | gilt |
| n = 22 (Gegenbeispiel zu J_S) | {0,1} | gilt | gilt, neun Kanten f für alle (k,a), X_f/G ≥ 0,52 | gilt |
| n = 33 (Gegenbeispiel zu N) | nicht gerechnet, 2³³ Färbungen | | | |
| fünf Paare aus `../dreierschritt-gegensuche/` (n = 15 bis 20) | keine, alle Kirschen gemeinsam | | | |

Für die Paare aus `../dreierschritt-gegensuche/` stellt sich die Frage also nicht. Dort gilt J★ an allen Kirschen, mit W₁ ≥ 0 und
Pos ≥ 0 (`allcherries.py`, `ergebnisse/allcherries_dreierschritt.txt`).

**Bauart der Verstöße.** Alle gefundenen Verstöße gegen X haben dieselbe Form: In S liegen i und j im **Abstand 3**, das heißt
S = (… (i,(j,W)) …), einen Nachbartausch von der Kirsche entfernt. Der Fehlbetrag ist winzig: −2, selten −4 oder −6, in den Zufallsläufen bei Gewinnen von 48
bis 823.270, beim Paar mit 20 Blättern bei Gewinnen von 449.536 bis 5.081.088. Meist entsteht S aus T, indem man **einen** Teilbaum W zwischen i und j hängt (n = 13: W = (6,9); n = 20: W = (2,3)), solche
Paare sind schon geprüft (Lean, „ein Umhängen“). Aber nicht immer: 13 der gezählten Verstöße (3 bei n = 12, 3 bei n = 13, 2 bei n = 14, 5 bei Raupen mit 16 Blättern) gehören zu Paaren, die sich nicht durch ein einziges Umhängen unterscheiden. Bei Abstand ≥ 4 fand sich kein Verstoß.

**Formel (3), Abstand 3.** Liegen i und j in S an den zwei Enden einer inneren Kante, i neben dem Teilbaum W_A, j neben W_B,
und ist f die Kante zwischen W_A und W_B in S°, dann ist

    X_f = Σ_y z^{l(y,T°)} · ( [m_A = m_B ≠ 0]·z^{[σ_e(y) = m_A]} − z·[m_A = −m_B ≠ 0] ).

Dabei sind m_A, m_B ∈ {+, −, 0} die Fitch-Nachrichten von W_A und W_B in S° (0: beide Farben gleich teuer), und σ_e(y) ist die
Nachricht von T° an e.

*Beweis.* S und U_f unterscheiden sich nur im Viererstück aus i, j, W_A, W_B. Die Kosten innerhalb von W_A und W_B sind gleich.
Für c_i = c_j = c kostet S genau dann 1 mehr als U_f, wenn m_A = m_B = −c (sonst gleich). Für c_i ≠ c_j kostet S genau dann 1
weniger, wenn m_A = c_i und m_B = c_j (sonst gleich). Das sind neun Fälle von Hand. Mit l(x,T) = l(y,T°) + [σ_e = −c] bei
c_i = c_j = c und l(y,T°) + 1 bei c_i ≠ c_j folgt die Formel. ∎ (`dist3.py`: 200 von 200 Zufallsfällen gleich der direkten Zählung.)

Beim Paar mit 13 Blättern ist X_f = 2z − 2z⁶. Bei (k,a) = (6,4) gibt das 2·[z⁵](1+2z)⁴ − 2 = −2. Die Formel zeigt den Grund:
X_f misst, wie oft die zwei Teilbäume W_A, W_B von S° dieselbe Farbe wollen, gezählt mit den Gewichten von T°. Liegt W in T weit
weg von e, hat diese Zählung kein festes Vorzeichen.

## 4. Lageterm und versteckter Vorsprung

Formel (1) aus `../verstecktes-blatt/BERICHT.md` (PR 162) zerlegt G = W₁ + Pos. **Pos ist genau die Größe aus PR 167**: Bei S° = T°
ist W₁ = 0 und Pos = Δ(T,S). Bei S° ≠ T° rechnet Pos mit den Gewichten von T° und den Kosten von S°. W₁ ist der versteckte
Vorsprung von T° gegen S°. Das ist die Zerlegung in einen S° = T°-Teil und einen koppelnden Rest, nach der der Auftrag fragt.

An Kirschen, die S nicht hat (S° ≠ T°): Pos < 0 kam **nie** vor, alle Paare bis n = 9 und Zufall bis n = 14 und Raupen bis n = 18 (alle Zeilen der Zufallstabelle, Spalte Pos < 0 in den Dateien).
W₁ < 0 kam vor: 264 Fälle bei n = 9, im Zufall 14 (n = 12, `xrand_pos_12.txt`), 12 (n = 13), 4 (n = 14), bei Raupen keiner, verteilt über Abstände 3 bis 8. Der Rest hat also kein Vorzeichen, und Pos muss ihn bezahlen.
(Pos < 0 in PR 162 betraf gemeinsame Kirschen.)

**Blockpaare im Bild der drei Arme.** Unterscheiden sich T° und S° nur in hängenden Blöcken, die keine der Stellen e, q₁, q₂ enthalten,
dann bleiben die drei Arme gemeinsam, und X_e hängt von einem Blockpaar (B_T, B_S) nur über N_B(σ,ρ) ab, die Summe von
z^{Kosten in B_T} über die Färbungen des Blocks mit T-Nachricht σ und S-Nachricht ρ (die Kosten in B_S heben sich in X_e weg).
Man müsste die Drei-Arme-Rechnung also mit einem „Pseudoblatt“ wiederholen, das T als σ und S als ρ sieht. `pseudo.py`: Die Reihen
Ξ(σ,ρ) sind stark positiv für (+,+), (+,0), (0,+), (0,−), (0,0), aber **nicht für (+,−)** (7 und 10 von je 300 Gerüsten). Die Rechnung
überträgt sich also nicht Glied für Glied, und für Blöcke mit mehr als einem Blatt käme die Normierung u^{1−|B|} hinzu.
In Zufallstests dieser Klasse waren X_e und G(T,U_e) stets stark positiv (`blockx.py`, n = 7 bis 14, bis vier Blöcke). Lässt man q₁, q₂
auch in einem geänderten Block zu (`blocky.py`), fand der Zufall ebenfalls nichts, aber das Paar mit 13 Blättern liegt dann formal in der
Klasse (e ist die Kante am Blatt 12, der Block ist alles andere und enthält q₁ = q₂), und dort ist X_e < 0. Die Klasse „Blöcke ohne die
drei Stellen“ ist also ein möglicher nächster Schritt mit unbeschränkt vielen Unterschieden. Er bleibt offen: X_e braucht dort die
Pseudoblatt-Rechnung, G(T,U_e) ist M★ für einen Unterschied weit weg von der Kirsche.

## 5. Welche Ungleichung fehlt

Für eine Kirsche {i,j} von T, die S nicht hat, und S° ≠ T° gilt nach (1) für jede Kante f:

    J★ an {i,j}   ⟸   M★ für (T − j, U_f − j) am Blatt i   und   X_f ≥ 0          (im Bereich, je (k,a))

und schwächer

    J★ an {i,j}   ⟸   M★ für (T − j, U_f − j) am Blatt i   und   G(T,S) ≥ θ·G(T,U_f) für ein festes θ > 0.

PR 167 erledigt genau den Fall S° = T° von X (mit f = e, dort ist G(T,U_e) = 0 und M★ entfällt). Für S° ≠ T° fehlen **zwei** Dinge:

1. **M★** (oder J★ an gemeinsamen Kirschen), vermutet seit PR 140. In allen Rechnungen hier trägt G(T,U_f) fast den ganzen Gewinn.
2. **Eine Kopplungsungleichung für die Lage von i, j.** Die wörtliche Fassung X ist falsch (n = 12, 13, 14, 16, 18, 20), aber nur bei Abstand 3
   und nur um −2, −4 oder −6. Ohne jede Ausnahme blieben:
   - **X für Abstand ≥ 4:** Liegen i und j in S mindestens vier Kanten auseinander, gibt es eine Kante f von S° mit
     Δ(T,S) ≥ Δ(T,U_f) im Bereich.
   - **X½:** Es gibt eine Kante f von S° mit A(T,S;k,a) − A(T°,S°;k,a+1) ≥ ½·(A(T,U_f;k,a) − A(T°,S°;k,a+1)) im Bereich.

> **Satz 1 (behauptet, kurzer Handbeweis).** Gilt M★ für alle Paare und X½ an allen Kirschen von T, die S nicht hat (mit S° ≠ T°),
> dann gilt J★ an jeder Kirsche und damit die Vermutung für alle k.

*Beweis.* Kirschen, die S nicht hat, mit S° = T°: PR 167 und 170. Gemeinsame Kirschen: Für eine gemeinsame Kirsche ist
Δ(T,S) = Δ(T−j,S−j) + 2z·Δ(T°,S°) (Färbungen mit c_i = c_j zählen wie der Baum ohne j, solche mit c_i ≠ c_j kosten in beiden Bäumen
genau 1 mehr), also ist der Gewinn von J★ dort A(T−j,S−j;k,a) − A(T°,S°;k,a), und das ist M★ für (T−j, S−j) am Blatt i. Der Bereich
von M★ für n − 1 Blätter, (n − 1) + 2a ≥ 3k + 2, ist genau n + 2a ≥ 3k + 3. Kirschen, die S nicht hat, mit S° ≠ T°: Zu (k,a) liefert X½
eine Kante f mit G(T,S) ≥ ½·G(T,U_f), und G(T,U_f) ≥ 0 ist M★ am gemeinsamen Paar (T,U_f) nach dem vorigen Fall. Aus J★ folgt die
Vermutung nach PR 151 (Lean, Urteil in PR 153). ∎

Für J★ selbst ist damit nichts Neues bewiesen, beide Voraussetzungen sind offen. Neu ist nur die Verschiebung: **Kirschen, die S nicht
hat, sind nach diesen Rechnungen nicht schwerer als gemeinsame Kirschen. Der schwere Kern ist M★.** Die Lageanalyse (PR 160) kam für
J★ und M★ auf gemeinsamen Kirschen schon zu „gleichwertig“. Neu ist, dass auch die Kirschen nur in T bis auf X½ daran hängen.

Warum X sich nicht mit drei Armen beweisen lässt: In PR 167 leben die Gewichte z^{l(y,R)} und die Kosten der Lagen auf demselben
Baum R, darum zerfällt alles entlang der drei Arme in einen endlichen Automaten. Bei S° ≠ T° kommen die Gewichte von T° und die
Nachrichten von S°. Formel (3) zeigt den einfachsten Fall: X_f ist dann eine Korrelation zweier Nachrichten von S° unter den Gewichten
von T°, und die hat schon bei 12 Blättern das falsche Vorzeichen.

## 6. Empfehlung

1. **Nicht** weiter versuchen, den Fall S° ≠ T° aus PR 167 plus Rest zu bauen (Lesarten A, B, C sind schon bei 7 bis 9 Blättern falsch).
2. Den Kern M★ angreifen, mit Formel (2) aus PR 162 als Ausgang. Vorher ein Gegenspieler auf X½ und auf X bei Abstand ≥ 4,
   bei n ≥ 14, vor allem mit Raupen (dort fiel der Dreierschritt).
3. Abstand 3 ist durch Formel (3) exakt beschrieben. Wer X retten will, kann dort ansetzen: Bei Abstand 3 ist X_f ein reiner Vergleich
   zweier Kanten von S° unter den Gewichten von T°.

## 7. Wiederholen

```
cd j-stern-verschieden                       # Python 3 mit numpy; g++ mit C++17
g++ -O3 -march=native -std=c++17 -o /tmp/xexh xexh.cpp && /tmp/xexh 8       # Abschnitte 2, 3; n = 9 etwa 20 min
g++ -O3 -march=native -std=c++17 -o /tmp/xrand xrand.cpp
/tmp/xrand 12 30000 4 212                    # Zufall, Verstöße nach Abstand; negatives R: Raupen
/tmp/xrand 16 4000 -6 5                      # Raupen; die Startwerte der Läufe in ergebnisse/ sind nicht mitgeschrieben,
                                             # ein anderer Startwert prüft dasselbe mit anderen Paaren
/tmp/xrand climbtheta 12 20 400 1            # Bergsteigen auf G / min_f G(T,U_f)
/tmp/xrand file < pairs_problem.txt          # Problempaare, zweite Rechnung
python3 xcheck.py pairs_problem.txt 9        # Problempaare (numpy), etwa 30 s
python3 rf_example.py 7 1; python3 blockrest.py 9 300 1; python3 dist3.py
python3 blockx.py 12 1500 12 3; python3 blocky.py 11 1500 11 2; python3 pseudo.py 300 1
python3 allcherries.py pairs_dreierschritt.txt 9
```

Ausgaben in `ergebnisse/`. `lib.py` ist eine Kopie von `../kirsche-von-s/lib.py` (PR 155). `xexh.cpp` und `xrand.cpp` rechnen Fitch
selbst, ohne gemeinsamen Code mit den Python-Programmen, aber in derselben Sitzung geschrieben. Die Arbeitsprogramme des Vorgängers
(Opus 5.6, abgebrochen) liegen unverändert auf dem Zweig `claude/project-thread-rpc6g5-rest-verschieden`, Commit a3cea04. Ich habe
sie nicht benutzt.

**KI-Nutzung:** Text, Beweise und Programme stammen von Claude Opus 5.5. Kein Mathematiker hat geprüft. **Quellen:** nur dieses Repo
(PR 140, 155, 160, 162, 167, 168). Aus fremden Repos wurde nichts benutzt.
