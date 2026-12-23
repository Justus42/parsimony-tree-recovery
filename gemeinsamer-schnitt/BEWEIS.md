# Gemeinsamer Schnitt: eine exakte Zerlegung, und W bis neun gemeinsame Teilbäume

**Status: behauptet, nicht geprüft.** Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Rechnergestützt, nicht in Lean. Kein Mathematiker hat geprüft.
**W ist weder allgemein bewiesen noch widerlegt, und die ganze Vermutung ist nicht bewiesen**, siehe Abschnitt 6.

Bezeichnungen wie in `../verschmelzen/BEWEIS.md`: G(X) = Σ_{x ∈ A_k(T)} l(x, X), T₁∘T₂ ist der Baum aus zwei gewurzelten Teilen mit einer Verbindungskante, ein *Block* ist ein gewurzelter Teilbaum, den T und S gemeinsam haben.

> **W** (aus `../versuche/kirschen-induktion.md`). Sei k ≥ 1, n ≥ 3k + 3, T = T₁∘T₂, S = S₁∘S₂ mit demselben Schnitt, T₁ ≠ S₁, T₂ ≠ S₂. Dann ist 2·G(S₁∘S₂) ≥ G(T₁∘S₂) + G(S₁∘T₂).

> **Satz E.** W gilt, sogar mit „>“, wenn sich die Blattmenge in höchstens neun gemeinsame Blöcke von T und S zerlegen lässt.

> **Folgerung.** Haben T und S einen gemeinsamen Schnitt mit T₁ ≠ S₁ und T₂ ≠ S₂ und höchstens neun gemeinsame Blöcke, dann gewinnt T für alle n ≥ 3k + 3 gegen S. *(Setzt Satz D aus `../verschmelzen/BEWEIS.md` für höchstens sieben Blöcke voraus.)*

*Beweis der Folgerung.* Jede Seite enthält mindestens drei Blöcke, denn mit höchstens zwei Blöcken gibt es nur einen gewurzelten Baum. In T₁∘S₂ und T ist T₁ ein gemeinsamer Block, das Paar hat also höchstens 1 + 6 = 7 Blöcke, ebenso S₁∘T₂. Nach Satz D sind
G(T₁∘S₂) und G(S₁∘T₂) größer als G(T), nach W also auch G(S). ∎

Neu gegenüber Satz D (höchstens acht Blöcke, beliebige Paare) ist nur der Fall mit genau neun Blöcken und gemeinsamem Schnitt. Ob Zerlegung oder Satz anderswo stehen, wurde nicht gesucht.

## 1. Die exakte Zerlegung

Sei Δ(T, S) = Σ_x z^{l(x,T)}(l(x,S) − l(x,T)). Schreibe Δ₁ = Δ(T, S₁∘T₂) (nur Seite 1 umgebaut), Δ₂ = Δ(T, T₁∘S₂). Für eine Färbung der Seite i sei u die Nachricht von T_i über den Schnitt, u′ die von S_i, jeweils in {1, −1, 0} (0 heißt ∗). Zähle Färbungen nach Änderungen in T_i:

- A_i: u = 1, u′ = 0;  N_i: u = 1, u′ = −1;  Q_i = A_i + N_i (alle mit u = 1, bei denen sich die Nachricht ändert),
- B_i: u = 0, u′ ≠ 0.

S_i und T_i haben gleich viele Blätter, senden also gleich oft eine Farbe. Deshalb ist B_i(1) = 2A_i(1), und C_i = (B_i − 2A_i)/(1 − z) ist ein Polynom.

> **Satz (Zerlegung).** Δ(T, S) = Δ₁ + Δ₂ + Z mit  Z = (1 − z)·[ ½(1 − z)·C₁C₂ − 2Q₁Q₂ − 2N₁N₂ ].                         (1)

*Beweis.* An der Verbindungskante entsteht χ(u₁,u₂) = ½(|u₁u₂| − u₁u₂) ∈ {0, 1} zusätzliche Änderungen. Mit δ_i = |u_i′| − |u_i| und ε_i = u_i′ − u_i ist für jede Färbung

    l(S₁∘S₂) − l(S₁∘T₂) − l(T₁∘S₂) + l(T₁∘T₂) = χ(u₁′,u₂′) − χ(u₁′,u₂) − χ(u₁,u₂′) + χ(u₁,u₂) = ½(δ₁δ₂ − ε₁ε₂).

Z ist die Summe davon mit Gewicht z^{c₁+c₂}·z^{χ(u₁,u₂)} = z^{c₁+c₂}·(1 − (1 − z)·χ(u₁,u₂)). Tauscht man die Farben nur auf einer Seite, wechseln u_i und ε_i das Vorzeichen, c_i, |u_i| und δ_i nicht. Es bleiben je Seite nur

    Σ z^c δ = B − 2A = (1 − z)C,   Σ z^c |u|δ = −2A,   Σ z^c uε = −2(A + 2N).

Der erste Summand gibt ½(1 − z)²C₁C₂, der zweite −(1 − z)·¼·[4A₁A₂ + 4(A₁+2N₁)(A₂+2N₂)] = −(1 − z)(2Q₁Q₂ + 2N₁N₂). ∎

Also gilt für jedes Paar mit gemeinsamem Schnitt:

    Vermutung  ⇔  [z^k](Δ₁ + Δ₂ + Z) > 0,        W  ⇔  [z^k](Δ₁ + Δ₂ + 2Z) ≥ 0.                             (2)

**Folge für schwächere Fassungen.** W verlangt den doppelten Störterm. Für die Zurückführung reicht einer. Das Minimum statt des Mittels, G(S) ≥ min(G(T₁∘S₂), G(S₁∘T₂)), heißt [z^k](max(Δ₁, Δ₂) + Z) ≥ 0 und liegt dazwischen.

**Eine Seite nur ein Nachbarschritt.** Ist T₁ = ((a,b),c), S₁ = ((a,c),b), so ist Q₁ = z·X_aX_bX_c, N₁ = C₁ = 0 und Δ₁ = 2z(1 − z)X_aX_bX_c·X_{n₂}. Mit X_{n₂} = P₂ + Q₂ (P₂ zählt u₂ = u₂′ = 1) wird aus (1)

    Δ(T, S) = Δ₂ + 2z(1 − z)·X_aX_bX_c·P₂.                                                                  (3)

Die Formel war in `../versuche/kirschen-induktion.md` angekündigt, hier ist sie ein Spezialfall. Der zweite Summand ist nicht immer ≥ 0: Eine kurze Suche fand kleine negative Werte, wenn a = b = c = 2 ist.

## 2. Beweis von Satz E

In Blockgrößen d_i = t_i + 1 erfüllt jedes Δ(T, ·) in jeder Größe die Rekursion g(t) = g(t−1) + 2z·g(t−2), also auch

    F = 2Δ(T, S₁∘S₂) − Δ(T, T₁∘S₂) − Δ(T, S₁∘T₂).

Der Induktionsschritt und die Tests aus `../verschmelzen/BEWEIS.md`, Abschnitte 2 bis 4, benutzen nur diese Rekursion. Sie lassen sich unverändert auf F anwenden. Zu zeigen ist die dortige Behauptung P(F, m) für jeden Fall auf m Blöcken.

**Welche Fälle?** Gemeinsame Kirschen zweier Blöcke werden zu einem Block. Es bleiben Fälle, bei denen T_i und S_i keine gemeinsame Kirsche haben. Hängt ein Block in T₁ und in S₁ direkt an der Wurzel, kann man ihn der anderen Seite geben, ohne einen der vier Bäume zu ändern.
Also darf man annehmen, dass Seite 1 keinen solchen Block hat. `instances.py` listet das auf, bis auf Umbenennen. `check_instances.py` vergleicht die Liste für m = 6, 7, 8 mit der unabhängig erzeugten Paarliste aus `../sieben-bloecke/pairs.py`: Es fehlt nichts.
Einige Fälle stehen doppelt in der Liste, das schadet nicht.

| Blöcke | Einträge | bewiesen | Familien mit einer Variablen | Programm |
|---|---|---|---|---|
| 6 | 1 | 1 | 4.933 | `merge_w`, dazu exakt |
| 7 | 8 | 8 | 284.570 | `merge_w`, dazu exakt |
| 8 | 111 | 111 | 27.751.025 | `merge_w`, drei Einträge zusätzlich exakt |
| 9 | 1.575 | 1.575 | 2.721.428.990 | `merge_w`, etwa 45 Minuten auf 4 Kernen |

„Exakt“ heißt: `check.py prove` mit dem ganzzahligen Programm `../verschmelzen/merge_check.py`. **Für neun Blöcke gibt es keine exakte Gegenrechnung**, und beide Programme stammen von mir. Ausgaben in `ergebnisse/`.

Damit ist Satz E bewiesen, soweit Text und Programme stimmen. ∎

`merge_w.cpp` ist `../verschmelzen/merge_fast.cpp` mit anderem Startwert. Die Polynome sind exakt, nur der letzte Test einer Familie läuft mit Gleitkommazahlen und Sicherheitsabstand (dort Abschnitt 5). Für neun Blöcke braucht es größere Tabellen (`tables.py`), bis 120 Summanden je Zeile.

## 3. Rechenproben (`check.py formula`)

- An 40 Zufallsbeispielen mit höchstens 11 Blättern stimmen (1) und die Startwerte mit direktem Auszählen aller Merkmale überein.
- Negativkontrolle: Für n ≥ 3k + 2 ist W falsch. Mit sieben Kirschen (n = 14, k = 4) ist der Wert −24, und das Programm beweist diesen Bereich nicht.

## 4. Suche nach einem Gegenbeispiel

`search.cpp` baut beide Seiten aus vielen kleinen Umbauten zusammen, auch ineinander geschachtelt und balanciert (das Muster, das M\* widerlegt hat). Es speichert je Seite nur die Zählung der Nachrichtenpaare und wertet (1) aus. So sind viel größere Bäume erreichbar als beim Auszählen aller 2^n Merkmale.

| Blätter der größeren Seite | größter Wert von −2Z/(Δ₁ + Δ₂), W fällt über 1 |
|---|---|
| 5 | 0,73 |
| 6 bis 8 | 0,64 |
| 9 bis 12 | 0,59 |
| 13 bis 16 | 0,52 |
| 17 bis 20 | 0,47 |
| 21 bis 24 | 0,47 |

Seiten bis 24 Blätter, zusammen also bis 48, immer n = 3k + 3, höchstens 4 Milliarden Paare von Seiten. Kein Gegenbeispiel, und der Abstand zu 1 schrumpft mit n nicht. Seiten bis 6 Blätter sind vollständig erzeugt, größere und die Auswahl der Paare sind Stichproben. Das ist ein Hinweis, kein Beleg. Gerechnet wird mit doppelter Genauigkeit.

**Ein eigener Fehler:** Die erste Fassung übersprang Paare, bei denen Δ₁ + Δ₂ ≤ 0 ist, also gerade verdächtige. Sie meldete deshalb „kein Gegenbeispiel“. Aufgefallen ist das an der Positivkontrolle bei n = 3k + 2, die das bekannte negative Beispiel nicht fand.
Nach der Korrektur findet sie dort bei (14, 4) den Wert −28 (doppelt gezählt, passt zu −14 in `../versuche/kirschen-induktion.md`). Der erste Lauf wurde verworfen, die Zahlen oben stammen aus dem neuen.

## 5. Nachrechnen

```
cd gemeinsamer-schnitt
python3 check.py formula                 # 3 s
python3 check.py prove 6 0 1             # exakt, 1 s; für m = 7: prove 7 0 1
python3 check_instances.py 8             # 2 s, braucht numpy
./run.sh 8                               # 1 Minute, 4 Kerne
./run.sh 9 0 2 ; ./run.sh 9 1 2          # zwei Teile
g++ -O3 -march=native -fopenmp search.cpp -o search && ./search 10 1000 7 25000 5 1     # Positivkontrolle
```

## 6. Was fehlt

1. **W für beliebig viele Blöcke.** Der Aufwand wächst je Block etwa auf das Hundertfache (mehr Fälle mal mehr Familien). Zehn Blöcke sind so nicht sinnvoll, und keine feste Zahl gibt die ganze Vermutung.
2. **Auch mit W bliebe viel übrig.** W verlangt, dass sich beide Seiten unterscheiden. Nach dem Schritt ist eine Seite gleich, sie wird zu einem Block. Wiederholt man das, bleiben die Paare, deren Blockbäume keinen gemeinsamen echten Schnitt haben, mit Blöcken beliebiger Größe,
   angefangen bei den Nachbarbäumen. Bis acht Blöcke behauptet Satz D diese Paare, ab neun ist nichts bekannt.
3. **Ein möglicher allgemeiner Weg** ist (2): Man müsste Z auf jeder Seite einzeln durch Δ₁ und Δ₂ abschätzen. Der Term −2(1 − z)Q₁Q₂ ist das Hindernis. Naheliegend ist eine Ungleichung für eine Seite allein, Δ₁ ≥ c·(1 − z)·X_{n₂}Q₁. Eine Suche (nicht abgelegt, nur ein Hinweis) fand dafür
   bis c = 3/2 kein Gegenbeispiel, wenn n₂ ≥ 3 ist. Der Rest der Abschätzung, [z^k]((3/2)(1 − z)(Q₁X_{n₂} + Q₂X_{n₁}) + Z) ≥ 0, ist in dieser Form aber falsch: Es gibt seltene Paare, bei denen beide Teile leicht negativ sind. Der Weg braucht also noch eine bessere Größe als Q.

## 7. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 1: die drei Summen je Seite und das Vorzeichen von Z.
2. Abschnitt 2: Reicht die Normalform „Seite 1 ohne Block an der Wurzel“, und listet `instances.py` für m = 9 alle Fälle (3 + 6 und 4 + 5)?
3. Folgerung: Höchstens 1 + 6 Blöcke in beiden Teilpaaren.
4. `merge_w.cpp`, `start`: Vorzeichen und Gewicht (Kosten in T₁∘T₂).
