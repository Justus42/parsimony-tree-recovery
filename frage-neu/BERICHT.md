# Stellen wir die richtige Frage?

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10 (Moonshot). **Kein Beweis der Vermutung.** Herausgekommen sind zwei neue, schärfere Fassungen, aus denen sie folgen würde, und eine Erklärung der Zahl 3k + 3.
Alles hier stammt von einer KI. Kein Mathematiker hat es geprüft, nichts steht in Lean. Beide Fassungen waren beim Schreiben **vermutet**, die kurzen Handbeweise sind **behauptet**.

> **Nachtrag vom 23.12.2026** (`../dreierschritt-gegensuche/BERICHT.md`, Pull Request 168): **Der Dreierschritt ist widerlegt durch Rechnung**, n = 15, k = 4, a = 0, auch wenn die Wahl von (k, a) abhängen darf. Satz B trägt damit nichts mehr, und die Empfehlung 2 in Abschnitt 5 entfällt. JQ mit γ = 1/4 und die Q-Aussage halten bisher, die Reserve von JQ ist aber nur 0,2715. Der Text unten ist der Stand davor, geänderte Stellen sind markiert.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| **Abstands-Fassung** | Der Vorsprung von T ist mindestens ein Viertel eines gewichteten Quartett-Abstands Q(T,S) | vermutet, kein Gegenbeispiel |
| **Kirschenschritt mit Bezahlung** (JQ) | Entfernt man eine beliebige Kirsche aus beiden Bäumen, sinkt der Vorsprung mindestens um ein Viertel dessen, was Q verliert | vermutet. Alle Paare mit 5 bis 9 Blättern, Suche bis n = 22 |
| **Q-Aussage** | A_Q(T,S; k,0) > 0 für n ≥ 3k + 3 und T ≠ S. Reine Aussage über Quartette, ohne Merkmale | vermutet. Alle Paare mit 6 bis 9 Blättern, Suche bis n = 18 |
| Satz A | JQ und die Q-Aussage ergeben die ganze Vermutung für alle k | behauptet (Handbeweis, Abschnitt 2) |
| **Dreierschritt** | Es gibt eine Kirsche {i,j} von T und ein drittes Blatt l mit D_k(T,S) ≥ D_k(ohne ij) + 2·D_{k−1}(ohne ij) + 2·D_{k−1}(ohne ijl), im Bereich | **widerlegt durch Rechnung** (168), n = 15, exakt. Zuvor kein Verstoß bei allen Paaren mit 7 bis 9 Blättern |
| Satz B | Der Dreierschritt ergibt: Kein Baum ist besser als T. Dass T der **einzige** beste ist, folgt so noch nicht | behauptet (Handbeweis, Abschnitt 3), aber die Voraussetzung ist falsch |
| Dreierschritt, l nur aus der direkten Nachbarschaft der Kirsche | falsch, wenn man bei zwei benachbarten Kirschen l aus der anderen nimmt | widerlegt durch Rechnung, n = 17, exakt |
| Sechs weitere Umformulierungen | Abschnitt 4 | widerlegt durch Rechnung oder ohne Gewinn |

**Bezeichnungen** wie in `../jede-kirsche/BERICHT.md`: t = l(x,T), s = l(x,S), D_k = Σ (s − k) über alle Merkmale mit t = k, Δ = Σ_k D_k z^k, u² = 1 + 2wu³, z = wu³, F = Δ·u^{8−n}/(2z(1−z)).
Für G = F oder G = Q sei A_G(T,S; k,a) = 2·[w^{k−1}] G·u^{n+2a−3k−3}. Für G = F ist das [z^k](1+2z)^a Δ, für a = 0 also D_k. **Bereich**: k ≥ 1, a ≥ 0, n + 2a ≥ 3k + 3. „T−ij“ heißt: T ohne die Blätter i, j.

## 1. Warum gerade 3k + 3

Ein Teilbaum mit d Blättern geht in alle Rechnungen nur über λ^d ein, wobei λ² = λ + 2z gilt. (Ein Blatt ist λ, zwei Teilbäume zusammen sind das Produkt. Darum hängt die Längenverteilung nicht vom Baum ab.) Daraus folgt

    λ³ = (1 + 2z)·λ + 2z,     mit λ = u·y:     y³ = y + 2w.

In Worten: **Zwei Blätter wegzunehmen kostet nichts, drei Blätter wegzunehmen verbraucht genau eine Änderung**, und zwar auf zwei Arten. Eine Änderung mehr wird also gegen drei Blätter mehr getauscht. Das ist die Steigung 3. Der Zusatz + 3 kommt vom kleinsten Fall: Beim einfachsten Paar ist F = 1, und D_k ist der Koeffizient von u^{n−3k−3}. Er kann nicht negativ sein, solange der Exponent nicht negativ ist.
Die Aussage, die die Zahl **von selbst** erklärt, ist der Dreierschritt in Abschnitt 3: Dort ist 3k + 3 genau der Bereich, der beim Schritt (n, k) → (n − 3, k − 1) in sich übergeht.
Eine zweite Quelle für das Drittel: Gewichtet man alle Merkmale gleich (z = 1), ist die mittlere Änderungszahl n/3 − (2/9)(1 − (−1/2)^n).

## 2. Die Abstands-Fassung

**Idee.** `../versuche/gemeinsame-kirsche.md` sagt, woran die Induktion hängt: Die Annahme „der Vorsprung ist positiv“ ist zu schwach. Man braucht eine, bei der der Vorsprung mit der Verschiedenheit der Bäume wächst. Die Zahl fehlender Kanten taugt dafür nicht. Hier ist ein Maß, das passt.

**Das Maß Q.** X_d und H_d sind durch λ^d = H_d + X_d·√(1/4 + 2z) mit λ = 1/2 + √(1/4 + 2z) festgelegt (H₁ = 1/2, X₁ = 1, beide erfüllen f_{d+2} = f_{d+1} + 2z·f_d).

> Q(T,S) = u^{8−n} · Σ_q Π_B H_{|B|}(z).
> Die Summe läuft über alle Vierergruppen q von Blättern, die in T durch **genau eine** Kante getrennt sind und in S anders gruppiert sind. B läuft über die Teilbäume, die in T an den vier Wegen zu q hängen.

Q zählt also, an wie vielen Stellen S den Baum T falsch gruppiert, mit Gewichten.

- **Verträglich mit gemeinsamen Teilbäumen** (behauptet). Es gilt X_{a+b} = X_a H_b + X_b H_a. Ein gemeinsamer Teilbaum mit d Blättern geht darum nur über X_d und H_d ein, seine innere Form ist egal. Kanten in seinem Inneren tragen nichts bei. Q folgt in d deshalb derselben Rekursion wie F.
- **Bei Nachbarbäumen ist F = Q** (behauptet): Falsch sind genau die Vierergruppen an der einen Kante, Summe ΠX_{d_i}. Darum kann γ höchstens 1 sein.
- Für n ≤ 3 ist Q = 0.

> **JQ_γ.** Für T ≠ S, jede Kirsche {i,j} von T und den ganzen Bereich ist mit G = F − γQ
>
>     A_G(T,S; k,a) ≥ A_G(T−ij, S−ij; k, a+1).

> **Satz A** (behauptet). Gilt JQ_γ für ein γ > 0 und jeweils mindestens eine Kirsche, und ist A_Q(T,S; k,0) > 0 für alle T ≠ S und n ≥ 3k + 3, dann gilt die ganze Vermutung.

*Beweis.* (n − 2) + 2(a + 1) = n + 2a, der Bereich bleibt erhalten. Bei höchstens drei Blättern und bei gleichen Bäumen ist G = 0. Induktion nach n gibt A_G ≥ 0 im ganzen Bereich. Für a = 0 heißt das D_k ≥ γ·A_Q(T,S; k,0) > 0 für n ≥ 3k + 3. ∎

**Berichtigt am 23.12.2026** nach dem Gegenlesen: Zuerst stand hier A_Q > 0 im **ganzen** Bereich. Das ist falsch. Beim Paar (2,2,2,2), n = 8, ist F = Q = 1, und A_Q ist genau 0 zum Beispiel für k = 3, a = 2 und für k = 5, a = 5. Der Beweis braucht A_Q > 0 nur für a = 0. Dort liegt bei n = 8 nur k = 1 im Bereich, und da ist A_Q = 2.

**Warum das leichter sein könnte.** (1) Der Schritt hat jetzt etwas zum Bezahlen, und zwar genau dort, wo S von T abweicht. (2) Der Beweis braucht keinen Startwert mit acht Blöcken und keine Sonderrolle von (2,2,2,2): In der Induktion wird nur ≥ 0 gebraucht, und das stimmt dort auch, wo A_Q = 0 ist. (3) Q ist eine Summe über Vierergruppen, man kann also Stelle für Stelle vergleichen. (4) Die Q-Aussage ist eine Frage ganz ohne Merkmale.
**Was dagegen spricht.** JQ ist stärker als J★ plus Induktion. Fällt JQ, sagt das nichts gegen die Vermutung. Einzelne Gewichte in Q haben negative Koeffizienten, die Q-Aussage ist also nicht offensichtlich.

**Rechnung zu JQ** (`jqb.cpp`, γ = 1/4). „Reserve“ ist der kleinste Quotient (Gewinn von F)/(Gewinn von Q), er muss mindestens 1/4 sein.

| Prüfung | Verstöße | Reserve |
|---|---|---|
| alle Paare n = 5, 6, 7 (Ordnung ≤ 20) | 0 | 1; 0,597; 0,534 |
| alle 41.580 Paare n = 8 (≤ 12), alle 810.810 Paare n = 9 (≤ 10), jeweils mit T = S gezählt | 0 | 0,380; 0,368 |
| Suche n = 10, 12, 14, 15 | 0 | 0,313; 0,299; 0,298; 0,351 |
| Paare, an denen frühere Hilfssätze fielen: n = 13, 15, 20, 22 (beide Richtungen) | 0 | 1,61; 1,01; 1,64; 0,74 |
| Raupenfamilie, n = 8 bis 18, Ordnung ≤ 60 | 0 | 0,362; 0,293; 0,279; 0,277; 0,278; 0,278 |
| zusammengesetzte Bäume bis n = 80, nur Grenzwert hoher Ordnung (Gleitkomma) | 0 | 0,52. Die knappere Raupenfamilie fand diese Suche nicht, sie ist also schwach |
| Ordnung 0 allein, n = 11 bis 51 | 0 | 0,571 bis 0,5002, vermutlich Grenzwert 1/2 |

- **Knappster Fall:** T ist eine Raupe, S nimmt ihr letztes Dreierende ((a,b),c), ordnet es um und hängt es ans andere Ende. Die Reserve pendelt sich bei etwa 0,28 ein und fällt bis Ordnung 60 nur noch langsam. (Nachtrag: Für k gegen unendlich ist sie 0,2715 bei n = 14 und steigt danach wieder leicht, siehe 168.) **1/4 ist also knapp gewählt.** Jedes feste γ > 0 würde genügen.
- Das Paar n = 33 aus der Widerlegung von N ist ein Nachbarpaar, dort ist F = Q.
- Kein Koeffizient von Q war negativ (`qneg.cpp`, `jqb.cpp`), kleinster Quotient Q/F 0,032 (n = 18).
- **Q-Aussage:** Bei allen Paaren n = 6 bis 9 und in der Suche n = 12, 13, 15, 18 ist A_Q für a = 0 mindestens 2. Im ganzen Bereich war A_Q nie negativ und bis n = 9 nur bei (2,2,2,2) genau 0 (Ausgabe `ergebnisse/q_vorzeichen.txt`).
- F/Q war nie kleiner als 0,67 (n ≤ 15) und 0,61 (zusammengesetzt, n ≤ 50).
- **Zweites Programm** (`check.py`, Python, Brüche, eigene Formel für Q): alle Paare n = 6, 24 Zufallspaare n = 7 bis 9 und ein Paar der Raupenfamilie. Kein Verstoß, die Vergleichswerte stimmen überein.

**Vorläufer, der nicht trägt.** Lost man die vier Vertreter mit fairen Münzwürfen aus, gilt F ⪰ γQ in allen Rechnungen auch (`quart.cpp`), aber der Kirschenschritt scheitert schon bei n = 7, weil dieses Q nicht zur Rekursion passt.

## 3. Der Dreierschritt (widerlegt, siehe Nachtrag oben)

> **Dreierschritt.** Zu T ≠ S gibt es eine Kirsche {i,j} von T und ein weiteres Blatt l, so dass im ganzen Bereich
>
>     A_F(T,S; k,a) ≥ A_F(T−ij, S−ij; k, a+1) + 2·A_F(T−ijl, S−ijl; k−1, a).

Für a = 0 ist das die Ungleichung in der Tabelle oben. Bei einem gemeinsamen Teilbaum ((i,j),l) steht Gleichheit, das ist λ³ = (1+2z)λ + 2z aus Abschnitt 1.

> **Satz B** (behauptet). Aus dem Dreierschritt folgt D_k ≥ 0 für alle n ≥ 3k + 3.

*Beweis.* Mit (n − 3) + 2a ≥ 3(k − 1) + 3 bleibt auch der zweite Term im Bereich (für k = 1 fällt er weg). Induktion nach n, für höchstens drei Blätter ist alles 0. ∎
Für „T ist der einzige beste Baum“ muss zusätzlich an einer Stelle echt > 0 stehen. Das ist offen.

**Warum das leichter sein könnte.** Ist l das Nachbarblatt der Kirsche, T also am Ende von der Form ((i,j),l), dann heben sich nach Satz 2 in `../gemeinsame-kirsche/BERICHT.md` alle Glieder mit dem Vorsprung weg. Übrig bleibt nur, wie S an drei Stellen auf ein neues Blatt reagiert. Dort war „an einem Ende ist der Rest ≥ 0“ für **alle** Ordnungen gefragt und bei n = 11 widerlegt. Neu ist: **Fragt man nur im Bereich der Vermutung, ist dieses Gegenbeispiel keines mehr.**

**Rechnung** (`rest.cpp`, Zeile „gamma 0.00“):

| Prüfung | Paare ohne gutes (Kirsche, l) |
|---|---|
| alle Paare n = 7 (Ordnung ≤ 12) und n = 8 (≤ 10), l beliebig | 0 |
| alle Paare n = 9 (≤ 10), sogar mit l nur unter den Blättern mit kleinstem Wegabstand zur Kirsche | 0 |
| Problempaare n = 13, 15, 20, 22 | 0 |
| gezielte Suche n = 10 bis 17, T mit zwei bis vier Enden (n = 17: nur 30.000 Paare, dünn) | 0 |
| Bäume mit 16 bis 32 gleichen Umbaustellen, n = 113 bis 257, Grenzwert hoher Ordnung | 0 |

**Man muss wählen dürfen.** Für jede Kirsche stimmt der Dreierschritt nicht (n = 7). Und bei zwei benachbarten Kirschen reicht ein l aus der Nachbarkirsche nicht: Exaktes Gegenbeispiel mit n = 17 in `pairs_double.txt`. Alle vier Kirschen von T scheitern dann ab k = 6 (kleinster Wert −1536 bis Ordnung 8, gemessen in A_F, also mit dem Faktor 2 aus der Definition; ohne ihn −768). Mit dem nächsten Blatt hinter den beiden Kirschen klappt es an allen vieren. Gefunden bei n = 129 (`rest_big.py`), exakt nachgezählt bei n = 9 und 17 (`check.py`).
**Folge.** An solchen Doppelenden hebt sich der Vorsprung im Rest nicht mehr ganz weg. Ein Beweis muss sie gesondert behandeln.

## 4. Was gefallen ist oder nichts bringt

| Umformulierung | Ergebnis |
|---|---|
| Dreierschritt für jede Kirsche und jedes l im Dreierende | falsch bei n = 9 (4 von 1.216.206 Fällen) |
| Jeder Knoten von T bekommt ein eigenes Gewicht | falsch bei n = 5 |
| Mehr als zwei Zustände, oder Merkmale mit genau m Zuständen | stimmt in ähnlichem Bereich, aber die Längenverteilung hängt dann vom Baum ab, und auf zwei Zustände folgt nichts |
| Aussage über alle k zugleich: Die mittleren Vorsprünge liegen unter einer Stützgeraden | stimmt bis n = 8, falsch bei n = 9 und bei Nachbarbäumen für jedes geprüfte n. Sie gäbe den Sieg schon ab 3k + 1, und das ist falsch |
| Mittel über alle Blattpaare und Blatttripel | falsch bei n = 6 |
| S darf ein Netzwerk sein | gleichwertig zur Vermutung (behauptet): Ein Netzwerk enthält einen Baum, und Kanten wegzulassen macht es nur kürzer. Kein Gewinn |
| Vorsprung mit laufendem Parameter statt ganzer k | das ist P\* mit a ≥ 0, im Repo schon benutzt |
| S schrittweise in T umbauen und Rückschritte mit Q bezahlen | falsch bei n = 12, am Beispiel aus `../versuche/nachbarweg.md`, für alle geprüften γ bis 1/2 |

## 5. Empfehlung

1. **Gegenspieler auf beide Fassungen**, vor jedem Beweisversuch. Für JQ: hohe Ordnung, T Raupe, lange Umzüge. Für den Dreierschritt: T, dessen Enden alle Doppelkirschen sind, n = 17 bis 25. Dort ist die Suche dünn.
2. Halten sie, zuerst der **Dreierschritt an einem Dreierende** ((i,j),l). Das ist die einzige Fassung, in der der unbekannte Vorsprung gar nicht mehr vorkommt.
3. Getrennt davon die Q-Aussage (a = 0). Das ist eine abgeschlossene Aufgabe ohne Merkmale. Sie lohnt aber erst, wenn JQ Bestand hat.

## 6. Wiederholen

```
cd frage-neu
g++ -O2 -march=native -std=c++17 -o /tmp/jqb jqb.cpp        # ebenso rest, qneg, transport, order0, deck, two_step, quart, low
/tmp/jqb 8 0 100 1 12                                       # JQ, alle Paare n = 8;  Modus 1 Suche, 2 Paare aus Datei
/tmp/jqb 20 2 0 1 12 < pairs.txt                            # Problempaare (n = 13, 15, 20, 22)
/tmp/rest 8 0 100 1 10 2                                    # Dreierschritt, l beliebig (ohne die letzte 2: nur kleinster Wegabstand)
python3 check.py                                            # unabhängige exakte Nachzählung, wenige Sekunden
python3 rest_big.py 8 2 40 4                                # große Bäume, l nur in der Nachbarschaft: findet das Gegenbeispiel
python3 rest_big_q.py                                       # dasselbe Beispiel, n = 9 bis 513
python3 huntb.py 4 30 3 40 5                                # zusammengesetzte Bäume, JQ
```
Ausgaben in `ergebnisse/`. Suchen laufen auf Zeit, ihre Zahlen schwanken. Die C++-Programme rechnen die Vorsprünge exakt, die Reihen in Gleitkomma (long double).

**Quellen:** nur dieses Repo (`../jede-kirsche/`, `../gemeinsame-kirsche/`, `../viele-tausche/`, `../versuche/`). Ob Q oder der Dreierschritt in der Literatur stehen, wurde für diesen Bericht nicht gesucht. **Nachtrag vom 23.12.2026** (Literaturwache Runde 11, `../literatur/2026-12-23-literaturwache-runde-11.md`): In niedrigster Ordnung (z = 0) sind die Gewichte von Q genau viermal die Gewichte w_ext aus Waddell, „BME-like Quartet Weights for Phylogenetic Trees“ (arXiv 2609.00614, September 2026). Der Schriftführer hat das an 60 zufälligen Paaren mit 5 bis 10 Blättern exakt nachgerechnet. Für z ≠ 0 hat die Literaturwache keinen Vorläufer gefunden. Aus fremden Repos ist nichts übernommen.
