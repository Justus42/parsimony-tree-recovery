# Gegenspieler zu den neuen Fassungen aus PR 165 und 166

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler, achter Auftrag der Runde 10. **Nichts hier ist ein Gegenbeispiel zu Fischers Vermutung**, T gewinnt in allen Beispielen klar.
Alles stammt von einer KI. Niemand hat gegengelesen, kein Mathematiker hat geprüft, nichts steht in Lean. Angegriffen werden `../frage-neu/BERICHT.md` (PR 165) und `../vierer-schranke/BERICHT.md` (PR 166), Bezeichnungen von dort.

## 0. Kurz

| Aussage | Ergebnis |
|---|---|
| **Dreierschritt** (PR 165, Abschnitt 3) | **widerlegt**, exakt, zwei Verfahren. Kleinstes gefundenes Paar: **n = 15, k = 4, a = 0** |
| Dreierschritt, wenn Kirsche und Blatt von (k, a) abhängen dürfen | **widerlegt**, dieselben Paare |
| **JQ_γ mit γ = 1/4** für jede Kirsche | kein Verstoß. Knappster Wert 0,2715 (n = 14). γ darf also höchstens 0,2715 sein |
| JQ_γ für die beste Kirsche (nur das braucht Satz A) | kein Verstoß. Kleinster Wert 0,515 (n = 16) |
| **Q > 0 bei a = 0** | kein Verstoß, nirgends knapp |
| **Vierer-Schranke QS_β** (PR 166) mit β = 1/2 | **widerlegt**, exakt, zwei Verfahren, auch bei a = 0 (n = 144, k = 47: 0,4886) |
| QS_β mit irgendeinem festen β > 0 | **offen.** Kleinster Wert 0,414 (Gleitkomma), er sinkt mit der Größe der Umbauten langsam weiter |
| Satz A | Voraussetzung zu stark formuliert, mit kleiner Änderung keine Lücke gefunden (Abschnitt 5) |
| Satz B | keine Lücke gefunden, aber die Voraussetzung ist falsch |

## 1. Der Dreierschritt ist falsch

Verlangt war: Zu T ≠ S gibt es eine Kirsche {i,j} von T und ein Blatt l, so dass im ganzen Bereich A(T,S; k,a) ≥ A(T−ij, S−ij; k,a+1) + 2A(T−ijl, S−ijl; k−1,a).

**Gegenbeispiel mit 15 Blättern:**

    T = (0,((3,(((7,(10,(((6,(13,((12,(9,14)),11))),8),1))),2),5)),4))
    S = (0,(4,((3,(8,(((1,(7,((12,(13,11)),(9,14)))),10),6))),(2,5))))

T ist eine Raupe mit den Kirschen {9,14} und {0,4}. Der Vorsprung auf den Stufen k = 0 bis 7 ist 0, 20, 280, 1286, 2034, −180, −2400, −1040. Bei k = 4, a = 0 (genau am Rand n = 3k + 3) ist A(T,S) = 2034.
Es gibt 26 Möglichkeiten für Kirsche und drittes Blatt. **Alle 26 scheitern dort**, die beste um 2, die schlechteste um 146.

| n | erstes (k, a), an dem jede Wahl scheitert | A(T,S) dort | beste Wahl verfehlt um |
|---|---|---|---|
| 15 | (4, 0) | 2.034 | 2 |
| 16 | (5, 1) | 4.934 | 2 |
| 17 | (5, 1) | 19.912 | 14 |
| 18 | (5, 0) | 7.178 | 2 |
| 20 | (7, 2) | 450.354 | 1.110 |

Bei n = 16 bis 20 scheitert jede Wahl auch bei vielen größeren k. Damit fällt auch die schwächere Lesart mit einer Wahl je (k, a), und die hätte für Satz B gereicht. Alle Paare stehen in `beispiele/dreierschritt.txt`.

**Zwei Verfahren.** `drei.cpp` zählt mit Fitch-Mengen über alle Färbungen (bitweise, 512 auf einmal). `menger.py` zählt die größte Zahl kantendisjunkter Wege zwischen verschieden gefärbten Blättern, ohne gemeinsamen Code. Beide Programme sind aus dieser Sitzung.
**Gefunden** wurde es zuerst bei großen Bäumen: An jedem Ende eines gleichmäßig verzweigten Baums hängt derselbe kleine Umbau (`comp.cpp`), exakt nachgezählt bei n = 56 und 112 (`exact.py`, alle Fälle bis auf Symmetrie), n = 56 auch mit Wegen nach Menger (`packing_big.py`). Danach verkleinert. Die Doppelkirschen-Bäume, die PR 165 als dünnste Stelle nennt, waren nicht nötig, **Raupen genügen**.

**Kleinere n.** Bei n = 12, 13 und 14 fand die Suche nichts (5,8, 7,1 und 6,1 Mio. Paare, kleinster Wert 0,010, 0,011 und 0,0006 des Vorsprungs). Das ist nur Suche. Vollständig gerechnet hat PR 165 n = 7 bis 9.

**Was das bedeutet.**
- Der Verstoß ist winzig. Er zeigt aber, dass der Schritt keine Reserve hat.
- Wo der Dreierschritt gilt und der letzte Term ≥ 0 ist, gilt J★ für dieselbe Kirsche. Der Dreierschritt verlangt also **mehr** als J★, und J★ ist von diesem Gegenbeispiel nicht betroffen.
- Ein kleinerer Faktor als 2 vor dem letzten Term würde für Satz B auch genügen, sogar 0. Dann steht aber J★ für eine Kirsche da, und der Reiz des Dreierschritts (der Vorsprung hebt sich weg) ist verloren.

## 2. JQ_γ hält, aber knapp

„Wert“ ist der kleinste Quotient (Gewinn von F)/(Gewinn von Q) über alle Stufen k ≤ 40 und den Grenzwert k → ∞ (`jq.cpp`).

| n | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|
| jede Kirsche | 0,301 | 0,273 | 0,281 | **0,2715** | 0,275 | 0,272 |
| beste Kirsche | 0,551 | 0,532 | 0,528 | 0,520 | 0,516 | 0,515 |

- Bei n = 12 und 14 findet die freie Suche genau die Raupenfamilie aus PR 165 wieder. Ihr Grenzwert für k → ∞ ist bei n = 12, 14, 16, 18, 20, 22: 0,2730, **0,2715**, 0,2720, 0,2724, 0,2726, 0,2727. Er steigt nach n = 14 wieder, vermutlich gegen 3/11. PR 165 rechnete nur bis Ordnung 60 und nennt deshalb 0,277.
- `quartcheck.py` bestätigt bei n = 14 exakt 0,27334 für k = 199. Der Wert 0,2715 selbst ist der Grenzwert aus `jq.cpp`.
- Paare mit einem sehr großen gemeinsamen Teilbaum (`one.cpp`): 0,361, 0,297, 0,279 für 8, 10, 12 Blätter, nicht unter der Raupenfamilie. Mit 13 Blättern 0,275. Eine freie Suche bei n = 20 (292.000 Auswertungen) kam auf 0,274.
- Umbauten an 2, 4 oder 16 Enden zugleich (bis 9 Blätter je Ende): 0,495, 0,539, 0,541. Viele Umbauten machen JQ also leichter, nicht schwerer. Bei kleinem k/n (nur die Sattelpunkte z ≤ 0,4) ist mehr Luft, mindestens 0,49.
- **Kein Zeichen, dass der Wert gegen 0 geht.** Widerlegt ist damit nur jedes γ über 0,2715. Ein Beweis fehlt.
- **Satz A verträgt mehr:** γ darf mit n fallen. Gilt JQ mit γ_n > 0 für Paare mit n Blättern, ist γ_n nicht wachsend in n und A_Q ≥ 0 im Bereich, dann trägt die Induktion ebenfalls, denn A_F − γ_n A_Q ≥ (A_F − γ_n A_Q)(T−ij, S−ij) ≥ (A_F − γ_{n−2} A_Q)(T−ij, S−ij) ≥ 0 (behauptet). Wer JQ widerlegen will, muss also ein einzelnes Paar finden, bei dem jede Kirsche für jedes γ > 0 scheitert.

## 3. Q > 0 bei a = 0

Q ist eine Summe über falsch gruppierte Vierergruppen, einzelne Summanden können negativ sein. Gemessen wurde Summe durch Summe der Beträge (−1 bis 1), für alle k ≤ (n − 3)/3.
Kleinste Werte: 0,40 (n = 12), 0,42 (n = 15), 0,58 (n = 18), 0,79 (n = 21, kurze Suche), 0,87 (n = 24, kurze Suche). T als Raupe: nie unter 0,88. Kein Verstoß, nichts deutet auf einen hin. Mit a > 0 ist A_Q beim Paar (2,2,2,2) genau 0, das hat der Schriftführer gefunden, siehe Abschnitt 5.

## 4. Die Vierer-Schranke aus PR 166

**Verhältnis zu PR 165.** QS_β ist dieselbe Ungleichung F ≥ βQ, nur mit anderen Gewichten: Münzwürfe statt der Gewichte H. PR 165 nennt genau diese Fassung in Abschnitt 2 als „Vorläufer, der nicht trägt“, weil der Kirschenschritt damit schon bei n = 7 scheitert. Für eine Induktion taugt also nur die Fassung mit H. Dort ist F/Q deutlich größer: kleinster Wert H-Gewichte 0,533 in sehr großen Bäumen gegen 0,414 bei Münzwürfen.

**β = 1/2 fällt.** Kleinste gefundene Werte im Grenzwert k → ∞:

| n | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 20 |
|---|---|---|---|---|---|---|---|---|
| Quotient | 0,591 | 0,544 | 0,557 | 0,514 | 0,521 | 0,502 | 0,498 | 0,497 |

Die Paare haben eine einfache Bauart: T ist eine Raupe, in S ist das lange Mittelstück umgedreht. Bei n = 18 liegt der Quotient ab k = 169, a = 246 unter 1/2, exakt 87046233658760/174097392573967.
**Auch bei a = 0**, dem einzigen Fall, den Satz 1 dort braucht: Hängt ein solcher Umbau an jedem Ende eines großen Baums, ist der Quotient 0,4886 bei n = 144, k = 47, dann 0,4878 (n = 192, k = 63) und 0,4800 (n = 288, k = 95), jeweils genau am Rand n = 3k + 3. Diese drei Vorsprünge sind exakt und mit zwei Verfahren gezählt (Fitch in `quartcheck.py`, Wege in `packing_big.py`), die Quartettsumme rechnet beide Male dasselbe Programm. Bei n = 18 sind auch die Quartettsummen doppelt gerechnet (`jq.cpp`, `quartcheck.py`). Die Paare stehen in `beispiele/vierer_*.txt`.

**Geht der Wert gegen 0?** Größe des Umbaus an jedem Ende gegen den kleinsten Quotienten (`ratio.cpp`, 32 Enden, Gleitkomma):

| Blätter je Umbau | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Quotient | 0,557 | 0,481 | 0,505 | 0,456 | 0,476 | 0,439 | 0,438 | 0,423 | 0,423 | 0,418 | 0,418 |

Wiederholt sich der Umbau entlang einer langen Kette (`per.cpp`): 0,452, 0,489, 0,460, 0,444, **0,414** für 4, 5, 6, 7, 8 Blätter je Abschnitt.

**Antwort:** An den Enden flacht der Wert ab (von 12 auf 14 Blätter nur noch 0,005), entlang der Kette sinkt er bei 8 Blättern noch deutlich. Ich habe keine Bauart gefunden, die gegen 0 geht. Dass es eine feste Grenze über 0 gibt, ist damit **nicht belegt**, ein Beweis fehlt für beides. Sicher ist nur: Ein festes β müsste unter 0,44 liegen (exakt, n = 320, k = 749) und nach der Gleitkommarechnung unter 0,415.

## 5. Die kurzen Handbeweise

- **Satz A.** Die Voraussetzung „A_Q > 0 im ganzen Bereich“ ist falsch: Beim Paar (2,2,2,2), n = 8, ist F = Q = 1, und für k = 3, a = 2 ist A_F = A_Q = 0. Unabhängig davon hat das auch der Schriftführer gemeldet. Der Beweis braucht A_Q > 0 aber nur am Ende, für a = 0. Damit geändert finde ich keine Lücke: Der Bereich bleibt erhalten, bei gleichen Bäumen und höchstens drei Blättern ist alles 0, für a = 0 folgt D_k ≥ γA_Q > 0. Der Satz „braucht keine Sonderrolle von (2,2,2,2)“ stimmt dann.
- Die Kirsche darf in Satz A sogar von (k, a) abhängen, weil die Induktion k und a einzeln verfolgt.
- **Satz B.** Keine Lücke, aber die Voraussetzung ist nach Abschnitt 1 falsch. Er trägt nichts mehr.
- **Nachgerechnet:** λ³ = (1+2z)λ + 2z, y³ = y + 2w, X_{a+b} = X_aH_b + X_bH_a, F = Q bei einem Nachbartausch (Zahlenprobe).

## 6. Was nicht abgesucht ist

- Dreierschritt: kleinstes n nicht bestimmt, n = 10 bis 14 nicht vollständig.
- JQ: ab n = 17 nur einzelne Suchen, nur Umbauten bis 13 Blätter an einem großen gemeinsamen Baum und bis 9 Blätter an 2, 4 oder 16 Enden.
- QS_β: Umbauten mit mehr als 15 Blättern je Ende, verschachtelte Umbauten, nicht einheitliche Enden.
- Alle Suchen sind Zufallssuchen mit Abkühlung. Die Reihen in z rechnen die C++-Programme in Gleitkomma, die genannten Beispiele sind exakt nachgezählt, wo es dabeisteht.

## 7. Empfehlung

1. Den Dreierschritt aufgeben, auch die Fassung mit freier Wahl.
2. Von den neuen Fassungen bleibt **JQ mit den Gewichten H** übrig. Bequem ist „beste Kirsche“ mit γ = 1/4: Dort ist die Reserve doppelt so groß wie bei „jede Kirsche“.
3. Die Vierer-Schranke mit Münzwürfen nicht weiterverfolgen. Sie hat keinen Kirschenschritt, und ihre Konstante sinkt.

## 8. Wiederholen

Prozessor mit AVX-512 nötig, für `exact.py` und den Modus `big` von `quartcheck.py` python-flint. `run.sh` baut alles und zählt die Beispiele nach (rund eine Minute). Ausgaben in `ergebnisse/`, die Suchläufe in `ergebnisse/suchen.txt` (Programm, Argumente, Ergebnis).

| Datei | Zweck |
|---|---|
| `drei.cpp`, `dl.h` | Dreierschritt: Suche und Nachzählen, n bis etwa 24 |
| `comp.cpp`, `comp.h` | Dreierschritt für große Bäume mit gleichen Enden |
| `menger.py`, `packing_big.py` | zweites Verfahren (Wege) für kleine und für große Bäume |
| `exact.py` | exakte Rechnung mit Fitch-Mengen für große Bäume |
| `jq.cpp`, `one.cpp`, `quart.h` | JQ, Q > 0, QS_β |
| `ratio.cpp`, `per.cpp` | F/Q in großen Bäumen, verzweigt oder als lange Kette |
| `quartcheck.py` | zweites Programm für alle Quartett-Quotienten |

Aus fremden Repos ist nichts übernommen.
