# M★ für ein Blatt: kein Beweis, zwei Klarstellungen

Stand 23.12.2026, Claude Opus 5.5, achter Auftrag der Runde 9 (übernommen, nachdem ein Sicherheitsfilter den Auftrag bei
Opus 5.6 vor dem Beweis gestoppt hatte). **Bewiesen ist hier nichts.** Kein Mathematiker hat geprüft, niemand hat
gegengelesen, nichts steht in Lean. Alle Zahlen sind exakte Rechnungen mit ganzen Zahlen an einzelnen Paaren oder
Stichproben, keine Beweise. Nichts aus fremden Repos übernommen. `lib.py` ist eine Kopie von `../kirsche-von-s/lib.py`
(Pull Request 155).

Bezeichnungen wie in `../jede-kirsche/BERICHT.md`: Δ(T,S) = Σ_x z^t(s − t), A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S) ist der
*Wert*. M★ (Abschnitt 4 dort): Für jedes Blatt i und n + 2a ≥ 3k + 2 ist

    [z^k](1+2z)^a · G ≥ 0,     G = G(T,S,i) = Δ(T,S) − Δ(T−i, S−i).

*Gewinn* ist die linke Seite, *Luft* der Gewinn geteilt durch einen Wert.

## 0. Kurz

| Frage | Antwort | Art |
|---|---|---|
| Passt die Verknüpfung „J★ an einer gemeinsamen Kirsche = M★ ohne j“? | **ja**, Gewinnpolynome gleich, Bereiche gleich | Handrechnung, am Paar mit 15 Blättern exakt nachgerechnet |
| Warum 0,068 bei J★ und 0,243 bei M★ für denselben Gewinn 72? | J★ teilt durch den Wert des großen Paars (1064), M★ durch den des kleinen (296) | exakt |
| Ist „ab k = 4 kleinster Wert 0,40“ für M★ (Gegensuche, Abschnitt 3) ein Fehler? | **kein Rechenfehler, aber eine Suchlücke.** Die Suche hat nur das Minimum über alle k zugleich verfolgt. Gezielt findet dasselbe Programm 0,243 bis 0,258 für k = 4 bis 6 | Rechnung, Suche |
| Beweis von M★ | **nicht gelungen.** Drei Wege geprüft, zwei widerlegt, einer verschiebt das Problem nur | Abschnitt 3 |

**Ergebnis:** Ein Weg, der für alle k trägt, hat sich nicht gezeigt. Nach dem Auftrag höre ich hier auf.

## 1. Die Verknüpfung

Ist {i,j} in T und S eine Kirsche, dann gilt Δ(T,S) = Δ(T−j, S−j) + 2z·Δ(T−ij, S−ij) (aus R[2] = R[1] + 2zR[0],
`../jede-kirsche-gegensuche/BERICHT.md`, Abschnitt 3). Also

    Δ(T,S) − (1+2z)·Δ(T−ij, S−ij) = Δ(T−j, S−j) − Δ(T−ij, S−ij) = G(T−j, S−j, i).

Links steht der Gewinn von J★ für {i,j}, rechts der von M★ für das Paar ohne j und das Blatt i. Der Bereich passt genau:
(n − 1) + 2a ≥ 3k + 2 ist n + 2a ≥ 3k + 3. **Die Verknüpfung stimmt.**

Nachgerechnet am Paar aus der Gegensuche, Abschnitt 3 (n = 15, Kirsche {0,1}), `verknuepfung.py`: Die Identität gilt
Koeffizient für Koeffizient, die beiden Gewinnpolynome sind gleich. Mit dem kleinsten a:

| k | 1 | 2 | 3 | **4** | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Gewinn | 14 | 110 | 248 | **72** | 996 | 984 | 16160 | 16896 | 299904 | 322816 | 6009344 |
| Wert großes Paar (n = 15) | 28 | 270 | 896 | **1064** | 7558 | 16884 | … | | | | |
| Wert kleines Paar (n = 14) | 28 | 242 | 632 | **296** | 2982 | 3760 | … | | | | |
| Luft bei J★ | 0,50 | 0,41 | 0,28 | **0,068** | 0,13 | 0,058 | 0,12 | 0,054 | 0,11 | 0,052 | 0,10 |
| Luft bei M★ | 0,50 | 0,45 | 0,39 | **0,243** | 0,33 | 0,26 | 0,34 | 0,27 | 0,34 | 0,27 | 0,34 |

Volle Tabelle in `ergebnisse/verknuepfung.txt`. **Beide Zahlen beschreiben denselben Gewinn.** Sie unterscheiden sich nur
im Nenner, und der Wert des großen Paars ist hier bei k = 4 rund 3,6-mal so groß. Die kleine Luft von J★ an
gemeinsamen Kirschen überträgt sich also eins zu eins auf M★, nur anders gemessen.

Das Blatt 0 liegt im Paar ohne 1 in keinem gemeinsamen Block (kleinster gemeinsamer Teil, der 0 enthält, hat 11 von 14
Blättern). Der Fall gehört also nicht zu dem, den die Suchen als trivial auslassen.

## 2. Die Zahl 0,40 in der Gegensuche

`../jede-kirsche-gegensuche/BERICHT.md`, Abschnitt 3, sagt: „M★ außerhalb des trivialen Falls: ab k = 4 liegt der kleinste
gefundene Wert für n = 12 bis 16 bei 0,40 oder darüber.“ Daraus folgt dort Empfehlung 2 („M★ zuerst. Es hat ab k = 4
viel mehr Luft“).

**Grund der Abweichung.** Die Zahlen stammen aus `ann.cpp` im Modus M mit k = 0 (Kopfzeile der Dateien
`ergebnisse/leaf_n12.txt` bis `leaf_n16.txt` dort). Bei k = 0 ist das Ziel der Suche das **Minimum über alle k von 2 an**.
Das ist fast immer k = 2 (0,08 bis 0,14). Die Werte für k ≥ 4 sind nur Beifang der Paare, die für k = 2 knapp sind. Die
Suche hat nie versucht, k = 4 klein zu machen.

**Gegenprobe mit demselben Programm**, nur k fest (`ann M n k 100 seed`, je 100 Sekunden):

| n | k | kleinster gefundener Wert |
|---|---|---|
| 14 | 4 | **0,24324 = 72/296**, mit drei Startwerten dreimal genau dieser Wert |
| 12 | 4 | 0,25000 |
| 15 | 5 | 0,25333 |
| 16 | 6 | 0,25776 |
| 16 | 4 | 0,36347 (nur ein Lauf) |

Ausgaben in `ergebnisse/ann_M_n14_k4.txt` und `ergebnisse/ann_M_gezielt.txt`. Dass das Programm den Wert 72/296 vom Paar
aus Abschnitt 1 selbst wiederfindet, ist zugleich die Positivkontrolle.

**Urteil:** kein Rechenfehler in den Programmen, aber die Aussage „ab k = 4 bei 0,40 oder darüber“ ist durch die Suche
nicht gedeckt, und die darauf gestützte Empfehlung „M★ hat ab k = 4 viel mehr Luft“ fällt. Richtig ist: M★ hat für k ≥ 4
nach jetziger Suche rund 0,24 Luft, gemessen am kleinen Paar. Ein Verstoß gegen M★ ist nicht gefunden.

## 3. Beweisversuch ab Lemma 1

Lemma 1 (Abschnitt 4 in `../jede-kirsche/`) lässt sich nach den Mengen E_T, E_S der Farben von i schreiben, die in T bzw.
S nichts kosten. Für eine Färbung y der übrigen Blätter sei t = l(y, T−i), s = l(y, S−i), d = s − t. Dann ist G = Σ_y g_y mit

| Fall | E_T | E_S | g_y |
|---|---|---|---|
| 1 | beide Farben | beide Farben | z^t·d |
| 2 | beide | eine | z^t·(d + 1) |
| 3 | eine | beide | z^{t+1}·(d − 1) |
| 4 | dieselbe eine | | z^{t+1}·d |
| 5 (O) | verschiedene | | z^t + z^{t+1}·(d − 1) |

(Rechnung: zwei Farben von i, davon Δ(T−i, S−i) abziehen.) Färbung für Färbung ist das nicht ≥ 0, das war bekannt.

**(a) Die Glieder von Lemma 1 einzeln.** `zerlegung.py`, alle Paare mit n = 6 und je 300 Zufallspaare mit n = 8 bis 12,
jedes Blatt, k bis n, drei Werte von a ab dem kleinsten (`ergebnisse/zerlegung.txt`):

| Ausdruck | Bereich 3k + 2 | Bereich 3k + 3 |
|---|---|---|
| G (also M★) | 0 Verstöße | 0 |
| Σ_y z^{t⁺}(s⁺ − t⁺) | 0 Verstöße | 0 |
| (1 − z)·O | **verletzt** (n = 8 bis 12, je 70 bis 220 Fälle) | verletzt (n = 9 bis 12) |
| G − z·Δ(T−i, S−i) | verletzt (Tausende) | verletzt |
| G − Δ(T−i, S−i) | verletzt | verletzt |

Der Teil mit O kann also negativ sein und muss vom ersten Teil aufgefangen werden. Getrennt lassen sich die Glieder nicht
abschätzen. Dass der erste Teil allein nie negativ war, ist eine Beobachtung, die M★ nicht liefert.

**(b) Rückführung auf ein kleineres Paar.** Im trivialen Fall ({i,x} gemeinsame Kirsche) ist G = 2z·Δ(T−ix, S−ix). Der
Bereich passt dabei genau: P★ für das Paar ohne i, x bei k − 1 verlangt (n − 2) + 2a ≥ 3k, also n + 2a ≥ 3k + 2. Das ist
der Grund für die Grenze 3k + 2 in M★. Die naheliegende Vermutung war

    H:  zu jedem Blatt i gibt es ein Blatt x mit [z^k](1+2z)^a (G − 2z·Δ(T−ix, S−ix)) ≥ 0 im Bereich 3k + 2.

Daraus folgte M★ aus P★ für kleinere Paare, und mit M★ für n − 1 Blätter J★ für die Kirsche {i,x}, also eine
geschlossene Induktion. **H ist falsch:** Am Paar mit 13 Blättern aus `../jede-kirsche/BERICHT.md`, Abschnitt 5, Punkt 1,
gibt es für 11 der 13 Blätter kein passendes x (`nachbar_paar.py`). Nur die Blätter 6 und 9 haben eins, sie bilden dort eine gemeinsame Kirsche. In Zufallspaaren mit n = 7 bis 10 gab es immer ein passendes x (`nachbar.py`). Für die Kirsche {3,8} ist der Ausdruck bei
k = 6, a = 4 gleich −2, in beiden Reihenfolgen. Mit x = Nachbar von i in einer Kirsche von T fand eine Zufallssuche nahe beieinander liegender Paare bei n = 13 zehn
negative Werte in 292 Fällen (Paar, Kirsche, Reihenfolge), bei n = 9 und 11 keinen (`ergebnisse/htest.txt`).

**(c) Zweite Differenz.** Man entfernt statt i eine Kirsche {j,l}, die i nicht enthält:

    [z^k](1+2z)^a ( G(T,S,i) − (1+2z)·G(T−jl, S−jl, i) ) ≥ 0     im Bereich n + 2a ≥ 3k + 2.

Der Bereich bleibt dabei genau erhalten, (n − 2) + 2(a + 1) = n + 2a. Gälte das für jedes Paar mit **einer** passenden
Kirsche, folgte M★ durch Induktion nach n. Am Ende steht i in einer gemeinsamen Kirsche (dann P★ für ein kleineres Paar)
oder die Bäume sind gleich (dann G = 0). Gleichwertig: Der Gewinn von J★ für {j,l} wächst nicht, wenn man i entfernt.

Rechnung (`zweitdiff.py`, `zweitdiff_paar.py`, `ergebnisse/zweitdiff*.txt`), Blätter in gemeinsamen Kirschen ausgelassen:

| | Fälle (Paar, Blatt), n = 7 bis 14 | passende Kirsche von S | passende Kirsche von T | jede Kirsche passt |
|---|---|---|---|---|
| nahe Paare (1 bis 3 Umhängungen) | 4.445 | **alle** | alle | in rund 9 % nicht |
| zufällige Paare | 2.144 | **alle** | 2.125 (19 ohne) | in rund 23 % nicht |
| knappe M★-Fälle aus Abschnitt 1 und 2, Paar aus (b) | 5 | alle | | |

Dass „jede Kirsche“ oft scheitert, zeigt, dass der Test Verstöße findet. **Die Aussage „mit einer passenden Kirsche von
S“ hat in keinem Fall versagt.** Sie ist aber selbst unbewiesen und von derselben Art wie J★: Beim Versuch, sie aus
Lemma 1 zu zeigen, bleibt dieselbe Kopplung der beiden Stellen von i in T und S, die schon den Beweis von J★ verhindert
hat (`../jede-kirsche/BERICHT.md`, Abschnitt 5). Der Weg verschiebt das Problem, er löst es nicht. Ich führe ihn deshalb
nicht als Fortschritt, sondern nur als geprüfte Beobachtung für einen möglichen späteren Auftrag.

## 4. Was daraus folgt

1. **M★ ist nicht leichter als J★.** Die Luft ist am kleinen Paar gemessen größer, der Gewinn ist an gemeinsamen Kirschen
   aber genau der von J★. Wer M★ beweist, beweist J★ an allen gemeinsamen Kirschen, mit derselben Knappheit.
2. **Korrektur:** Die Zeile zu M★ in `../jede-kirsche-gegensuche/BERICHT.md`, Abschnitt 3, und Empfehlung 2 dort sollten
   einen Hinweis bekommen (Suchlücke, richtiger Wert rund 0,24). Das ändert nur der Schriftführer, ich habe die Datei nicht
   angefasst.
3. **Kein Weg für alle k gefunden.** Die beiden Glieder von Lemma 1 lassen sich nicht getrennt behandeln (a), die
   Rückführung auf P★ in einem Schritt ist falsch (b), und die zweite Differenz (c) ist nur eine neue Vermutung.
4. Falls jemand weitermacht: (c) mit Kirschen von S ist der einzige geprüfte Kandidat, der M★ allein (plus P★ für kleinere
   Paare) tragen würde. Er braucht zuerst eine Gegensuche mit großem n.

## 5. Wiederholen

    python3 verknuepfung.py                    # Abschnitt 1, unter 1 s
    g++ -O2 -march=native -o /tmp/ann ../jede-kirsche-gegensuche/ann.cpp
    /tmp/ann M 14 4 100 1                      # Abschnitt 2, je 100 s (auch Startwerte 2, 3 und n, k = 12 4, 15 5, 16 4, 16 6 mit Startwert 7)
    python3 zerlegung.py 6; python3 zerlegung.py 10 300 10           # Abschnitt 3 (a)
    python3 nachbar_paar.py; python3 nachbar.py 10 60 10 2; python3 htest.py 13 150 13 2 3    # Abschnitt 3 (b)
    python3 zweitdiff.py 13 80 513 2 2; python3 zweitdiff_paar.py    # Abschnitt 3 (c), Minuten

Python 3 mit numpy. Alle Rechnungen mit ganzen Zahlen.
