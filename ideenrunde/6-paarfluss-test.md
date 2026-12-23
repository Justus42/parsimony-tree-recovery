# Ideenrunde, 6. Auftrag: Hält der Paarfluss bei großen Bäumen?

Stand 24.12.2026, Claude Opus 5.6, Gegenspieler, Runde 12. Text und Rechnung: KI. Kein Mathematiker und keine zweite Sitzung hat gelesen.
Geprüft wird Idee 6 aus `1-umfaerben.md`, Teil C. Die Vermutung von Fischer selbst ist **nicht** betroffen: Ihr Vorsprung war in jedem gerechneten Fall mit n ≥ 3k + 3 positiv.

## Kurz

- **Der Paarfluss ist falsch.** Gegenbeispiel genau am Rand: n = 228, k = 75. Zwei verschieden gebaute Programme, gleiche ganze Zahlen (beide aus dieser Sitzung).
- **Dots Block** fällt auch, aber erst mit 54 Kopien (n = 432, k = 143). Bei Dots 24 Kopien (n = 192, k = 63) ist nur eine notwendige Bedingung erfüllt. Ob es dort einen Fluss gibt, ist offen.
- **Mehr Blätter helfen nicht auf Dauer.** Mit drei Blättern fällt die Aussage bei n = 492, mit vier bei n = 972. Eine Grenzwertrechnung sagt: Jede feste Zahl von Blättern scheitert an genügend vielen Kopien.
- **Strenges „T gewinnt“:** Bei einem vollständigen Fluss ist der freie Platz genau der Vorsprung. „Es bleibt Platz“ ist also dieselbe Aussage wie „Vorsprung ≠ 0“ und folgt nicht leicht. Das ist eine eigene Lücke.
- **Was übrig bleibt:** eine schwächere Fassung mit verschiebbarer Nulllinie (Abschnitt 5). Sie ist nicht widerlegt, aber auch nur an einer notwendigen Bedingung getestet.

## 1. Aussage und Test

t = l(x,T), s = l(x,S). x *überspannt* h, wenn genau einer der Werte höchstens h ist, Gewicht dann w_h(x) = |s − h − ½|. **Paarfluss:** Das Gewicht w_{k−1} lässt sich auf Merkmale im Abstand höchstens zwei Blätter verteilen, ohne irgendwo w_k zu überschreiten.

**Notwendige Bedingung (Zellentest).** Ein umgefärbtes Blatt ändert t und s um höchstens 1. Von einem Merkmal mit Werten (t, s) kommt man mit zwei Blättern also nur zu Werten im Quadrat t ± 2, s ± 2. Ist X eine Menge von Wertepaaren und N(X) alles im Abstand ±2, dann muss gelten

    W_{k−1}(X) ≤ W_k(N(X)),   W_h(X) = Summe von w_h(x) über alle x mit (t, s) in X.

Fällt das für ein X, gibt es **keinen** Paarfluss. Gilt es für alle X, ist damit **nichts** bewiesen. Man braucht nur die gemeinsame Verteilung von (t, s), und die ist für Kopien eines Blocks auch bei Hunderten Blättern exakt berechenbar.

**Bäume.** r Kopien eines Blocks mit b Blättern (Blatt i in Kopie j heißt i + bj), in T und S verschieden angeordnet, darüber dasselbe ausgeglichene Gerüst wie bei Dot. Immer k = (n − 3)/3.

## 2. Die Verstöße

| Block | Kopien | n, k | Blätter je Schritt | W_k(N(X)) / W_{k−1}(X) | R_k / R_{k−1} | Programme |
|---|---|---|---|---|---|---|
| 12er A | 19 | 228, 75 | 2 | **0,99848** | 1,054 | 1 und 2 |
| 12er B | 20 | 240, 79 | 2 | **0,99821** | 1,052 | 1 und 2 |
| Dot | 54 | 432, 143 | 2 | **0,99832** | 1,031 | 1 und 2 |
| Dot, X = alle t ≤ k − 1 < s | 72 | 576, 191 | 2 | **0,99969** | 1,024 | 1 und 2 |
| 12er B | 41 | 492, 163 | 3 | **0,99894** | 1,025 | 1 und 2 |
| 12er B | 81 | 972, 323 | 4 | **0,99939** | 1,013 | 1 und 2 |

Unter 1 heißt widerlegt. R_k / R_{k−1} über 1 heißt: T gewinnt. Volle Zahlen in `6-paarfluss-test/ergebnisse/exakt.txt`, die Mengen X daneben.

- 12er A: T = `(((((((((((6,1),3),8),10),0),9),7),11),4),5),2)`, S = `((9,((3,11),(2,((7,6),10)))),((8,4),((5,0),1)))`
- 12er B: T = `(7,(((((11,(9,(10,(1,4)))),8),6),((0,5),2)),3))`, S = `(((2,4),8),((0,((10,6),((7,(5,11)),1))),(9,3)))`
- Dot: Raupen `0,1,2,3,4,5,6,7` und `1,7,2,5,3,0,4,6`

**Die zwei Programme.** Programm 1 (`joint.py`, `verify.py`): Fitch, alle Zahlen in einer großen ganzen Zahl gepackt. Programm 2 (`second.cpp`): Blockkosten direkt aus der Definition (Minimum über alle Färbungen der inneren Knoten), Zählung modulo vieler Primzahlen, eigene Berechnung von Gewicht und Umgebung.
Gemeinsam sind nur die Menge X, die Baumangabe und das Zusammensetzen der Reste. Kontrollen: direkte Zählung bei n = 16 stimmt, Dots Vorsprung D_63 bei n = 192 kommt Ziffer für Ziffer heraus, und die zwei Paare aus vier Kirschen (n = 8, k = 2), bei denen T verliert, werden gemeldet.

n = 228 ist der kleinste **gefundene** Verstoß, nicht der kleinste mögliche. Bis n = 42 gab es in den bisherigen Flussrechnungen keinen Verstoß, zwischen 42 und 228 ist nichts entschieden.

## 3. Warum es scheitert

Die überspannenden Merkmale zerfallen in zwei Hälften: *oben* (t ≤ h < s) und *unten* (s ≤ h < t).

1. Von k − 1 nach k verliert jedes Merkmal oben eine Einheit Gewicht (Abstand von s zur Nulllinie), jedes unten gewinnt eine. Neu dazu kommen oben die Merkmale mit t = k, s > k.
2. Bei vielen Kopien ist (t, s) annähernd normalverteilt mit Korrelation ρ < 1. Der Mittelwert von t ist etwa n/3 − 2/9, und der Rand k = n/3 − 1 liegt direkt daneben. Mit φ = arccos ρ ist die Änderung oben, geteilt durch 2^n, im Grenzwert

       (sin φ − φ) / 2π < 0   für jedes ρ < 1,     unten genau das Gegenteil.

3. Der Überschuss oben müsste nach unten. Mit höchstens q Blättern geht das nur an der Ecke, wo t und s beide höchstens q von k entfernt sind. Der Anteil solcher Merkmale geht gegen 0 (etwa wie 1/n). Der Überschuss bleibt aber ein fester Anteil von 2^n.

Also scheitert jede feste Zahl q, sobald genug Kopien da sind. **Status: Skizze, behauptet.** Schritt 2 benutzt einen lokalen Grenzwertsatz für (t, s), der hier nicht bewiesen ist. Die Zahlen passen (Dots Block, Tabelle in doppeltem Gewicht):

| n | 48 | 192 | 432 | 768 | 1200 | Grenzwert |
|---|---|---|---|---|---|---|
| Änderung oben / 2^n | +0,065 | −0,004 | −0,028 | −0,040 | −0,046 | −0,072 |
| Platz an der Ecke / 2^n | 0,164 | 0,084 | 0,044 | 0,026 | 0,017 | 0 |

**Bezug zu Dot:** Dots Idee 3 verlangt, dass beide Hälften einzeln wachsen. Der Paarfluss erlaubt zusätzlich nur den schmalen Übergang an der Ecke. Bei großem n ist er deshalb fast dieselbe Aussage und fällt aus demselben Grund.

## 4. Alle Tests und was sie bedeuten

| Test | Ergebnis | Aussagekraft |
|---|---|---|
| Blockfamilien aus Abschnitt 2 | Verstoß | **widerlegt** (Menge mit zu wenig Platz, exakt) |
| Block ab\|cd gegen ac\|bd, 189 Kopien, n = 756, k = 251 | Anteil 0,99987 | Verstoß nur in Gleitkomma, nicht exakt bestätigt |
| Dots Block, n = 192, k = 63 | Zellentest erfüllt | nur notwendige Bedingung, **Fluss offen** |
| Sehr ähnliche Bäume (ρ von 0,79 bis 0,98), n bis 1.536 (Ausgaben im Repo bis 768) | Zellentest erfüllt | nur notwendige Bedingung. Nach Abschnitt 3 ist ein Verstoß bei noch größerem n zu erwarten |
| Nachbarn mit Größen (2, 2, 2, n − 6), n = 102 bis 966 | Verhältnis nie unter R_k / R_{k−1} | nur notwendige Bedingung, Gleitkomma |
| Ziel im Abstand zwei, n = 12 bis 30 | kein Gegenbeispiel, mindestens 2 bis 9 Ziele | gezielte Suche, kein Beleg |

**Knappste Nachbarn** (Vermutung A in `../rand-ab-k5/BERICHT.md`). Bei Größen (2, 2, 2, n − 6) ist der Paarfluss gleichwertig mit einer Aussage über **einen** Baum D mit n − 6 Blättern: Jede Färbung von D mit Wurzelmenge {0} und k − 2 Änderungen bekommt eine eigene mit k − 1 Änderungen im Abstand höchstens zwei Blätter.
Getestet ist eine Zählgröße, die je Blatt um höchstens 1 springt. Sie wandert je Änderung um höchstens 1,13. Zwei Blätter schaffen 2, ein Blatt schafft 1. Darum fällt die Ein-Blatt-Fassung bei Kirschen (Verhältnis 0,67 bei n = 390), die Zwei-Blatt-Fassung hier nicht. Für Nachbarbäume bleibt der Paarfluss also möglich, dort ist die Vermutung aber schon entschieden.

**Die kleinere Aussage** „jedes x, das k − 1 überspannt, hat im Abstand zwei ein Ziel“ lässt sich fast ganz zurückführen. Sei t ≤ k − 1 < s (sonst T und S tauschen).
- s ≥ k + 1: x ist selbst ein Ziel.
- s = k, t ≤ k − 2: Weil 3s < n ist, gibt es höchstens zwei Blätter, die s erhöhen (Schranke n/3 aus `1-umfaerben.md`, dort nur behauptet). t bleibt dabei ≤ k.
- s = k, t = k − 1: Erhöht ein einzelnes Blatt s, ist man fertig. **Offen** ist nur der Rest. Dort hat die Suche nie 0 Ziele gefunden.

Nach Abschnitt 2 reicht diese Aussage für den Paarfluss ohnehin nicht.

## 5. Eine Fassung, die der Einwand nicht trifft

Hängt das Gewicht nur von (t, s) ab, hat es die Form 1[t ≤ k](s − t) + f(t) − f(s) (Summe unverändert, weil t und s gleich verteilt sind) und ist es auf allen Wertepaaren nichtnegativ, dann ist es |s − m| auf den überspannenden Merkmalen mit einer Nulllinie m zwischen k und k + 1. (Kurze Fallunterscheidung, behauptet.) Frei ist also nur m, auf jeder Stufe einzeln.

**Freie Nulllinie:** Man darf m_{k−1} in [k − 1, k] und m_k in [k, k + 1] je Paar wählen. Auch dann folgt R_{k−1} ≤ R_k. Der Einwand aus Abschnitt 3 verlangt jetzt nur, dass c = m_k − m_{k−1} nahe bei sin φ / φ liegt, statt fest bei 1. Im Zellentest (m_{k−1} = k − c/2, m_k = k + c/2, zwei Blätter, Gleitkomma):

| Block | n | brauchbare c | sin φ / φ |
|---|---|---|---|
| 12er B | 240 / 972 | 0,60 bis 0,98 / 0,64 bis 0,82 | 0,72 |
| Dot | 432 / 1200 | 0,64 bis 0,98 / 0,72 bis 0,88 | 0,80 |
| ab\|cd gegen ac\|bd | 756 / 1200 | 0,74 bis 0,98 / 0,78 bis 0,94 | 0,86 |

(0,60 war das untere Ende des Suchgitters.) **Dagegen spricht:** Das Fenster schließt sich mit wachsendem n, und die richtige Wahl hängt vom Paar ab. Ein Beweis müsste die Korrelation von t und s genau kennen. Für großes n steckt in „es gibt ein passendes c“ fast die ganze Vermutung. Ich halte das für eine Umformulierung mit etwas Struktur, nicht für einen Beweisweg. Getestet ist nur die notwendige Bedingung.

**Kein Ausweg** ist das gemittelte Gewicht |s − t| / 2. Es übersteht den Zellentest bei allen Blockfamilien aus der Tabelle oben, sogar mit einem Blatt. Es liefert aber nur die Summe der Vorsprünge von (T, S) und (S, T), nicht den einzelnen.

## 6. Was für das strenge „T gewinnt“ fehlt

Sei D_k der Vorsprung auf Stufe k. Es gilt R_k − R_{k−1} = D_k (exakt in jedem Lauf mitgeprüft).

**Zusatzaussage (Z).** Es gibt eine Menge Y von Zielen, deren Platz größer ist als das Gewicht aller Quellen im Abstand höchstens zwei: W_k(Y) > W_{k−1}(N(Y)).

- Gibt es einen vollständigen Fluss, dann ist (Z) **gleichwertig** mit D_k > 0. Denn frei bleibt genau R_k − R_{k−1} = D_k. Ist D_k > 0, nimmt man Y = alle Ziele. Umgekehrt kann Y nicht voll werden.
- (Z) ist also keine kleine Zugabe, sondern der strenge Teil der Vermutung selbst. Nützlich wäre nur ein **örtlicher** Grund, am einfachsten ein *einsames Ziel*: ein Merkmal, das k überspannt und im Abstand zwei keine Quelle hat.
- Einsame Ziele gibt es bei kleinem k, am Rand verschwinden sie (`streng.cpp`, exakt, Zufallspaare und Paare mit einem oder drei Nachbartauschen):

| n, k | Paare | mit einsamem Ziel | kleinstes D_k (halbe Zählung) |
|---|---|---|---|
| 12, 2 (weit vom Rand) | 847 | 733 | 7 |
| 9, 2 (Rand) | 5.385 | 1.400 | 1 |
| 12, 3 (Rand) | 847 | 23 | 4 |
| 15, 4 (Rand) | 170 | **0** | 48 |
| 18, 5 (Rand) | 33 | **0** | 720 |

**Urteil:** eigene Lücke, folgt nicht leicht. An den großen Paaren aus Abschnitt 2 ist D_k > 0 erfüllt, aber dort gibt es keinen Paarfluss mehr, zu dem (Z) die Ergänzung wäre.

## 7. Empfehlung an den Skeptiker

Dem Paarfluss **keine** Beweisrunde geben, auch nicht mit drei oder vier Blättern. Allgemeiner Prüfstein für neue Ideen: Wer Gewicht zwischen Merkmalen mit einer festen Zahl von Blättern verschiebt, muss erklären, wie die beiden Hälften t < s und s < t ihr Gewicht ausgleichen. Der schnellste Test sind Kopien von 12er B mit n = 240 bis 972.

## Wiederholen

```
cd ideenrunde/6-paarfluss-test            # Python 3 mit numpy, scipy, gmpy2; g++
sh alle_pruefungen.sh kurz                # alle exakten Verstöße bis n = 576, beide Programme (ohne "kurz" auch n = 972)
python3 suche.py control                  # Kontrolle n = 8, k = 2
python3 suche.py table 0,1,2,3,4,5,6,7 1,7,2,5,3,0,4,6 192,432,1200     # Zahlen aus 3 und 5
python3 suche.py climb 12 17 5 85         # Suche nach Blöcken (Zeitgrenze, Ergebnis je nach Rechner)
python3 nachbar_grenze.py                 # Nachbarn (2,2,2,n-6)
g++ -O3 -march=native streng.cpp -o /tmp/streng && /tmp/streng 12 3 1 300
g++ -O3 -march=native ohne_ziel.cpp -o /tmp/oz && /tmp/oz 21 6 3 45
```
