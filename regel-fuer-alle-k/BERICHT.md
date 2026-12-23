# Gibt es eine Regel für alle k in den Bilanztabellen?

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Baut auf `../kleine-k/BEWEIS.md` (PR 106) auf, Bezeichnungen wie dort.
**Status: alles hier ist behauptet, nichts ist geprüft.** Keine zweite Sitzung und kein Mathematiker hat es gelesen, nichts steht in Lean.
Bei jeder Zahl steht, ob sie *exakt* (ganze Zahlen) oder in *Gleitkomma* gerechnet ist. Gleitkomma ist ein Hinweis, kein Beleg.

## 0. Kurz

1. **Eine Regel für alle k ist nicht gefunden.** Die Vermutung ist damit für kein neues Paar (n, k) bewiesen.
2. **Die einfache Bilanz reicht grundsätzlich nicht.** Einfach heißt: Sie vergleicht t und s nur am selben Merkmal und an direkten Nachbarn (φ und θ, ohne η). Satz 1 zeigt mit einem kurzen Handbeweis, warum es für manche Formen
   keine solche Tabelle geben kann. Das trifft 9 der 265 Formen bei n = 15, k = 4 (exakt). Für k = 5 und k = 6 ist es am Rand an je einer Form exakt belegt.
3. **Mit Blattpaaren (η) ist kein Hindernis aufgetaucht.** An allen am Rand gerechneten Formen bis k = 8 bleibt der Spielraum positiv (Gleitkomma, nur eine notwendige Bedingung). Ob es für jedes k und jede Form eine Tabelle gibt, ist **offen**.
4. **Mit Blattpaaren genügt eine einzige Tabelle für alle Formen** bei (12, 3), (13, 3) und (14, 3) (exakt). Bei (15, 4) ist das offen, die Suche fand keine. In PR 106 brauchte (12, 3) sechs Tabellen. Eine Formel in n, k und w wäre also nicht schon dadurch ausgeschlossen, dass jede Form
   ihre eigene Tabelle braucht.
5. **Ein Beweis ohne geschlossene Formel ist denkbar** (Abschnitt 5): Es würde eine Ungleichung genügen, in der keine Tabelle mehr vorkommt. Bewiesen ist sie nicht.
6. **Die Tabellen werden mit k verwickelter.** Für (9, 2) genügen die Stufen von t und s allein. Bei (12, 3) fand die Suche ohne Blattpaare oder ohne die Änderung von w keine gemeinsame Tabelle mehr. Eine geschlossene Formel konnte ich in keiner lesen.

## 1. Woran man das Scheitern erkennt

Eine Tabelle belegt ein Paar von Formen, wenn A(T) + B(S) > −ε ist (`../kleine-k/BEWEIS.md`, Lemma 1). A(T) und B(S) sind Minima über alle *zulässigen* Funktionen σ und τ: Werte von 1 bis w(x), Schrittweite höchstens 1 beim Umfärben eines Blatts.
Um zu zeigen, dass es **keine** Tabelle gibt, reicht also ein Paar (σ, τ), das jede Tabelle überlistet. Es muss kein wirklicher Baum dahinterstehen.

> **Satz 1.** Sei T eine Form und k ≥ 2. Es gebe Merkmale x₀ und x₁, deren Nachbarn alle nicht konstant sind, mit
>
> - t(x₀) = k − 1 und kein Nachbar von x₀ hat t = k − 2,
> - t(x₁) = k und kein Nachbar von x₁ hat t = k + 1,
> - w(x₀) = w(x₁), und für e = −1 und e = +1 gleich viele Nachbarn y mit t(y) = k − 1 und w(y) = w(x₀) + e bei x₀ wie bei x₁.
>
> Dann gibt es für T gegen dieselbe Form keine Tabelle (g, φ, θ, ε) mit η = 0, für kein ε > 0.

*Beweis.* Sei σ = τ die Funktion, die aus t entsteht, wenn man t(x₀) auf k hebt und t(x₁) auf k − 1 senkt. Sie ist zulässig: Alle Nachbarn von x₀ und x₁ haben t = k − 1 oder k, und w(x₀) = w(x₁) ≥ t(x₁) = k.

*Die Tabelle merkt nichts:* P(t, σ) = P(τ, t). Beim Anteil φ kommt links wie rechts φ(k−1, k, w) − φ(k−1, k−1, w) + φ(k, k−1, w) − φ(k, k, w) zu P(t, t) dazu, mit w = w(x₀).
Für θ sei a_e die Zahl der Nachbarn von x₀ mit t = k − 1 und w-Änderung e, c_e dieselbe Zahl für x₁. Von x₀ und x₁ aus gibt es zu jedem e gleich viele Nachbarn, weil w gleich ist.
Die Zahlen der Nachbarn mit t = k unterscheiden sich also um c_e − a_e. Zu P(t, σ) kommt deshalb für jedes e

    (a_e − c_e) · [θ(k−1, k, w+e, −e) − θ(k−1, k−1, w+e, −e) − θ(k, k, w+e, −e) + θ(k, k−1, w+e, −e)]

und zu P(τ, t)

    (a_e − c_e) · [θ(k, k−1, w, e) − θ(k−1, k−1, w, e) − θ(k, k, w, e) + θ(k−1, k, w, e)].

Für e = ±1 ist a_e = c_e, beides ist 0. Für e = 0 (nur möglich bei ungeradem n und w = L) sind die beiden Ausdrücke gleich.

*Der Schluss:* τ nimmt jeden Wert gleich oft an wie t, also fällt g weg. In R(τ, t) = Σ([τ = k](t − k) − ε[τ < k ≤ t]) + 0 − P(τ, t) bleiben nur zwei Stellen übrig: x₀ gibt −1, x₁ gibt −ε. Also ist
A(T) + B(T) ≤ P(t, σ) + R(τ, t) = −1 − ε < −ε. ∎

**Gezählt** (`two_characters.py`, exakt, alle Formen, `ergebnisse/two_characters.txt`):

| n, k | Lage | Formen mit so einem Paar x₀, x₁ |
|---|---|---|
| 8, 2 | n = 3k + 2 | 1 von 4 (vier Kirschen, dort ist die Vermutung falsch) |
| 11, 3 | n = 3k + 2 | 2 von 18 (dort ist die Vermutung ebenfalls falsch) |
| 9, 2 und 12, 3 | Rand | 0 von 6 und 0 von 37 |
| **15, 4** | Rand | **9 von 265** (Nummer 188, 189, 191, 239, 241, 247, 251, 252, 254, gezählt ab 0) |
| 18, 5 | Rand | 0 von 2.410, siehe aber Satz 2 |

Die neun Formen gehören zu den 12, bei denen in PR 106 die Suche ohne η erfolglos war. Für die übrigen drei (90, 169, 183) steht hier kein Beleg.

> **Satz 2 (Mischungen).** T habe Gewichte u(x), d(x) ≥ 0 mit max u + max d ≤ 1, u = 0 wo t = w, d = 0 wo t = 1, und für Nachbarn x, y: u(x) ≤ u(y) falls t(y) = t(x) − 1, und d(x) ≤ d(y) falls t(y) = t(x) + 1. Zieht man eine Zahl U
> gleichverteilt aus [0, 1] und setzt σ = t + 1 wo u > U, σ = t − 1 wo d > 1 − U, sonst σ = t, dann ist σ immer zulässig.
> Seien (u, d) und (u', d') zwei solche Gewichte, σ und τ die zugehörigen Funktionen. Stimmen die gemittelten Paarzahlen von (t, σ) und (τ, t) am selben Merkmal und an Nachbarn (je Werten von w) überein, und ist
> E = Σ_{t = k} (u − d) ≤ 0 und c = Σ_{t = k−1} u ≥ 1, dann gibt es für T gegen dieselbe Form keine Tabelle mit η = 0.

*Beweis.* Keine Stelle wird zugleich gehoben und gesenkt, weil max u + max d ≤ 1 ist. Wird x gehoben und ist t(y) = t(x) − 1, dann wird y auch gehoben. Entsprechend beim Senken. Gleiches gilt für Paare mit t(x) = t(y): Dass eins gehoben und das andere
gesenkt wird, geht wieder nicht. Bei t(y) = t(x) + 1 rücken die Werte durch Heben von x oder Senken von y nur zusammen (höchstens Abstand 1). Also ist σ zulässig. Im Mittel über U ist dann P(t, σ) + R(τ, t) = Σ_{t=k}(σ − k) − ε·#{t < k ≤ σ}, weil dieser Ausdruck wie
g, φ und θ nur von den Paarzahlen am selben Merkmal abhängt. Das ist E − εc ≤ −ε. Ein Minimum ist höchstens so groß wie ein Mittelwert, also A(T) + B(T) ≤ −ε. ∎

Belege dazu liegen in `pseudo/`, `check_pseudo.py` rechnet alle Voraussetzungen für alle 2^(n−1) − 1 Merkmale mit ganzen Zahlen nach (`ergebnisse/pseudo.txt`):

| n, k | Form | E/c |
|---|---|---|
| 15, 4 | zwei Formen, auch von Satz 1 erfasst | −1 |
| 18, 5 | eine Form, `pseudo/n18.txt` | −1 |
| 21, 6 | drei gleiche Äste mit je 7 Blättern, `pseudo/n21.txt` | −0,172 |

In Gleitkomma scheitern bei (18, 5) 75 von 130 Formen mit mindestens acht Kirschen und bei (27, 8) die Form aus drei gleichen Ästen mit je 9 Blättern (−0,318). Bei (24, 7) bleiben zwei gerechnete Formen knapp positiv (0,168 und 0,028).

## 2. Mit Blattpaaren: Spielraum am Rand

Gerechnet ist der kleinste Wert von E/c über Mischungen, die auch auf Blattpaaren dieselben Paarzahlen haben und von t um höchstens 1 abweichen (`suche/tan.py`, **Gleitkomma**, T gegen dieselbe Form).
Ein negativer Wert hieße: keine Tabelle. Ein positiver Wert heißt nur, dass dieser Einwand nicht greift. Er ist eine obere Schranke für das, was eine Tabelle leisten kann.

| n, k | Form | ohne Blattpaare | mit Blattpaaren | kleinster gefundener Wert wirklicher Bäume S |
|---|---|---|---|---|
| 12, 3 | zwei Äste mit je drei Kirschen | 0,417 | 0,431 | 0,5 |
| 15, 4 | Nummer 252 | −1 | 0,333 | 1/3 |
| 18, 5 | drei Äste mit je drei Kirschen | 0,222 | 0,250 | 1/4 |
| 21, 6 | drei Äste mit je 7 Blättern | −0,172 | mindestens 0,075 (aus einer engeren Fassung) | |
| 24, 7 | vier Äste mit je drei Kirschen | 0,028 | 0,158 | 1/6 |
| 24, 7 | drei Äste mit je 8 Blättern | 0,168 | 0,275 | |
| 27, 8 | drei Äste mit je 9 Blättern | −0,318 | 0,193 | |

Bemerkenswert ist, dass die Schranke am Rand mehrmals genau den Wert 1/(k − 1) trifft. Diesen Wert hat der knappste Nachbarbaum (`../rand-ab-k5/BERICHT.md`, Abschnitt 2). Ein größeres ε kann dort keine Tabelle haben.
Bei (18, 5) sind weitere gleichmäßige Formen gerechnet, alle Ergebnisse positiv (kleinstes 0,245), einige Rechnungen brachen numerisch ab und zählen nicht. Eine Rechnung für (30, 9) lief in die Zeitgrenze. Für große k gibt es keinen Beweis, weder dass Blattpaare reichen noch dass sie irgendwann versagen.

## 3. Eine Tabelle für alle Formen

`tabellen/`, nachgerechnet mit dem unveränderten Prüfprogramm `../kleine-k/check_cert.cpp`, Ausgaben in `ergebnisse/`, jeweils `ALL PAIRS COVERED` (**exakt**):

| n, k | Formen | Tabelle | darf abhängen von |
|---|---|---|---|
| 9, 2 | 6 | `n9_nur_stufen.txt` | φ(t, s) und θ(t, s), weder w noch Blattpaare |
| 12, 3 | 37 | `n12_ohne_w.txt` | φ(t, s), θ und η mit der **Änderung** von w, nicht mit w selbst |
| 12, 3 | 37 | `n12.txt` | alles |
| 13, 3 | 66 | `n13.txt` | alles |
| 14, 3 | 135 | `n14.txt` | alles |

Neue Fälle der Vermutung sind das nicht, (12, 3) bis (14, 3) stehen schon in `../kleine-k/`. Neu ist, dass eine Tabelle genügt. Ohne Blattpaare geht das bei (12, 3) nicht (Gleitkomma: −0,22, passend zu `../versuche/kleine-k.md`).

**Bei (15, 4) ist es offen.** Drei Suchläufe nach einer Tabelle für alle 265 Formen, samt Fortsetzungen, endeten ohne Ergebnis: Der Spielraum schrumpfte langsam auf etwa 0, bevor alle Bedingungen erfüllt waren. Ein Gegenbeleg ist das nicht. Das lineare Programm über die
gesammelten 7.470 Bedingungen des ersten Laufs erlaubt noch ε bis 0,049 (Gleitkomma), der Abbruch kann also an der Rechengenauigkeit der Suche liegen. Fertig sind für (15, 4) weiterhin nur die 79 Tabellen aus PR 106.

Bei (18, 5) habe ich dasselbe für neun gleichmäßige Formen auf einmal begonnen und nach etwa 30 Minuten Rechenzeit ohne Ergebnis abgebrochen.

## 4. Gesucht: die Formel

Alles in diesem Abschnitt ist **Gleitkomma**.

**Welche Einträge braucht man?** Bei (12, 3) mit allen 37 Formen, volle Bedingungen, ε = 0,01:

| erlaubt ist | freie Zahlen | gemeinsame Tabelle |
|---|---|---|
| φ(t, s), θ und η mit Änderung von w | 186 | ja (exakt bestätigt) |
| φ(t, s), θ(a, b), η mit Änderung von w | 161 | ja, sehr knapp |
| dasselbe mit η(a, b) statt η mit Änderung von w | 138 | nicht gefunden |
| nur Stufen in φ, θ, η | 113 | nicht gefunden |
| ohne θ | 126 | nicht gefunden |

Die dünnste gefundene Tabelle bei (12, 3) hat noch 84 von null verschiedene Einträge ohne erkennbares Muster, bei (9, 2) sind es 16.

**Hängt die Tabelle einfach von k ab?** Ansatz: Einträge nur aus a − k, b − k (gekappt auf vier oder fünf Stufen um k), der Änderung von w und je nach Fassung dem Abstand L − w, geteilt durch n bei Nachbarn und durch n(n−1)/2 bei Blattpaaren. Getestet nur mit der Fassung aus Abschnitt 2,
also als notwendige Bedingung, an sehr gleichmäßigen Formen am Rand:

- Ganz ohne k passt eine Tabelle für fünf Formen mit k = 3, 4, 4, 5 und 7 (0,085). Kommt die Form mit k = 6 aus drei Ästen dazu, scheitert der Ansatz (−0,083).
- Dürfen die Einträge zusätzlich linear von 1/k abhängen, passt es für alle sechs, quadratisch ebenso (0,011 und 0,049, der größere Wert gehört zum größeren Ansatz). Das ist wenig wert: Schon linear sind es 370 freie Zahlen bei nur sechs Formen.
- Mit der zusätzlichen Form aus vier Ästen mit je drei Kirschen (24, 7) und dem linearen Ansatz lief die Rechnung in die Zeitgrenze, dazu gibt es kein Ergebnis.
- Für die vollen Bedingungen ist das Kappen auf Stufen nahe k so nicht erlaubt: Kappt man auch φ, gibt es schon bei (9, 2) für keine Form gegen sich selbst eine Tabelle.

**Folge.** Es gibt keinen Kandidaten für eine Formel, den man an Stichproben für k = 5 und 6 hätte testen können. Dieser Teil des Auftrags ist gescheitert.

## 5. Ginge es ohne geschlossene Formel?

Ja, im Prinzip. Man muss die Tabelle nicht hinschreiben, es genügt zu zeigen, dass es eine **gibt**. Das lässt sich ohne Tabelle sagen:

> **Lemma 3.** Seien T und S Formen mit n Blättern. σ sei eine Mischung zulässiger Funktionen neben t = l(·, T), τ eine Mischung zulässiger Funktionen neben s = l(·, S), und die gemittelten Paarzahlen von (t, σ) und (τ, s) seien am selben Merkmal, an Nachbarn und an
> Blattpaaren (je Werten von w) gleich. Setze E = Σ_{t = k} (σ − k) und c = #{t < k ≤ σ}, beides gemittelt. Gibt es ein q > 0 mit E ≥ q·c für **alle** solchen Paare (σ, τ), dann gibt es für (T, S) eine Tabelle mit ε = q.

*Beweis.* Für ε = q ist das größte mögliche A(T) + B(S) nach dem Minimax-Satz das kleinste E − q·c über alle solchen Paare: Die Mischungen bilden zwei Vielecke in endlich vielen Dimensionen, der Ausdruck P(t, σ) + R(τ, s) ist linear in der Tabelle und in den Mischungen,
und wo die Paarzahlen nicht übereinstimmen, wird er für passende Tabellen beliebig groß. Das kleinste E − q·c ist nach Voraussetzung ≥ 0, also gibt es eine Tabelle mit A(T) + B(S) > −q. ∎

Damit wird aus der Suche nach einer Formel eine **Ungleichung ohne Tabelle, ohne ε und ohne w-Formel**: „Gleiche Paarzahlen erzwingen E ≥ q·c.“ Mit c ≥ 1 aus dem Fall k − 1 wäre das ein Induktionsschritt für alle k. Gleitkomma und nur nahe bei t (Abschnitt 2) passt dazu
q = 1/(k − 1) oder etwas weniger. **Eine Beweisidee dafür habe ich nicht**, und die Aussage ist stärker als die Vermutung, kann also für große k falsch sein, obwohl die Vermutung stimmt.

**Vorschlag für den nächsten Schritt**, in dieser Reihenfolge:

1. **Erst angreifen.** Für große k gezielt Mischungen mit gleichen Paarzahlen und E ≤ 0 suchen, die nur von t und wenigen örtlichen Größen abhängen. Findet man eine, ist die Bilanz mit Blattpaaren für alle k erledigt, und man spart sich den Rest.
2. **Eine Eigenschaft dazunehmen.** Die Bilanz benutzt von S nur „Schrittweite 1“ und „höchstens w“. `../neuer-zugang/BERICHT.md` nennt die Submodularität von l(·, S) als starke Eigenschaft. Verlangt man sie auch von σ und τ, bleiben weniger Mischungen übrig, und Lemma 3 gilt
   sinngemäß weiter. Ob dann vielleicht schon Nachbarn ohne Blattpaare reichen, ist nicht gerechnet. An den neun Formen aus Satz 1 ließe es sich schnell testen.
3. **Nicht weiterverfolgen:** Bilanzen nur mit φ und θ in der jetzigen Fassung (Satz 1 und 2) und das Ausrechnen von Tabellen für einzelne weitere n.

## 6. Nachrechnen

    g++ -O3 -march=native -std=c++17 -pthread -o check_cert ../kleine-k/check_cert.cpp
    ./check_cert formen/shapes_14.txt 1 tabellen/n14.txt                  # unter 2 s, ebenso die anderen
    python3 check_pseudo.py pseudo/*.txt                                  # etwa 30 s
    python3 two_characters.py 4 ../kleine-k/formen/shapes_15.txt          # wenige Sekunden

Formenlisten aus `../nachrechnung/shapes.py`, `check_cert` prüft bei den Tabellen selbst, dass keine Form fehlt. Die Listen in `two_characters.py` werden nicht auf Vollständigkeit geprüft. `suche/` enthält die Suchprogramme (Gleitkomma, brauchen `highspy`,
`exact.py` auch `python-flint`), nichts Exaktes hängt von ihnen ab. `search_tie.py` ist `../kleine-k/suche/search_cert.py` mit dem Zusatz `tie=PHI/THETA/ETA` für eingeschränkte Tabellen.
