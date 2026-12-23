# Die Vermutung für k = 4

**Status: behauptet.** Rechnergestützt, nicht in Lean. Von einer frischen Sitzung gegengelesen und für n = 15 bis 20 mit eigenem Programm vollständig nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-106.md`). Von keinem Mathematiker gelesen. Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6.
Alle Rechnungen, auf die sich der Beweis stützt, laufen mit ganzen Zahlen und über nachweislich alle Baumformen.

## 1. Aussage

T ≠ S sind ungewurzelte binäre Bäume mit denselben n benannten Blättern, t(x) = l(x, T) und s(x) = l(x, S) die Änderungszahlen eines zweifarbigen Merkmals x.

> **Satz.** Für k = 4 und jedes n ≥ 15 = 3k + 3 ist Σ_{t(x) = 4} s(x) > Σ_{t(x) = 4} t(x), für alle T ≠ S.

Das ist Fischers Vermutung (arXiv 2403.01282, Vermutung 2) für k = 4 im ganzen Bereich. Für n ≥ 21 steht sie schon in `../schranke-4-25k/BEWEIS.md` (geprüft, Lean-Satz `isUniqueMPTree_of_leafBound_le`,
`../pruefungen/pr-052.md`). Neu sind **n = 15 bis 20**, und nur die werden hier bewiesen.

| n | Formen | Weg | Dateien |
|---|---|---|---|
| 15 | 265 | Minimalschnitte (Abschnitt 4) | `tabellen/n15/` |
| 16 | 552 | Minimalschnitte | `tabellen/n16/` |
| 17 | 1.132 | Minimalschnitte | `tabellen/n17/` |
| 18 | 2.410 | Flüsse je Form (Abschnitt 5) | `tabellen/ft18` |
| 19 | 5.098 | Flüsse je Form | `tabellen/ft19` |
| 20 | 11.020 | Flüsse je Form | `tabellen/ft20` |

**Was nicht gezeigt ist.** Für k ≥ 5 folgt nichts. Die Tabellen gelten je für ein Paar (n, k), der Aufwand wächst mit 2ⁿ und der Zahl der Formen.

**Die Idee in einem Satz.** Zwei Bäume S und T zu vergleichen, wäre für alle Paare aussichtslos (bei n = 15 etwa 8·10¹² Bäume). Die Bilanz unten zerlegt den Vorsprung in einen Teil, den man für **jedes denkbare** s nur aus
der Form von T abschätzt, und einen Teil, den man für jedes denkbare t nur aus der Form von S abschätzt. Dann genügt es, jede Form einmal zu untersuchen.

## 2. Bezeichnungen und bekannte Tatsachen

Merkmale zählen ab hier bis auf Vertauschen der beiden Farben, das ändert t und s nicht und halbiert nur alle Summen. X ist die Menge der 2^(n−1) − 1 nicht konstanten Merkmale, x^i ist x mit umgefärbtem Blatt i, w(x) die Zahl der Blätter
mit der selteneren Farbe, L = ⌊n/2⌋. Es gilt:

- (a) t und s ändern sich beim Umfärben eines Blattes um höchstens 1, w ebenso.
- (b) 1 ≤ t(x), s(x) ≤ w(x) ≤ L auf X. Die obere Schranke gilt, weil es genügt, an jedem Blatt der selteneren Farbe die Blattkante zu ändern.
- (c) Für jedes v gibt es gleich viele x mit t(x) = v wie mit s(x) = v (bekannt, siehe `../schranke-5k/BEWEIS.md`). Also ist Σ_X (g(t) − g(s)) = 0 für jede Funktion g.
- (d) Sei c = #{x ∈ X : t(x) < k ≤ s(x)}. Gilt die Vermutung für (n, k − 1), dann ist c ≥ 1. Denn aus Σ_{t = k−1} (s − (k − 1)) > 0 folgt ein x mit t = k − 1 und s ≥ k.

Gesucht ist E = Σ_{x ∈ X, t(x) = k} (s(x) − k) > 0.

**Der Fall k = 3 davor.** Für n ≥ 16 ist die Vermutung für k = 3 geprüft (derselbe Lean-Satz, n_3 = 16), also c ≥ 1 für k = 4. Für n = 15 zeigt die Tabelle `tabellen/ft15_3` mit Abschnitt 5 die Vermutung für (15, 3).
Dort braucht (d) den Fall (15, 2), und der ist geprüft (n_2 = 11).

## 3. Die Bilanz

Gegeben seien beliebige Zahlen g(v), φ(t, s, w), θ(a, b, w, δ), η(a, b, w, δ) und ein ε > 0. x^ij ist x mit den beiden umgefärbten Blättern i < j. Setze für Funktionen t, s auf X

    Θ(t, s) = Σ θ(t(x), s(x^i), w(x), w(x^i) − w(x)),   Summe über alle x ∈ X und i mit x^i ∈ X,
    H(t, s) = Σ η(t(x), s(x^ij), w(x), w(x^ij) − w(x)),  Summe über alle x ∈ X und i < j mit x^ij ∈ X,
    P(t, s) = Σ_X φ(t, s, w) + Θ(t, s) + H(t, s),
    R(t, s) = Σ_X ( [t = k](s − k) + g(t) − g(s) − ε[t < k ≤ s] ) − P(t, s).

Zusammengezählt heben sich P und g weg, also ist **E = ε·c + P(t, s) + R(t, s)**.

In P(t, s) denke man sich t fest und s vergessen. Von s weiß man wegen (a) und (b) noch, dass es eine Funktion X → {1, …, L} mit s(x) ≤ w(x) ist, die sich beim Umfärben eines Blattes um höchstens 1 ändert. Solche Funktionen heißen
*zulässig*. Setze

    A(T) = min { P(t, σ) : σ zulässig },     B(S) = min { R(τ, s) : τ zulässig }.

> **Lemma 1.** E ≥ ε·c + A(T) + B(S). Ist c ≥ 1 und A(T) + B(S) > −ε, so ist E > 0.

Das folgt sofort aus der Gleichung, denn das wahre s und das wahre t sind zulässig. ∎

A(T) hängt nur von der **Form** von T ab, also nicht von den Blattnamen: Vertauscht man die Namen, permutiert das X, und w, die Nachbarschaft und die Zulässigkeit bleiben erhalten. Ebenso B(S). Es genügt also, für jedes Paar von Formen,
auch für zwei gleiche, eine Tabelle (g, φ, θ, ε) mit A + B > −ε zu haben. Verschiedene Paare dürfen verschiedene Tabellen haben.

Neu gegenüber `../schranke-4-25k/BEWEIS.md` ist, dass die Zahlen von w abhängen dürfen und dass θ und η das t an einer Stelle mit dem s an einer Nachbarstelle vergleichen. w und die Nachbarschaft sind für beide Bäume dieselben. Ohne w fand das lineare Programm schon bei n = 9, k = 2 keine Tabelle.
Meist reicht η = 0. Gebraucht wurde η für einige sehr gleichmäßige Formen bei n = 15 und für die großen Gruppen, in denen Formen auch mit sich selbst verglichen werden, bei n = 17 (ohne η müsste man sie viel feiner teilen).

## 4. Die beiden Minima sind Minimalschnitte (n = 15, 16, 17)

> **Lemma 2.** A(T) und B(S) sind Werte von Minimalschnitten in einem Netzwerk. Jeder zulässige Fluss darin gibt eine untere Schranke.

*Beweis.* In P(t, σ) hängt jeder Summand nur von σ an **einer** Stelle ab, also ist P(t, σ) = Σ_x κ_x(σ(x)). Dabei ist κ_x(l) die Summe aus φ(t(x), l, w(x)), θ(t(x^i), l, w(x^i), w(x) − w(x^i)) über die Nachbarn und η entsprechend über die x^ij. In R(τ, s) ist es genauso.
Zu x nimmt man eine Kette von Kanten mit den Gewichten κ_x(1) − m_x, …, κ_x(w(x)) − m_x, m_x = min κ_x, von der Quelle zur Senke. Die l-te Kante durchzuschneiden heißt σ(x) = l. Kanten mit unendlichem Gewicht rückwärts in der Kette sorgen für genau einen
Schnitt je Kette, und unendliche Kanten von der Stelle „σ(x) > l“ zur Stelle „σ(y) > l − 1“ für Nachbarn x, y in beiden Richtungen für σ(y) ≥ σ(x) − 1. Endliche Schnitte entsprechen genau den zulässigen σ, der Wert ist Σκ − Σm. Jeder Fluss ist
höchstens so groß wie jeder Schnitt. ∎

**Symmetrien.** Eine Symmetrie der Form von T permutiert X und lässt P(t, ·) unverändert. Mit zwei zulässigen σ, σ' sind auch min(σ, σ') und max(σ, σ') zulässig, und die Summe der beiden Werte bleibt gleich, weil die Kosten stellenweise
sind. Also ist das punktweise Minimum aller Minimalstellen wieder eine, und sie ist unter allen Symmetrien unverändert. Man darf daher Merkmale, die durch Symmetrien ineinander übergehen, zu einem Punkt zusammenfassen und
die Kosten mit der Größe der Klasse malnehmen. Verbunden sind zwei Klassen, wenn irgendwelche Vertreter Nachbarn sind. Das Prüfprogramm nutzt nur Blattvertauschungen, von denen es nachrechnet, dass sie t an jeder Stelle erhalten.

**Was `check_cert.cpp` nachrechnet.** Alles mit 64-Bit-Zahlen, die Tabellen sind ganze Zahlen über einem gemeinsamen Nenner.

1. Jede Zeile der Formenliste ist ein binärer Baum mit den Blättern 0, …, n − 1. Keine zwei sind gleich geformt, und Σ n!/|Aut| ist (2n − 5)!!, die Zahl aller Bäume. Also fehlt keine Form.
2. t(x) nach Fitch für alle x, dazu (a) und t ≤ w an jeder Stelle.
3. Für jede Tabelle und jede dort genannte Form das Netzwerk aus Lemma 2 und darin ein Fluss. Kapazitäten und Flusserhaltung werden danach Kante für Kante geprüft. Der Flusswert ist die Schranke für A oder B, dem Algorithmus muss man also nicht glauben.
4. Ein Paar von Formen gilt als erledigt, wenn die beiden Schranken einer Tabelle zusammen > −ε sind. Am Ende müssen alle Paare erledigt sein.

**Ergebnis.** Ausgaben in `ergebnisse/check_cert_N_K.txt`, jeweils mit der Zeile `ALL PAIRS COVERED`:

| n, k | Formen | Paare von Formen | Tabellen | davon mit η |
|---|---|---|---|---|
| 15, 4 | 265 | 70.225 | 79 | 2 |
| 16, 4 | 552 | 304.704 | 10 | 0 |
| 17, 4 | 1.132 | 1.281.424 | 10 | 3 |

Am Rand n = 15 ist es am knappsten: Für die 47 gleichmäßigsten Formen mit 6 oder 7 Kirschen (Kirsche = zwei Blätter am selben inneren Knoten) braucht man viele kleine Gruppen, danach wird es leichter.

## 5. Flüsse je Form (n = 18, 19, 20 und n = 15, k = 3)

Hier genügt eine einzige Tabelle für alle Formen, ohne w. Sie verfeinert `../schranke-4-25k/BEWEIS.md`: Das dortige Flusslemma, das für alle Bäume zugleich gilt, wird durch Flüsse ersetzt, die für jede Form einzeln ausgerechnet sind.

Eine *Option* j besteht aus einer Stufe v_j und drei Zahlen up_j, same_j, down_j ≥ 0. Sie heißt für einen Baum T *möglich*, wenn man an jedem x mit t(x) = v_j die Menge 1 so auf Nachbarn x^i verteilen kann, dass jedes y mit
t(y) = v_j + 1, v_j, v_j − 1 insgesamt höchstens up_j, same_j, down_j erhält. Dazu gehören Zahlen f_{0,j}(s) ≥ 0 und f_{1,j}(t) ≥ 0, außerhalb von 1, …, L gleich 0. Schreibe c_j(y) für die passende der drei Zahlen, wenn |t(y) − v_j| ≤ 1, sonst 0.

> **Lemma 3.** Jede Option sei für jeden Baum mit n Blättern möglich, und für alle t, s ∈ {1, …, L} gelte
>
>     [t = k](s − k) + g(t) − g(s) − ε[t < k ≤ s]
>       + Σ_j ( [t = v_j] f_{0,j}(s) − c_j(t)·max_{|e| ≤ 1} f_{0,j}(s + e) )
>       + Σ_j ( [s = v_j] f_{1,j}(t) − c_j(s)·max_{|e| ≤ 1} f_{1,j}(t + e) )  ≥  0.
>
> Dann ist E ≥ ε·c.

*Beweis.* Jedes x mit t(x) = v_j verschickt die Menge f_{0,j}(s(x)) im Verhältnis der möglichen Verteilung. Bei y kommt höchstens c_j(t(y)) mal das größte f_{0,j}(s(x)) der Absender an, und die haben |s(x) − s(y)| ≤ 1. Alles Verschickte kommt an,
also ist die Summe der ersten Klammer über X höchstens 0 für jedes j. Die zweite Klammer ist dasselbe mit S. Summiert man die Ungleichung über X, bleibt mit (c) E − ε·c ≥ 0. ∎

`check_flows.cpp` rechnet die Ungleichung für alle (t, s) nach und für **jede Form und jede Option** eine Verteilung: Erst versucht es eine gewichtete Aufteilung, aufgerundet in ganzen Zahlen und danach gegen die Grenzen geprüft. Reicht sie nicht, sucht
es einen Maximalfluss und prüft ihn Kante für Kante. Die Vollständigkeit der Formenliste prüft es wie oben.

**Ergebnis.** Ausgaben in `ergebnisse/check_flows_N_K.txt`, jeweils mit der Zeile `TABLE HOLDS FOR ALL SHAPES`:

| n, k | Formen | Optionen | Tabelle |
|---|---|---|---|
| 15, 3 | 265 | 4 | `tabellen/ft15_3` |
| 18, 4 | 2.410 | 6 | `tabellen/ft18` |
| 19, 4 | 5.098 | 5 | `tabellen/ft19` |
| 20, 4 | 11.020 | 5 | `tabellen/ft20` |

## 6. Zusammengesetzt

n ≥ 21: `../schranke-4-25k/`. n = 18, 19, 20: Lemma 3 mit c ≥ 1. n = 15, 16, 17: Lemma 1 mit c ≥ 1. In allen Fällen kommt c ≥ 1 aus Abschnitt 2 (d). ∎

## 7. Nebenbei: k = 2 und k = 3

Mit denselben Programmen sind auch die Fälle (9, 2), (10, 2), (12, 3), (13, 3) und (14, 3) durchgerechnet (`tabellen/n9` bis `n14`), dazu (15, 3) oben. Zusammen mit den geprüften Schranken n_2 = 11 und n_3 = 16 wäre das die Vermutung für
k = 2 und k = 3 im ganzen Bereich. Dafür gibt es schon fremde Ergebnisse (`../literatur/`), hier dient es als Probe der Methode. Für k = 2 kommt c ≥ 1 aus dem Fall k = 1 (`../pruefungen/pr-009.md`). Für den Satz in Abschnitt 1 wird davon nur (15, 3) gebraucht.

## 8. Gegenproben

- **Wo die Vermutung falsch ist, muss die Methode scheitern, und zwar genau dort.** Bei n = 8, k = 2 findet die Suche für 15 der 16 Paare von Formen eine Tabelle, nur für eine Form gegen sich selbst nicht. Bei n = 11, k = 3 (18 Formen, jede gegen sich selbst) scheitert sie an genau drei Formen. `counterexamples.py` zählt direkt nach: Genau bei diesen vier Formen findet ein einziges Umhängen einen Baum derselben Form, der T schlägt, bei allen
  anderen Formen findet es keinen (`ergebnisse/gegenprobe.txt`). **Ergänzung nach dem Prüfurteil:** Das gilt nur für jede Form gegen sich selbst. Bei n = 11, k = 3 gibt es außerdem einen Gleichstand (E = 0) zwischen den verschiedenen Formen 13 und 17
  (Zeilennummern ab 0), in beiden Richtungen. Auch dort ist die Vermutung also falsch, und es kann keine Tabelle geben. Für den Satz spielt das keine Rolle.
- `selftest.py` rechnet für zufällige echte Baumpaare die Gleichung E = εc + P + R, die Tatsachen (a) bis (c) und die Schranken A und B mit eigenem Code nach. Ausgabe in `ergebnisse/selftest.txt`, ohne Abweichung.
- `check_cert -full` rechnet ohne Symmetrien. Bei n = 12 über alle Paare und bei n = 15 für die beiden Tabellen mit η kommen dieselben Ergebnisse heraus (`ergebnisse/check_cert_full.txt`; „NOT COMPLETE“ steht dort bei n = 15 nur, weil es zwei von 79 Tabellen sind).
- Eine absichtlich verfälschte Tabelle wird abgelehnt (`ergebnisse/gegenprobe.txt`).
- Die Prüfung hat unterwegs echte Fehler gefunden: Eine an 20 Stichproben gefundene Tabelle für n = 18 fiel bei 2 von 2.410 Formen durch und wurde ersetzt. Ein Zählfehler im Prüfprogramm bei η fiel auf, weil Suche und Prüfung nicht übereinstimmten. Bei n = 17 ließ die letzte Tabelle zunächst 13 von 1.281.424 Paaren offen, weil die Suche zu grob gerundet hatte. Sie wurde neu gesucht.

## 9. Nachrechnen

    cd kleine-k
    for p in check_cert check_flows; do g++ -O3 -march=native -std=c++17 -pthread -o $p $p.cpp; done
    python3 ../nachrechnung/shapes.py 15 1 | sed 's/^1 //' > /tmp/shapes_15.txt       # ebenso für die anderen n
    ./check_flows /tmp/shapes_15.txt 4 tabellen/ft15_3
    ./check_cert  /tmp/shapes_15.txt 4 tabellen/n15/*.txt

Der Liste der Formen muss man nicht glauben, die Vollständigkeit prüft das Programm. Dauer mit einem Kern: n = 15 etwa 2 Minuten, n = 16 etwa 5, n = 17 etwa 35 (mit vier Kernen 9), n = 18 bis 20 etwa 5 bis 25 Minuten.

Die Tabellen hat `suche/search_cert.py` oder ein Vorläufer davon gefunden, mit Gleitkommazahlen. Darauf kommt es für den Beweis nicht an. `make_flow_table.py` findet die Fluss-Tabellen.

## 10. Was ein Prüfer ansehen sollte

1. Lemma 1 und der Übergang „nur die Form zählt“, besonders dass auch T und S von **gleicher** Form erfasst sind (die Paare (i, i)).
2. Das Zusammenfassen nach Symmetrien (Abschnitt 4).
3. Ob `check_cert.cpp` und `check_flows.cpp` genau die Größen aus Abschnitt 3 und 5 rechnen. Am besten mit einem eigenen Programm für A(T) und B(S), wenigstens bei n = 15.
4. Der Fall c ≥ 1 bei n = 15: Er hängt an der Tabelle für (15, 3) und am geprüften Fall (15, 2).

**Für Lean** ist das noch zu groß: Bei n = 17 wären je Form 65.535 Merkmale durchzurechnen.

## 11. Quellen und Einordnung

- Vermutung: M. Fischer, arXiv 2403.01282. Umfärben einzelner Blätter und die gleiche Verteilung von t und s: siehe die Quellen in `../schranke-5k/BEWEIS.md` (Vu-Le, Pomirleanu, Steel).
- Minimalschnitt für Funktionen mit Schrittweite höchstens 1 auf einem Graphen ist ein Standardverfahren (H. Ishikawa, Exact optimization for Markov random fields with convex priors, 2003), das hier aus dem Gedächtnis zitiert ist. Der Beweis oben braucht es nicht.
- Eine eigene Suche nach Vorläufern für diesen Weg hat es nicht gegeben.
- Alles hier hat eine KI (Claude Opus 5.6) geschrieben und gerechnet. **Kein Mathematiker hat es geprüft.**
