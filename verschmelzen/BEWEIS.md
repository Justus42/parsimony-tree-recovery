# T gewinnt gegen jeden Baum mit höchstens acht gemeinsamen Teilbäumen, ganzer Bereich n ≥ 3k + 3

**Status: behauptet, nicht geprüft.** Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Rechnergestützt, nicht in Lean. Kein Mathematiker hat geprüft.
Eine frische Sitzung hat gegengelesen und mit eigenem Programm, aber derselben Beweisidee nachgerechnet, keine Lücke gefunden (`../pruefungen/pr-066.md`). Ihre Anmerkungen sind am 23.12.2026 eingearbeitet.
**Die ganze Vermutung ist damit nicht bewiesen**, siehe Abschnitt 7.

*Block* heißt wie in `../sieben-bloecke/BEWEIS.md`: ein gewurzelter Teilbaum, den T und S gemeinsam haben. Lässt sich die Blattmenge in m Blöcke zerlegen, so entstehen T und S aus zwei Bäumen T', S' auf m Blättern,
indem man in beiden Blatt i durch denselben gewurzelten Baum mit d_i Blättern ersetzt.

> **Satz D.** Sei k ≥ 1, n ≥ 3k + 3 und S ≠ T. Lässt sich die Blattmenge in höchstens acht gemeinsame Blöcke von T und S zerlegen, dann ist
> Σ_{x ∈ A_k(T)} l(x,S) > Σ_{x ∈ A_k(T)} l(x,T).

**Was neu ist.** Bis sieben Blöcke steht der Satz schon in `../sieben-bloecke/BEWEIS.md` (Status dort: behauptet, gegengelesen). Neu sind der Fall mit acht Blöcken und vor allem der Beweisweg: eine Induktion über n, die am Rand n = 3k + 3 aufgeht. Sie braucht
kein Kurvenintegral, keine Kreisscheiben und keine Sonderrechnung für kleine k. Bis sieben Blöcke rechnet das Prüfprogramm nur mit ganzen Zahlen. Ob der Weg anderswo steht, wurde nicht gesucht.

**Übernommen:** die Zählung mit X_d, Y_d (`../nachbarweg/BEWEIS.md`, Abschnitt 2, dort auch die Quellen, vor allem Vu-Le) und die Liste der Baumpaare (`../sieben-bloecke/pairs.py`). Die Identität (2) unten verallgemeinert Vu-Les Identität
I_aI_b = I_{a+b} + 4z²I_{a−2}I_{b−2}.

## 1. Ausgangspunkt

Ein Block mit d Blättern sendet Nachricht a, b oder ∗, nach Änderungen gezählt durch w_d = (X_d, X_d, Y_d). Es ist w_1 = (1, 1, 0), w_2 = (1, 1, 2z) und w_d = w_{d−1} + 2z·w_{d−2}. Also ist

    Δ(z) = Σ_x z^{l(x,T)}(l(x,S) − l(x,T)) = Σ_σ z^{c_T(σ)}(c_S(σ) − c_T(σ))·Π_i w_{d_i}(σ_i)

(Summe über alle Nachrichten σ der m Blöcke) in **jeder** Größe d_i eine Lösung von

    g(t) = g(t−1) + 2z·g(t−2)   für t ≥ 2.                                                               (1)

Zu zeigen ist [z^k]Δ > 0. Schreibe d_i = t_i + 1 mit t_i ≥ 0. Eine Funktion g(t_1, …, t_f), die (1) in jeder Variablen erfüllt, ist durch ihre 2^f Werte auf {0,1}^f bestimmt: g(t) = X_t·g(1) + Y_t·g(0) in jeder Variablen, mit X_0 = 0, Y_0 = 1.

> **Behauptung P(g, N).** Für alle t_i ≥ 0 und alle k ≥ 0 mit N + Σt_i ≥ 3k + 3 ist [z^k]g(t) > 0, falls k ≥ 1, und ≥ 0, falls k = 0.

Satz D für ein Paar (T', S') auf m Blöcken folgt aus P(Δ, m), denn n = m + Σt_i.

## 2. Zwei Blöcke verschmelzen

> **Lemma.** g(u, v) erfülle (1) in u und in v (weitere Variablen sind erlaubt), und es sei r ≥ 1. Setze G(s) = g(2r, 2r+s) − (4z²)^r·g(0, s). Dann erfüllt G auch (1), und für alle u, v ≥ 0 ist
>
>     g(u+2r, v+2r) = (4z²)^r·g(u, v) + G(u+v).                                                         (2)

*Beweis.* Sei λ + ρ = 1, λρ = −2z. Jede Lösung von (1) ist eine Kombination von λ^t und ρ^t mit von t unabhängigen Koeffizienten. Es genügt also, E(u,v) = g(u+2r, v+2r) − (4z²)^r·g(u,v) für die vier Produkte anzusehen. Für λ^uρ^v und ρ^uλ^v ist
E = 0, weil (λρ)^{2r} = (4z²)^r. Für λ^uλ^v und ρ^uρ^v hängt E nur von u + v ab. Also ist immer E(u,v) = E(0, u+v) = G(u+v). ∎

> **Induktionsschritt.** P(g, N) folgt aus diesen Behauptungen mit einer Variablen weniger:
> - P(G, N + 4r), G aus dem Lemma,
> - P(g mit u = e, N + e) und P(g mit v = e, N + e) für e = 0, …, 2r − 1.

*Beweis.* Induktion nach Σt_i. Ist u < 2r oder v < 2r, steht es da. Sonst wende (2) auf u − 2r, v − 2r an. Der Anteil von G hat den richtigen Bereich, denn die Blattzahl ist N + 4r + (u−2r) + (v−2r) + …, also unverändert. Der andere Anteil ist
4^r·[z^{k−2r}]g(u−2r, v−2r, …) mit n − 4r Blättern. Wegen n − 4r ≥ 3k + 3 − 4r ≥ 3(k−2r) + 3 ist er nach Induktion ≥ 0 (und 0 für k < 2r). ∎

**Warum das am Rand funktioniert.** Nimmt man wie bei Kirschen ein Blatt weg, fällt n − 1 am Rand aus dem Bereich. Hier fallen 4r Blätter und 2r Änderungen auf einmal weg, dafür wären nur 6r Blätter „erlaubt“. Man gewinnt also Platz, statt ihn zu verlieren. Der Preis: Für G muss man
mehr zeigen als für g, denn G ist g ohne den ersten, meist positiven Anteil. Das ist die Verschärfung, die sich vererbt.

**Welches r?** r = 1 macht am wenigsten Arbeit, ist aber oft zu grob: Schon bei einem der Paare mit fünf Blöcken ist die Behauptung nach vier Schritten mit r = 1 falsch. Mit r = 2 geht fast nichts verloren. Das Programm probiert r = 1, 2, 3 der Reihe nach, nach einer Faustregel erst ab r = 2.
Welches r es nimmt, ist für die Richtigkeit egal.

## 3. Ohne Variable

Alle t_i sind fest. P ist eine endliche Rechnung: [z^k] für k mit N ≥ 3k + 3.

## 4. Mit einer Variablen

Sei f(t) = X_t·f1 + Y_t·f0 mit Polynomen f0 = f(0), f1 = f(1). Für alle t ≥ 0 und k mit N + t ≥ 3k + 3:

- **k = 0:** f0(0) ≥ 0 und f1(0) ≥ 0 genügen.
- **t = 0 und t = 1:** endlich viele k.
- **t ≥ 2, N + t > 3k + 3:** [z^k]f(t) = [z^k]f(t−1) + 2[z^{k−1}]f(t−2). Beide Terme liegen im Bereich (n − 1 ≥ 3k + 3 und n − 2 ≥ 3(k−1) + 3). Induktion nach t.
- **t ≥ 2, N + t = 3k + 3:** Für k < k_0 einzeln rechnen (k_0 = N, notfalls größer). Für k ≥ k_0 ist mit [z^j]X_t = 2^j·C(t−1−j, j), [z^j]Y_t = 2^j·C(t−1−j, j−1) und t = 3k + 3 − N der Wert [z^k]f(t) ein positiver Faktor mal

      p(k) = Σ_{i<I} 2^{I−i}·Π_{q=1}^{i}(a+q) · [ f1_i·Π_{q=0}^{i−1}(k−q)·Π_{q=2i}^{2I}(b+q) + f0_i·Π_{q=0}^{i}(k−q)·Π_{q=2i+1}^{2I}(b+q) ],     a = 2k+2−N,  b = k+3−N.

  Dabei ist I größer als der Grad von f0 und f1. Der Faktor ist 2^{k−I}·a! / (k!·(b+2I)!), alle Fakultäten sind für k ≥ N definiert. p ist ein Polynom in k vom Grad höchstens 2I + 1. Sind p(k_0) > 0 und alle Vorwärtsdifferenzen Δ^i p(k_0) ≥ 0 für i ≤ 2I + 1, dann ist
  p(k_0+u) = Σ_i Δ^i p(k_0)·C(u, i) > 0 für alle u ≥ 0. Das sind endlich viele ganze Zahlen.

## 5. Welche Paare zu prüfen sind

Haben T' und S' eine gemeinsame Kirsche, sind diese zwei Blöcke zusammen ein Block, also hat man weniger Blöcke. Bis drei Blöcke ist S = T. Es bleiben die Paare auf m = 4, …, 8 Blättern ohne gemeinsame Kirsche, bis auf Umbenennen: 1, 2, 18, 146, 2.237.

| Blöcke | Paare | vom Programm bestätigt | Familien mit einer Variablen | Programm |
|---|---|---|---|---|
| 4 | 1 | 1 | 16 | exakt |
| 5 | 2 | 2 | 332 | exakt |
| 6 | 18 | 18 | 29.559 | exakt |
| 7 | 146 | 146 | 2.688.437 | exakt, dazu `merge_fast` |
| 8 | 2.237 | 2.237 | 559.249.996 | `merge_fast`, 14 Minuten auf 4 Kernen; vier einzelne Paare zusätzlich exakt |

Die beiden Programme zählen verschieden viele Familien, weil das exakte doppelte Fälle erkennt.

Daraus folgt Satz D, soweit Text und Programme stimmen. ∎ Der Status bleibt „behauptet“, solange ein Lean-Beweis fehlt.

**`merge_check.py`** (m = 4 bis 7) rechnet durchgehend mit ganzen Zahlen beliebiger Größe. Gleitkomma steuert nur die Wahl von r.
**`merge_fast.cpp`** (alle m, für m = 8 nötig) ist dieselbe Induktion. Die Polynome sind exakt (128 Bit, Überlauf wird geprüft). Nur der letzte Schritt aus Abschnitt 4 läuft mit Gleitkommazahlen: `weights.py` berechnet die Linearformen in f0, f1 exakt und rundet erst dann. Eine Zeile zählt nur als positiv, wenn sie das 10^−13-Fache
der Summe der Beträge übersteigt, bei höchstens 88 Summanden also weit mehr als der Rundungsfehler. Unklare Fälle zählen als „nicht bewiesen“. Die höchste Differenz ist exakt (2I+1)!·2^I·(f0(1) + f1(1)), das wird mit ganzen Zahlen geprüft.
Beide Programme stammen von mir und sind nach demselben Text geschrieben, das zweite ist also keine unabhängige Prüfung. Auch das Programm des Prüfers benutzt dieselbe Induktion. Ein Fehler in der Idee fiele dadurch nicht auf, die Idee hat er von Hand geprüft.
Unabhängig von ihr sind nur sein direktes Auszählen (acht Blöcke, k ≤ 4, je Fall eine Blockform) und Stichproben bis k = 60.

**Warum `merge_fast.cpp` doppelte Fälle auslassen darf** (Feld `lo`, Begründung aus dem Prüfurteil). Der Induktionsschritt verlangt P(g mit u = e) und P(g mit v = e) für alle e < 2r. Punkte mit u < 2r und v < 2r kämen dabei doppelt vor, und beim Festhalten einer Variablen
gilt das weiter für die übrigen. Das Programm merkt sich in `lo`, bis wohin eine Variable schon erledigt ist, und lässt Punkte mit t_i < lo_i weg. Diese Punkte sind Werte derselben Funktion und werden im früheren Zweig „t_i = e“ gezeigt. Dieser Zweig setzt nur Zweige voraus, die noch früher
kamen, also dreht sich nichts im Kreis. Nach einem Verschmelzen ist die Funktion neu, dort beginnt `lo` wieder bei 0. Das Programm des Prüfers lässt nichts weg und kommt zum selben Ergebnis.

## 6. Rechenproben

`selftest.py`: Δ stimmt an 60 zufälligen Paaren mit direktem Auszählen aller Merkmale überein (n ≤ 10), (2) ebenso an zufälligen Stellen. Negativkontrolle: Für n ≥ 3k + 2 (vier Blöcke) und n ≥ 3k + 1 (fünf Blöcke) ist die Aussage falsch, und das Programm beweist sie nicht.

```
cd verschmelzen
python3 selftest.py                                           # 3 s
python3 merge_check.py pairs_4.txt                            # sofort, ebenso ../sieben-bloecke/pairs_5.txt
python3 merge_check.py ../sieben-bloecke/pairs_6.txt          # 5 s
python3 merge_check.py ../sieben-bloecke/pairs_7.txt 0 4      # erster von vier Teilen, dazu 1 4, 2 4, 3 4
./run_8.sh                                                    # acht Blöcke, 4 Kerne
```
Nötig sind Python 3 und für die Baumliste numpy, für acht Blöcke zusätzlich g++. Ausgaben in `ergebnisse/`.

## 7. Was zur ganzen Vermutung fehlt

1. **Die Zahl der Blöcke bleibt beschränkt.** Verschmelzen lassen sich nur gemeinsame Blöcke mit mindestens zwei Blättern. Haben T und S keine, gibt es nichts zu verschmelzen, und P ist die Vermutung selbst.
2. **Der Aufwand wächst schnell.** Von sieben auf acht Blöcke stieg die Zahl der Familien etwa auf das Hundertfache. Mehr Blöcke bringen die ganze Vermutung nicht näher.
3. **Was dafür spricht, dass es nicht an der Methode liegt:** Ob die Behauptung nach allen Verschmelzungen für große k noch stimmt, hing bei sechs Blöcken (alle 18 Paare) und sieben Blöcken (die ersten 12) nur von der Folge der r ab, nicht vom Baumpaar (`pattern.py`, bei k = 120). Der Spielraum scheint also kaum vom Baumpaar
   abzuhängen. Das ist nur gerechnet.
4. Eine Aussage, die für beliebige Bäume gelten könnte und die Vermutung auf weniger Baumpaare zurückführen würde, steht in `../versuche/kirschen-induktion.md` (W). Übrig blieben die Paare, deren Blockbäume keinen gemeinsamen Schnitt haben, darunter die Nachbarbäume. W ist nur gerechnet. Sieben andere Kandidaten sind dort widerlegt.

**Für Lean** ist dieser Weg vermutlich günstiger als die Integralmethode: ein kurzes Lemma, eine Induktion und Listen ganzer Zahlen. Für acht Blöcke wären die Listen aber sehr groß.

## 8. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 2: Sind bei „u < 2r oder v < 2r“ wirklich alle Fälle abgedeckt, und stimmt N + 4r?
2. Abschnitt 4: der Faktor vor p(k), der Grad von p, und dass k ab max(1, (N−1)/3) bis k_0 lückenlos geprüft wird.
3. `merge_check.py`: Entspricht `merge` genau G, und werden in `claim` alle Teilbehauptungen verlangt?
4. `merge_fast.cpp`: Das Programm lässt Teilbehauptungen weg, die schon in einem anderen Zweig bewiesen wurden (Feld `lo`). Ist das richtig?
5. `pairs.py` für m = 8: Fehlt kein Paar?
