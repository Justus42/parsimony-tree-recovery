# Ist κ endlich? Rechnung sagt ja, Beweis fehlt, und für M reicht κ nie

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6 (Folgeauftrag zu `m-stern.md`, Abschnitt 3). **Hier ist nichts Neues bewiesen.**
Bezeichnungen wie dort: τ = l(x,T) − E l(x,T), W = l(x,S) − l(x,T), κ = sup |E[τ²(l(x,S') − l(x,S''))]| über alle T und alle S', S'', die einen TBR-Schritt auseinanderliegen.

| Frage | Antwort | Status |
|---|---|---|
| Wächst κ mit n unbeschränkt? | In den Suchen nicht. Alle vier Teile erreichen einen Höchstwert | gerechnet, Vermutung: κ < ∞ |
| κ ≥ ? | 325055/2097152 = 0,1550 bei n = 12 | exakt gerechnet (`kappa.py`); die Suche in `m-stern.md` fand 0,163 bei n = 14 |
| Folgt aus κ < ∞ ein fester positiver Abstand in M? | **Nein, auch nicht mit den bestmöglichen Konstanten** | siehe Abschnitt 2, kurzes Argument mit exakten Zahlen, nicht gegengelesen |

**Empfehlung:** κ nicht weiter verfolgen. Selbst ein Beweis gäbe nur „Schwerpunkt ≥ n/3 − C“ mit C mindestens 8, nicht M.

## 1. Rechnung: der Anstieg hört auf

S' und S'' entstehen aus denselben zwei Teilen durch je eine Verbindung. Sind u₁, u₂ ∈ {1, −1, 0} die Nachrichten der zwei Teile an der Verbindung, kostet sie (u₁²u₂² − u₁u₂)/2. Also ist κ höchstens die halbe Summe der Spannweiten von

    o = E[τ²·u₁u₂]      und      e = Cov(τ², u₁²u₂²).

Beide hängen nur von T und zwei gewurzelten Bäumen R₁, R₂ auf disjunkten Blattmengen ab. κ ist genau dann endlich, wenn o und e beschränkt sind (für „nur dann“ wähle eine feste Vergleichsverbindung, das ist hier nicht ausgeführt).
Die Suche `kappa_beam.cpp` baut T, R₁, R₂ gemeinsam auf, durch Verdoppeln, Umordnen und Verlängern von Ketten. Größter gefundener Wert je Größenklasse (Klasse n = Blattzahl von n bis unter 2n):

| Klasse | 32 | 128 | 512 | 2048 | 32768 | 524288 |
|---|---|---|---|---|---|---|
| o | 0,232 | 0,279 | 0,309 | 0,319 | 0,316 | 0,310 |
| −o | 0,080 | 0,079 | 0,078 | 0,077 | 0,077 | 0,078 |
| e | 0,128 | 0,128 | 0,127 | 0,126 | 0,126 | 0,113 |
| −e | 0,101 | 0,100 | 0,075 | 0,057 | 0,050 | 0,038 |

- Der langsame Anstieg aus `m-stern.md` ist echt, hört aber auf, bei o erst bei einigen tausend Blättern. Der Rückgang danach liegt auch daran, dass die Suche dort nur noch wenige Schritte hatte. Weil man kleine gute Beispiele vermutlich fast ohne Verlust in große einbauen kann, ist „bleibt stehen“ die richtige Lesart, nicht „fällt“.
- In dieser Familie bliebe κ unter etwa 0,35 (halbe Summe der Spannweiten).
- **Grenze der Suche:** Sie sieht nur Baumtripel, die sich gemeinsam aufbauen lassen. Freies Bergsteigen (`kappa_climb.cpp`) stimmt für n = 4 und 6 mit ihr überein, findet ab n = 7 aber oft deutlich mehr:

  | Teil | n | frei | gemeinsam aufgebaut |
  |---|---|---|---|
  | o | 7 | 0,190 | 0,152 |
  | o | 11 | 0,199 | 0,163 |
  | −o | 12 | 0,097 | 0,080 |
  | e | 12 | 0,162 | 0,141 |

  Das wahre κ kann also größer sein als in dieser Familie, und eine Familie außerhalb, die unbeschränkt wächst, ist nicht ausgeschlossen. Die Rechnung ist ein Hinweis, kein Beleg.
- *Kontrolle:* Ein Beispiel mit n = 6 (o = 0,16797) ist mit direktem Auszählen bestätigt.

## 2. Warum κ für M nicht genügt

Der Weg aus Satz R braucht zwei Zahlen: |E[τ²W]| ≤ κ·d und E W² ≥ c·d, d = TBR-Abstand von T und S. Zusammen folgt |E[τ²W]| ≤ (κ/c)·E W². Für M braucht man nach Formel (2) in `m-stern.md` den Faktor 17/18 (bis auf 2^{−n}), für einen festen Abstand weniger.

**(a) Mit den besten Konstanten fehlt ein Faktor 8.** Nachbarbäume mit Größen (2, 2, 2, 4), n = 10, haben d = 1 und E W² = 4·X_4(1)/2^10 = 5/256 = 0,0195. Also ist c ≤ 5/256, und nach der Tabelle oben ist κ ≥ 0,1549. Damit ist κ/c ≥ 7,9 statt 17/18 = 0,944.
Auch ein vollständiger Beweis mit scharfen Zahlen gäbe auf diesem Weg nur H'(1)/H(1) ≥ n/3 − C mit C ≥ 7,9 − 17/18 + 5/3, also C > 8. Beschränkt man sich auf große n, ändert sich wenig: Dort ist E W² ungefähr 1/48 = 0,0208, und in der Suche fällt κ nicht. ∎

**(b) Schritt für Schritt geht es auch nicht.** Naheliegend wäre, jeden Schritt an seiner eigenen Größe zu messen: |E[τ²D]| ≤ q·E[D²] mit D = l(x,S') − l(x,S'') und q ≤ 17/18. Das ist falsch, exakt gerechnet:

| n | E[τ²D] (Betrag) | E[D²] | Quotient |
|---|---|---|---|
| 8 | 71/4096 | 1/64 | 1,11 |
| 10 | 3841/131072 | 5/256 | 1,50 |
| 12 | 72481/2097152 | 21/1024 | 1,69 |

Der Quotient wächst in diesem Bereich noch. Ein einzelner Schritt zwischen zwei falschen Bäumen kann also „in die falsche Richtung“ gehen. Für den Vergleich mit T selbst ist der Quotient nach M höchstens 17/18 (vermutet). **M lässt sich also nicht dadurch beweisen, dass man beliebige Schritte einzeln mit Beträgen abschätzt.**

**Was für einen festen Abstand fehlt:** eine Ungleichung E[τ²W] ≤ (17/18 − δ)·E[W²] direkt für das ganze Paar. Sie muss benutzen, dass τ zu einem der beiden verglichenen Bäume gehört.

## 3. Der Beweisversuch für κ < ∞ und wo er hängt

*Plan.* Für eine Nachricht gilt u = u'(1 − m''/2) + u''(1 − m'/2) mit m = u². Bis zu den Blättern aufgelöst: u₁ = Σ_i x_i·A_i, A_i das Produkt der (1 − m_C/2) über die Teilbäume C am Weg von i zur Wurzel. Dann ist o eine Summe über Blattpaare (i, j) von A_iB_j mal gemischten Differenzen von τ².

- *Der Teil mit reinen Blattpaaren ist harmlos (Skizze).* Dort stehen Mittelwerte, je Knoten Faktor 2/3, und 2·(2/3)² = 8/9 < 1 gibt eine geometrische Reihe.
- *Hindernis 1: Cauchy-Schwarz liegt genau auf der Kante.* Im quadratischen Mittel ist der Faktor je Knoten nicht 4/9, sondern E(1 − m/2)² = 1/2, und 2·1/2 = 1. Jede Abschätzung, die A_i und τ durch Normen trennt, verliert damit mindestens einen Faktor in der Größenordnung der Baumtiefe. T und S können gemeinsame Teilbäume haben, dann hängen die Faktoren wirklich so stark zusammen.
- *Hindernis 2: beliebige Funktionen genügen nicht.* Ersetzt man u₁, u₂ durch beliebige Funktionen der Norm 1 auf den beiden Blattmengen, ist die Aussage falsch: Mit f₁ ∼ u₁·E[τ | erste Blattmenge] wird E[τ²f₁u₂] von der Ordnung √n, sobald E[τu₁u₂] nicht verschwindet. Man muss also die Baumform von S benutzen, gleichzeitig mit der von T.
- *Hindernis 3: die Rekursion schließt sich nicht.* Löst man u₁ um einen Knoten auf, entstehen Produkte aus drei Nachrichten, dann aus vier und so weiter. In der Fourier-Zerlegung wächst die typische Blattzahl je Ebene um den Faktor 4/3. Man bräuchte eine Schranke für alle Produkte zugleich.

Punkt 2 und die Faktoren in Punkt 1 und 3 sind nur skizziert (große Teilbäume, E m = 2/3).

## 4. Wiederholen

```
cd lemma-h
python3 kappa.py                                                             # exakte Zahlen aus Abschnitt 2, 1 s
g++ -O3 -march=native -fopenmp -o /tmp/kb kappa_beam.cpp
/tmp/kb 25 20 7 7 5 0 /tmp/o.txt                                             # o; statt der zweiten 7: 5 für -o, 8 für e, 6 für -e; je bis 10 min auf einem Kern
g++ -O3 -march=native -o /tmp/kc kappa_climb.cpp && /tmp/kc 12 40 1 1        # n, Sekunden, Startwert, Art
```
Ausgaben in `lemma-h/ergebnisse/`: `kappa.txt`, `kappa_beam.txt`, `kappa_climb.txt`.
