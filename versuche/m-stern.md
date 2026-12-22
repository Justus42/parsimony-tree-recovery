# Vermutung M\* ist falsch, M bleibt offen

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6 (Auftrag: M\* aus `rand-3k3.md` beweisen oder widerlegen).
Bezeichnungen: t = l(x,T), s = l(x,S), W = s − t, E = Mittel über alle 2^n Merkmale, H aus Lemma H (`sieben-bloecke/BEWEIS.md`, 4). **Überschuss** = H'(1)/H(1) − (n − 5)/3.
M sagt: Der Überschuss ist ≥ 0. M\* sagt: Ab n = 8 haben für jedes n Nachbarbäume mit Größen (2, 2, 2, n − 6) den kleinsten.

| Aussage | Status |
|---|---|
| M\* | **widerlegt durch Rechnung**, n = 16, exakt mit zwei Verfahren. Beide Programme sind von derselben Sitzung, das Zählen durch eine zweite Sitzung steht aus |
| M\* für n = 8 bis 11 | alle Baumpaare ausgezählt, stimmt dort (gerechnet) |
| M | vermutet. Alle Paare mit 5 bis 11 Blättern ausgezählt, kein Gegenbeispiel (gerechnet) |
| Satz R unten (M bis auf eine Konstante, falls κ < ∞) | behauptet, bedingt, nicht gegengelesen |

Für die Hauptvermutung ist das **kein** Gegenbeispiel: T gewinnt bei allen hier am Rand gerechneten Paaren.

## 1. Das Gegenbeispiel

c steht für eine Kirsche aus zwei Blättern, also c_1 = (0,1), c_2 = (2,3), c_3 = (4,5), c_4 = (10,11), c_5 = (12,13), c_6 = (14,15). T und S sind Raupen mit den einzelnen Blättern 6, 7, 8, 9 in der Mitte:

    T = (((((c_1,c_2),c_3),6),7),8),9) — ((c_4,c_5),c_6)
    S = (((((c_1,c_3),c_2),6),7),8),9) — ((c_4,c_6),c_5)

An beiden Enden ist je ein Nachbarschritt gemacht. H = 4z + 64z² + 336z³ + 638z⁴ + 320z⁵, Überschuss **149/681 = 0,21880**. Das Kleinste bei Nachbarbäumen mit 16 Blättern ist **224/1023 = 0,21896**.
Verfahren 1 zählt alle 2^16 Merkmale mit Sankoffs Algorithmus. Verfahren 2 rechnet mit Paaren von Nachrichten von den Blättern zur Wurzel. Ob es schon bei n = 12 bis 15 ein Beispiel gibt, ist nicht vollständig geprüft.

**Warum es fällt.** Zwei Nachbarschritte an verschiedenen Enden sind nicht unabhängig. Sie beeinflussen sich schwach, und je nach Abstand hat der Einfluss das falsche Vorzeichen. Die Suche in `rand-3k3.md` ging bis 9 Blöcke, dieses Beispiel hat 10.

**Viele Enden machen es schlimmer.** Balancierter Baum, an jedem Ende derselbe Schritt, immer wieder verdoppelt:

| Schritt an jedem Ende | n = 96 bzw. 128 | 768 bzw. 1024 | etwa 10⁶ |
|---|---|---|---|
| ((c,c'),c'') → ((c,c''),c') | 0,2350 | 0,2204 | 0,2107 |
| (c,(c',(c'',c'''))) → (c,((c',c''),c''')) | 0,2203 | 0,2092 | 0,2013 |

Bei Nachbarbäumen geht der kleinste Wert gegen 2/9 = 0,2222. Die Grenze 2/9 aus dem Plan in `rand-3k3.md` gilt also nicht. Eine Strahlsuche über Verknüpfungen kleiner Umbauten (`m_beam.cpp`) fand nichts unter 0,2013. Das ist kein Beleg, dass es nicht tiefer geht.

**Folge am Rand n = 3k + 3.** Wie knapp T gewinnt, misst h_k/h_{k−1} − 1 (exakt gerechnet, mal n):

| n, k | Nachbarbaum (2,2,2,n−6) | balanciert, erste Zeile oben |
|---|---|---|
| 192, 63 | 3,097 | 3,197 |
| 384, 127 | 3,048 | 3,078 |
| 768, 255 | 3,024 | **2,997** |

**Für große k ist dieser Nachbarbaum relativ gesehen also nicht mehr der knappste Fall.** Das passt zur Näherung h_k/h_{k−1} − 1 ≈ 27·Überschuss/(2n) (nur skizziert).

**Vorschlag statt M\*** (vermutet): Für n ≥ 9 ist der Überschuss mindestens 2/15, mit Gleichheit nur bei n = 10. Für den Plan für große k genügt jede feste positive Schranke.

## 2. Zwei Formeln, die bleiben

Ab hier ist T an einem beliebigen Kantenpunkt gewurzelt. Nachrichten a, b, ∗ schreibe als u = 1, −1, 0. An einem inneren Knoten v mit ankommenden Nachrichten v_1, v_2 ist der Kostenbeitrag 1, wenn u_{v_1}u_{v_2} = −1 ist.

**(1)** 3t = n − |u_Wurzel| − Σ_v u_{v_1}u_{v_2}.
*Beweis.* Ist |u| = 1 oder 0 für „Nachricht ist a/b oder ∗“, gilt an jedem Knoten |u_v| + 3·Kosten = |u_{v_1}| + |u_{v_2}| − u_{v_1}u_{v_2} (vier Fälle nachsehen). Aufsummieren, jedes Blatt hat |u| = 1. ∎
Damit ist E t = n/3 − (2/9)(1 − (−1/2)^n), denn die beiden Seiten eines Knotens sind unabhängig und E u = 0.

**(2)** Mit τ = t − E t und σ = s − E s ist

    Überschuss = 17/18 + (2/9)·(−1/2)^n + E[τ²(τ − σ)] / E[W²].

*Beweis.* H'(1) − H(1)(n − 5)/3 = (1/6)·Σ (t − s)·t(3t − 2n + 7) (`rand-3k3.md`). Setze t = E t + τ ein: t(3t − 2n + 7) = 3τ² + cτ + const mit c = 6·E t − 2n + 7 = 17/3 + (4/3)(−1/2)^n. Es ist E(t − s) = 0, E[(τ − σ)τ] = ½E W² und H(1) = ½ΣW². ∎

Beide sind an 60 zufälligen Paaren exakt nachgerechnet. (2) sagt, worum es geht: E t liegt schon richtig, nämlich bei n/3. Offen ist nur, ob E[τ²(τ − σ)] durch E W² beschränkt ist, und mit welcher Zahl.

## 3. M bis auf eine Konstante: auf eine Abschätzung zurückgeführt

Sei κ = sup |E[τ²·(l(x,S') − l(x,S''))]| über alle n, alle T und alle S', S'', die **einen** TBR-Schritt (zerschneiden und neu verbinden) auseinanderliegen.

> **Satz R.** Ist κ endlich, dann gibt es eine feste Zahl C mit H'(1)/H(1) ≥ n/3 − C für alle n und alle T ≠ S.

*Beweis.* Benutzt werden Lemma 2 (iii) und Lemma 6 aus `stichproben/BEWEIS.md` (dort behauptet, auf Papier geprüft). b = b(S) ist die Zahl der nicht regulären Blöcke, der TBR-Abstand ist höchstens 2b. Es gibt p ≥ c₁b disjunkte Prüfstellen mit je höchstens G Blöcken.
(a) *E W² ≥ c₁b/4^{G+1}.* Unter gleichverteilten Merkmalen sind die Nachrichten der Blöcke unabhängig, a und b haben je Wahrscheinlichkeit ≥ 1/4. Also ist jede Prüfstelle mit Wahrscheinlichkeit ≥ 4^{−G} eingestellt (Nachbarn wie verlangt, eigener Block a oder b).
Auf einer Bahn der Umfärbungen aller eingestellten Stellen ist W eine Konstante plus eine Summe unabhängiger fairer Münzen mit ganzzahligen Gewichten ≠ 0 (den Zahlen σ_l − τ_l dort). Die Varianz ist mindestens ein Viertel ihrer Anzahl. Mitteln gibt (a).
(b) W ist die Summe der Unterschiede entlang eines TBR-Wegs von T nach S mit höchstens 2b Schritten, also |E[τ²(τ − σ)]| ≤ 2bκ ≤ (2κ·4^{G+1}/c₁)·E W². Mit (2) folgt die Behauptung. ∎

- **Offen ist κ < ∞.** Gezielte Suche (Bergsteigen, `tbr_step.cpp`) fand für n = 6, 8, 10, 12, 14 höchstens 0,135, 0,133, 0,145, 0,154, 0,163, für ungerade n weniger. Das wächst langsam. Ob es beschränkt bleibt, sieht man daran nicht.
- *Warum κ < ∞ plausibel ist.* Ein TBR-Schritt ändert die Kosten nur an einer Verbindungskante, also durch Produkte u·u' zweier Wurzelnachrichten auf disjunkten Blattmengen. Der Einfluss eines Blatts auf eine Wurzelnachricht fällt je Knoten etwa um den Faktor 2/3, und 2·(2/3)² = 8/9 < 1.
  Das reicht für den Teil der Fourier-Zerlegung mit Blattpaaren (Skizze). Für Mengen mit vier und mehr Blättern fehlt eine Summation, die für zwei verschiedene Bäume T und S zugleich trägt.
- *Was es brächte.* C wäre riesig, M folgt daraus nicht, und die Hauptvermutung auch nicht. Selbst wenn H log-konkav ist (vermutet, `rand-3k3.md`), kann das Maximum von H noch in der Größenordnung √n vom Schwerpunkt entfernt liegen.
  Es fehlt weiter die gleichmäßige Grenzwertaussage aus `rand-3k3.md`, Punkt 3. Satz R ersetzt nur den anderen Baustein, und den auch nur in schwacher Form.

## 4. Gescheiterte Wege für M selbst

1. **Cauchy-Schwarz in der Fourier-Zerlegung.** M ist Σ_A w_A·t̂_A(t̂_A − ŝ_A) ≥ 0. Für ein Paar A = {i, j} ist w_A = 1 − Σ δ_C über die Teilbäume C, die am Weg von i nach j hängen, mit δ = 1/3, 0, 1/5 für |C| = 1, 2, 3 und fast 1/9 für große C. Für Wege mit mehr als etwa neun Teilbäumen wird w_A
   negativ. Weil w_A nicht konstant ist, genügt Σt̂² = Σŝ² nicht.
2. **Entropie.** Unter der Dichte W²/E W² liegt E τ höchstens in der Größenordnung √n·√(Entropie) unter 0. Das gibt nur n/3 − C√n (bis auf Logarithmen), schon bei einem einzigen Nachbarschritt.
3. **Induktion über eine gemeinsame Kirsche.** H_n = H_{n−1} + 2zH_{n−2}. Der erste Teil verliert 1/3 an Überschuss, der zweite gewinnt 1/3. Man müsste zusätzlich H_{n−1}(1) gegen 2H_{n−2}(1) kontrollieren, das ist eine zweite unbekannte Größe.
4. **„Nachbarbäume sind der Extremfall, der Rest folgt durch Vergleich.“** Fällt mit M\*. Ein Beweis von M muss Paare mit sehr vielen schwach gekoppelten Umbauten mit abdecken.

## 5. Wiederholen

```
cd lemma-h
python3 mstar.py                       # Abschnitt 1 und 2, etwa 10 s; mit "big" noch n = 1536
g++ -O3 -march=native -fopenmp -o /tmp/ex m_exhaustive.cpp && /tmp/ex 10     # alle Paare; n = 11 etwa 100 s auf 4 Kernen
g++ -O3 -march=native -fopenmp -o /tmp/beam m_beam.cpp && /tmp/beam 4 300 14 # Suche, etwa 10 s
g++ -O3 -march=native -o /tmp/tbr tbr_step.cpp && /tmp/tbr 12 18 1           # Suche nach großem kappa: n, Sekunden, Startwert
```
Ausgaben in `lemma-h/ergebnisse/`: `mstar.txt`, `m_exhaustive.txt`, `m_beam.txt`, `tbr_step.txt`.
