# Baumpaare ohne gemeinsamen Schnitt am Rand n = 3k + 3

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **Kein Beweis der Aussage.** Hier stehen eine Korrektur am Plan, eine kleine Formel (behauptet, ungeprüft), Messungen und der Grund, warum der direkte Weg nicht reicht.
Kein Mathematiker hat geprüft. Suchergebnisse sind Hinweise, kein Beleg.

**Bezeichnungen.** t = l(x,T), s = l(x,S), E = Σ_{t=k}(s − k), T gewinnt genau bei E > 0. |A_k| = Zahl der Merkmale mit t = k. X = H'(1)/H(1) − (n−5)/3 („Überschuss“, H aus Lemma H).
*Schnitt* = Kante mit mindestens zwei Blättern auf jeder Seite. *Gemeinsam* = dieselbe Blattaufteilung in T und S.

- **Klasse A:** T und S haben keinen gemeinsamen Schnitt.
- **Klasse B:** T ≠ S, und bei jedem gemeinsamen Schnitt sind T und S auf mindestens einer Seite gleich. A ist ein Teil von B.

## 1. Korrektur: Aussage W führt auf Klasse B, nicht auf Klasse A

W (`../versuche/kirschen-induktion.md`) verlangt an der gemeinsamen Kante T₁ ≠ S₁ **und** T₂ ≠ S₂. Sie ersetzt (S₁∘S₂) durch (T₁∘S₂) und (S₁∘T₂). In T₁∘S₂ gegen T₁∘T₂ ist die Kante weiter gemeinsam, eine Seite ist jetzt gleich, und W greift dort nicht mehr.
Wiederholt man das, bis W nirgends mehr greift, bleibt genau Klasse B. In Blöcken gesagt: Die gemeinsamen Teilbäume dürfen beliebig groß sein, nur ihre Blockbäume haben keinen gemeinsamen Schnitt.

**Folge:** W und die Vermutung für Klasse A geben zusammen **nicht** die ganze Vermutung. Es fehlen die Paare in B mit Blöcken aus zwei und mehr Blättern. Dazu gehören schon die Nachbarbäume mit Größen (2, 2, 2, n − 6), die insgesamt am knappsten sind. (Die sind einzeln erledigt, `../umhaengen/BEWEIS.md`. Offen sind in B
Paare mit mehr als acht Blöcken und mehr als einem Umhängen.)

## 2. Paare ohne gemeinsamen Schnitt unterscheiden sich nicht unbedingt überall

**Beispiel „fernes Blatt“.** T ist die Raupe 0, 1, 2, …, n−1, S die Raupe 1, 2, …, n−1, 0. Ein einziges Blatt wandert von einem Ende ans andere. Kein Schnitt bleibt gemeinsam, aber die Kette dazwischen ist unverändert. S ist **ein** Umhängen von T entfernt.

> **Formel (behauptet).** Für dieses Paar und n = 3k + 3 ist E = 2^k·(C(2k+2, k) − C(2k+2, k−1)) = |A_k|/(k+2).

*Beweis.* `../umhaengen/BEWEIS.md`, Abschnitt 2, gibt Δ = X_B·Φ(d) mit B = 1, d = (1, …, 1), A = n − 1. Dort ist Π(d) = 1, und γ ist 0 (A gerade) oder z^{n/2} (A ungerade), steht also erst über k. Es bleibt für 1 ≤ k
[z^k](X_n − 2zX_{n−1}) = 2^k·(C(n−1−k, k) − C(n−1−k, k−1)), und n − 1 − k = 2k + 2. Weiter ist C(2k+2, k) − C(2k+2, k−1) = C(2k+2, k)·3/(k+3) und |A_k| = 2^k(C(2k+2, k) + C(2k+3, k)) = 2^k·C(2k+2, k)·(1 + (2k+3)/(k+3)) = 2^k·C(2k+2, k)·3(k+2)/(k+3). ∎

(Direkt ausgezählt für k = 1 bis 5, der Quotient für k < 400.) In der Suche bis n = 18 ist das ferne Blatt das **knappste Paar in Klasse A**, siehe Tabelle.

> **Vermutung A′.** Für n = 3k + 3 und Paare ohne gemeinsamen Schnitt ist E ≥ |A_k|/(k+2).

**Nachtrag vom 23.12.2026: A′ ist widerlegt durch Rechnung.** Bei n = 21, k = 6 gibt es ein Paar ohne gemeinsamen Schnitt mit E = 63.712, aber |A_k|/(k+2) = 64.064. Das Beispiel steht in `../ecken-summe/BERICHT.md`, Abschnitt 5, zwei Sitzungen haben es mit eigenen Programmen gezählt.
T gewinnt auch dort, für Fischers Vermutung ist es **kein** Gegenbeispiel. Bis n = 18 bleibt das ferne Blatt das knappste gefundene Paar.

## 3. Messungen

Kleinster Vorsprung am Rand (Abkühlen, T und S beide frei, `search.cpp`):

| n, k | Klasse A: kleinstes E | E/\|A_k\| | Klasse B: kleinstes E | E/\|A_k\| |
|---|---|---|---|---|
| 9, 2 | 36 | 1/4 | 2 | 0,014 |
| 12, 3 | 224 | 1/5 | 8 | 0,007 |
| 15, 4 | 1.440 | 1/6 | 40 | 0,005 |
| 18, 5 | 9.504 (Start beim fernen Blatt) | 1/7 | 224 | 0,003 |

In Klasse A ist der Vorsprung also 18- bis 42-mal so groß wie beim knappsten Nachbarbaum (nach beiden Formeln ist der Faktor 24(4k²−1)/((k+2)(k+3)), er geht gegen 96). Relativ zu |A_k| sinkt er ebenfalls wie 1/k. In Klasse B bleibt der Nachbarbaum der knappste Fall. Bei n = 18 fand die freie Suche ohne diesen Startpunkt nur 9.648, sie ist dort also nicht vollständig.

Kleinster Überschuss X in Klasse A:

| n | 9 | 10 | 12 | 13 | 15 | 16 | 18 | 21 |
|---|---|---|---|---|---|---|---|---|
| X | 0,790 | 0,664 | 0,657 | 0,676 | 0,657 | 0,645 | 0,642 | 0,665 (dünn) |

- **X wächst nicht mit n**, liegt aber etwa beim Dreifachen des Werts für alle Paare (rund 0,2). Bei Raupen mit n = 31, die sich in S überall örtlich unterscheiden, fand `caterpillar.cpp` nichts unter 0,87.
- **Relativ zu h_{k−1}:** E/h_{k−1} ist bei den Paaren mit kleinstem X etwa 3/k (n = 12, 15, 18, 21), beim Nachbarbaum 1/(k−1). Auch das fällt wie 1/k, nur der Faktor davor ist rund dreimal so groß.
- **Einen Schritt weiter hält es noch:** Bei n = 3k + 2 gewinnt T in Klasse A bei k = 2, 3, 4 in jedem gerechneten Paar (kleinstes E/|A_k| 0,18, 0,12, 0,09). Bei n = 3k + 1 verliert T manchmal (E = −4 bei (10, 3), −32 bei (13, 4)). Klasse A hat am Rand also ein Blatt Luft, mehr nicht.
- **Zufällige Paare** in Klasse A: E/|A_k| im Mittel 0,50, 0,56, 0,61, 0,63 für n = 9, 12, 15, 18. Wäre s von t unabhängig, käme 7/9 heraus, denn E s = n/3 − 2/9 (bis auf einen winzigen Rest) und k = n/3 − 1.

## 4. Warum viele Unterschiede allein nicht reichen

Der Grund aus `../grosse-k-aus-m/BEWEIS.md`, Abschnitt 8, greift auch hier, in zwei Teilen.

1. **Wenige Unterschiede kommen in Klasse A vor.** Beim fernen Blatt ist die Zahl b der nicht regulären Blöcke beschränkt, obwohl kein Schnitt gemeinsam ist. „Kein gemeinsamer Schnitt“ erzwingt also keine große Zahl getrennter Prüfstellen, und der Vorsprung ist nur von der Größe |A_k|/k.
2. **Auch bei vielen Unterschieden ist der Vorsprung nur eine feste Zahl je Merkmal, bei Kosten von der Größe n/3.** Im Mittel über A_k(T) ist n − 3t = 3, und T gewinnt genau dann, wenn das Mittel von n − 3s unter 3 liegt. Nach Formel (1) in `../versuche/m-stern.md` ist

       n − 3s = |u_Wurzel| + Σ_v u_{v1}·u_{v2}   (Summe über die inneren Knoten von S, u = 1, −1, 0 für Nachricht a, b, ∗).

   Das sind etwa n Knoten, deren Mittelwerte je von der Größe 1/n sind, und die Summe muss gegen 3 verglichen werden. Der lineare Anteil (Kovarianz von s und t) lässt sich mit Cauchy-Schwarz beschränken. Der quadratische, E[(s − E s)(t − E t)²]/n, nicht: Cauchy-Schwarz gibt dafür nur √n statt einer Konstante. Das ist dieselbe
   fehlende Summation wie bei κ in `../versuche/m-stern.md`, Abschnitt 3. Prüfstellen zeigen, dass sich t und s oft unterscheiden, aber nicht, dass s auf A_k(T) im Mittel nach oben abweicht.

**Was an Klasse A leichter ist.** Bei Paaren mit b ≥ βn genügte statt einer Genauigkeit von 1/n je Merkmal eine feste Genauigkeit. Man bräuchte für solche Paare nur: Der quadratische Anteil ist höchstens eine passende feste Zahl. Dafür habe ich keinen Beweis und keine Konstante.

## 5. Kirschen-Schritt in Klasse A

*Regel:* Zu jedem S gibt es eine Kirsche {i, j} von T, so dass E nicht steigt, wenn man in S das eine Blatt neben das andere hängt. Mit größeren Blöcken fällt sie (`../versuche/rand-3k3.md`, Gefallen, Punkt 4). In Klasse A fand die Suche kein Gegenbeispiel, aber der kleinste gefundene Gewinn (geteilt durch |A_k|)
schrumpft schnell: 0,028, 0,0018, 0,0009, 0,0002 bei n = 9, 12, 15, 18. **Ich rechne damit, dass sie bei größerem n fällt.** Auch sonst trüge sie keine Induktion: Nach einem Schritt ist {i, j} gemeinsam, und man ist in Klasse B.

## 6. Vorschlag

1. Den Plan mit W auf Klasse B umstellen. Klasse A allein ist nicht das richtige Ziel.
2. Am ehesten lohnt ein Schritt innerhalb von B, der gemeinsame Blöcke verkleinert. Das Verschmelzen aus `../verschmelzen/BEWEIS.md` tut das, wenn zwei Blöcke genug Blätter haben, die Verschärfung G dort ist aber für beliebig viele Blöcke nicht bewiesen.

## 7. Wiederholen

```
cd ohne-gemeinsamen-schnitt
python3 check.py    # 2 s: Formel, drei knappe Paare, Zufallspaare; eigener Code, Sankoff über alle 2^n Merkmale
./run.sh            # etwa 10 min auf 4 Kernen: alle Suchen, braucht g++ mit OpenMP
```
Ausgaben in `ergebnisse/`. Die Suchen hängen von der Laufzeit ab, ein neuer Lauf kann leicht andere Werte geben. Beide Programme sind von derselben Sitzung. Der Wert 0,0002 in Abschnitt 5 stammt aus einem längeren Einzellauf (`search 18 5 105 rule 2 A`).
