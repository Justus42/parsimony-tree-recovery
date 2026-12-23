# Ideenrunde, Thema 2: eine größere Klasse, die beim Abschneiden erhalten bleibt

Status: Ideensammlung, höchstens **vermutet**.

## Teil 1. Eigene Ideen, geschrieben vor dem Öffnen von STATUS.md, versuche/ und anderen Berichten

Gelesen war nur Abschnitt 5 der Lageanalyse (und die Threadliste im Projektgedächtnis). Dieser Teil bleibt unverändert.

**Sprache.** Ein Blatt ist 0, 1 oder ein **Loch** `*` (Blatt fehlt, Zustand {0,1}). Die Fitch-Regel ist dann eine kommutative,
nicht assoziative Algebra mit Einselement `*`: e₀e₀ = e₀, e₁e₁ = e₁, e₀e₁ = z·`*`. Mit s = e₀+e₁, d = e₀−e₁:
s² = s+2z, sd = d, d² = s−2z. Bäume sind Klammerungen. Der Faktor 1+2z aus J★ ist (s·s)·d = (1+2z)d.

### I1. Mehrfache Differenzen (Löcher an mehreren Kirschen zugleich)
- Kern: J★ ist „Kirsche minus (1+2z) mal Doppelloch“. Diesen Operator D_c auf mehrere disjunkte Kirschen c von T zugleich anwenden
  und D_c₁ … D_c_m Δ(T,S) ≥ 0 für jedes m fordern (wie bei vollständig monotonen Folgen).
- Umgeht das Hindernis: Das ist gerade die gesuchte Aussage über (A)+(B). Die Aussage der Ordnung m folgt aus der
  Ordnung m+1 und kleineren Bäumen. Die Klasse ist also abgeschlossen, und nur die höchste Ordnung bleibt zu zeigen.
- Test: zweite Differenz für alle Paare kleiner n und alle zwei Kirschen von T.

### I2. Abstrakte Parsimonie-Systeme (S ist kein Baum mehr)
- Kern: S durch eine Funktion G auf {0,1,`*`}ⁿ ersetzen, die nur örtliche Regeln erfüllt: Farbtausch, G(`*`) = min(G(0),G(1)),
  |G(0)−G(1)| ≤ 1, richtiger Mittelwert auf jeder Teilmenge der Blätter, dazu Submodularität. Frage: Ist
  Σ_{l(x,T)=k} G(x) ≥ k·N_k auch in dieser Klasse?
- Umgeht das Hindernis: Löcher einsetzen führt nie aus der Klasse heraus, und die Aussage ist linear in G. Ist sie wahr, liefert
  die lineare Optimierung einen Beweis als Summe örtlicher Ungleichungen.
- Test: lineares Programm für jedes T bei n = 6, k = 1 und n = 9, k = 2.

### I3. Guthaben an Anschlussstellen (amortisierte Fassung)
- Kern: Paare mit je einer markierten Kante p in T und q in S. Statt l(S)−l(T) die Größe l(S)−l(T)+φ(Zustand p, Zustand q)
  betrachten, φ mit fünf Werten (gleich, verschieden, nur p frei, nur q frei, beide frei).
- Umgeht das Hindernis: φ trägt genau die Information über dec und die Reaktion von S, die der Induktionsannahme fehlt.
- Test: LP, ob ein φ ≠ 0 alle markierten Paare mit kleinem n nichtnegativ macht und J★ impliziert.

### I4. Polarisierte Fassung von Λ
- Kern: Mit L = l − Mittelwert ist Λ ≥ 0 gleichwertig zu 3(E[L_T²L_S] − E[L_T³]) ≤ (17/3)(E[L_T²] − E[L_T L_S]) (nachzurechnen).
  L_T² durch L_T·L_U mit einem dritten Baum U ersetzen: Tripel statt Paare.
- Umgeht das Hindernis: Die Form ist linear in jedem der drei Bäume, jeder darf einzeln umgebaut werden.
- Test: alle Tripel bei kleinem n.

### I5. Pfadlängen statt Bäume (Fourier-Stufe 2)
- Kern: Der Anteil von Δ aus Paaren von Blättern hängt bei S nur von den Pfadlängen ab. Klasse: alle symmetrischen Matrizen mit
  Kraft-Gleichung Σ_j 2^{−d(i,j)} = const (Polytop der balancierten minimalen Evolution).
- Umgeht das Hindernis: konvexe Klasse, Abschneiden ist eine lineare Abbildung, der analoge Satz ist dort bekannt.
- Test: Vorzeichen der Stufe 2 und des Rests getrennt.

**Eigene Erwartung vor dem Test:** I1 und I2 am ehesten, I3 geht vermutlich in I1 auf, I4 und I5 fallen vermutlich.

## Teil 2. Nach dem Lesen von versuche/ und nach den Tests

Stand 23.12.2026, Claude Opus 5.6, Ideenrunde. **Nichts ist bewiesen, nichts gegengelesen, kein Mathematiker hat geprüft.** Höchster Status: vermutet.

### Ergebnis

**Eine Idee bleibt übrig, die Flächen-Systeme (I2, geschärft).** Das ist eine Klasse, die mehr als Bäume enthält und beim Weglassen von Blättern erhalten bleibt. In allen fertigen Rechnungen gelten in ihr sowohl die
Vermutung als auch der Kirschenschritt J★. Ein Beweis für alle n ist das nicht, und eine Idee dafür habe ich nicht. Die übrigen vier Ideen tragen nicht.

| Idee | Stand | Grund |
|---|---|---|
| I1 mehrfache Differenzen | gefallen, war schon in `versuche/` (`gemeinsame-kirsche.md`, `jede-kirsche.md`) | Gegenbeispiel unten |
| I2 Systeme mit Löchern, einfache Fassung K₁ | gefallen | Vermutung ab n = 24, J★ ab n = 6 |
| **I2 geschärft, Flächen-Systeme K₂** | **vermutet, kein Verstoß** | siehe unten |
| I3 Guthaben an Anschlussstellen | trägt nicht | es bleibt nur eine Zahl β übrig, und die schließt keine Induktion |
| I4 Baum-Tripel | gefallen | n = 6 |
| I5 Pfadlängen | gefallen | n = 39 |

### Die Idee, die bleibt: Flächen-Systeme K₂

**Kernaussage.** Ersetze S durch ein System G auf {0,1,`*`}ⁿ (`*` = Blatt fehlt). Man kennt G nur als Wahrscheinlichkeiten, und zwar gemeinsam auf jeder *Fläche*: Zwei Blätter laufen über 0, 1, `*`, die anderen sind fest. Auf jeder Fläche gelten
die Regeln echter Bäume: Farbtausch, G(`*`) = min(G(0), G(1)), Schritte höchstens 1, Submodularität, 1 ≤ G ≤ Zahl der selteneren Farbe, sobald beide Farben vorkommen. Flächen passen an gemeinsamen Stellen zusammen, und für **jede** Blattmenge hat G die Verteilung, die alle Bäume haben.

> **Vermutung F.** Für jeden Baum T, jede Kirsche {i,j} von T, k ≥ 1, a ≥ 0 mit n + 2a ≥ 3k + 3 und jedes G in K₂ ist [zᵏ](1+2z)ᵃ(Δ(T,G) − (1+2z)Δ(T°,G°)) ≥ 0.

Jeder Baum S gibt ein solches G. Aus F folgt also J★ und daraus die ganze Vermutung (dieser zweite Schritt ist in Lean geprüft).

**Warum das das Hindernis umgeht.** G° ist G mit zwei Löchern und liegt wieder in K₂. Der Kopplungsterm (B) ist eine Größe auf den Flächen, die Klasse führt ihn also mit. Die Aussage ist linear in G. Für festes T, k, a ist sie
ein lineares Programm, und eine Lösung des dualen Programms beweist J★ für dieses T gegen **alle** S zugleich (bei Blöcken: alle S mit denselben Blöcken).

**Was daran neu ist.** Die Klasse ohne S steht schon in `../neuer-zugang/BERICHT.md` („S-freie Vermutung“), Blattpaare ohne Löcher in `../kleine-k/BEWEIS.md`. Neu sind Flächen **mit** Löchern und vor allem, dass der Induktionsschritt selbst in der Klasse zu gelten scheint.
`neuer-zugang`, Abschnitt 6, Punkt 2, nennt genau diesen Schritt als fehlend.

**Gerechnet** (Gleitkomma, danach untere Schranke in ganzen Zahlen. Für echte Bäume ist der Wert ganzzahlig, eine Schranke über −1 genügt also für „≥ 0“). Der kleinste Wert war im Rahmen der Rechengenauigkeit immer 0, das ist der Wert bei G = T:

| Was | Bäume T | n, k | untere Schranke |
|---|---|---|---|
| J★ | alle Formen, alle Kirschen | n = 6, 7, 8, k bis n − 1 | über −0,01 |
| J★ | sechs Kirschen aus vier der sechs Formen (Rest nicht fertig) | n = 9, k = 2 und 3 | über −0,01 |
| J★ | acht Blöcke, Kirsche aus zwei einzelnen Blättern, je eine Form | 14, 3 und 15, 4 | über −0,01 |
| J★ | neun Kirschen, zwei Formen, je eine Kirsche | 18, 5 | über −0,01 |
| J★ | 407 Zufallsfälle mit sieben Blöcken, a von 0 bis 9 | n = 10 bis 31 | über −0,3 |
| Vermutung | neun Blöcke zu drei Blättern | 27, 8 | über −0,01 |
| Vermutung | zwölf Kirschen | 24, 7 | über −0,01 |
| Vermutung | elf Blöcke zu drei Blättern | 33, 10 | −0,39 |

Nicht fertig geworden: J★ bei zwölf Kirschen (n = 24, fast eine Million Unbekannte). Bei sieben Zufallsfällen war die erste Schranke zu grob, mit genauerem Löser liegen alle über −0,3 (`attack7b_recheck.txt`).

**Gegenproben.** Unterhalb des Bereichs (n = 8, k = 2) findet das Programm −2, den bekannten echten Wert. 24 echte Bäume S mit n = 7, 8, 14 und 15 erfüllen alle Regeln, und der Wert stimmt mit direktem Auszählen aller 2ⁿ Färbungen überein (`control.py`).

**Was dagegen spricht.**
1. **K₁ sah auch lange gut aus.** Mit gemeinsamen Wahrscheinlichkeiten nur auf Kanten (ein Blatt läuft) hielt die Vermutung bis elf Blöcke, auch bei n = 33. Bei zwölf Kirschen, n = 24, k = 7, fiel sie: Minimum −31.943. J★ fällt in K₁ schon bei n = 6, k = 3, a = 3 (−4). K₂ kann bei mehr Blöcken genauso fallen, dann bräuchte man
   Würfel statt Flächen und so weiter. Das ist die Hauptsorge.
2. **Bei kleinem n sagt der Test wenig.** Für n = 5 und 6 fand ich keinen Unterschied zwischen K₂ und Mischungen echter Bäume. Ab n = 7 ist K₂ echt größer (`hull.py`), aber nicht viel. Aussagekräftig sind vor allem die Zeilen mit neun und mehr Blöcken.
3. **Der Beleg ist nicht örtlich.** Bei n = 8, k = 3 genügen Flächen, die die Kirsche berühren, und in fünf von sechs Fällen sogar die Verteilung auf nur vier Blattmengen (alle Blätter, ohne i, ohne j, ohne beide). Das wäre ein Beweis nach Schema gewesen. Ab n = 14 reicht es nicht mehr: −6,7 und −320 mit den vier Blattmengen (n = 14, 15), bei n = 18 −56 sogar mit allen.
4. Die Blöcke sind in T und S dieselben. Paare ganz ohne gemeinsame Blöcke sind nur bis n = 9 gerechnet.

**Schnellster nächster Test.** Ein Gegenspieler auf K₂ mit 13 bis 16 Blöcken, T sehr symmetrisch (viele Kirschen), Vermutung und J★. Ein einziger negativer Wert erledigt die Idee. Hält sie, wäre die Frage, ob die dualen Gewichte einem Muster in n folgen. Danach habe ich nicht gesucht.

### Was gefallen ist

**I1.** Zweite Differenz negativ bei n = 7, k = 1, a = 0: T = (((((0,1),(2,6)),3),4),5), S = (0,1,((2,6),((3,4),5))), Kirschen {0,1} und {2,6}, Wert −2. Bei n = 6, 7, 8 gibt es 112, 12 und 917 Verstöße im Bereich (n = 8: Stichprobe von S).

**I2 mit K₁.** Zahlen oben. Auch die Vier-Teile-Ungleichung (m) aus `neuer-zugang` rettet n = 24 nicht (−26.899), ebenso wenig die Forderung, dass G auf je sechs Blöcken eine Mischung echter Bäume ist (−27.144). Bei neun Kirschen (n = 18, k = 5) bricht in K₁ auch der Schritt über die Summe aller Kirschen (−2.729).

**I3.** Damit die Aussage bei S = T scharf bleibt, muss φ im Wesentlichen β·([q frei] − [p frei]) sein (überschlagen, kein Satz). In Stichproben mit umgehängten Bäumen war am Rand jedes β ≥ −1/2 erlaubt (n = 9, 12, 15), bei n = 6 bis 8 nur −1 ≤ β ≤ 2. β = −1/2 ist mit Aussage V aus `kirschen-induktion.md` verwandt,
die bei (15,4) fiel. Beim Anhängen eines Blatts tritt wieder die Kopplung beider Zustände auf, φ allein führt sie nicht mit. Nicht widerlegt, aber ohne Nutzen.

**I4.** Polarisierte Form W = −3·l_T·l_U + (2n−7)(l_T+l_U)/2, Forderung Σ W·(l_S − (l_T+l_U)/2) ≥ 0. Falsch bei n = 6: T = (((((0,1),2),3),4),5), U = ((((0,3),4),5),1,2), S = (((0,3),(4,5)),1,2), Wert −7 (Summe über alle Färbungen). Bei n = 7 fallen 3.368 von 1.786.050 Tripeln.

**I5.** Der Anteil der Blattpaare an Λ war für alle Paare mit n = 6 und 7 und in rund 2.000 Stichproben bis n = 20 nie negativ, der Rest auch nicht. Mit geschlossener Formel fällt er bei **n = 39**: T = ((A,c),(d,B)), S = ((A,B),(c,d)), A und B balanciert mit 17 und 18 Blättern, c und d Kirschen, Wert −3,9·10⁻⁶·4ⁿ.
Bis n = 38 ist er in dieser Bauart nie negativ. Es ist dieselbe Bauart, an der der Rauschweg N scheiterte.

### Wiederholen

Python mit numpy, scipy, highspy, in `2-programme/`. Ausgaben in `2-programme/ergebnisse/`.

```
python3 control.py                     # Gegenprobe mit echten Bäumen, etwa 1 min
python3 holes2.py CTRL                 # n = 8, k = 2: muss -2 geben
python3 run2.py 8 1 7                  # J* in K1 (edges) und K2 (faces), alle Formen, etwa 2 min
python3 holes2.py T12x2                # Vermutung in K2, zwölf Kirschen, etwa 3 min; mit nosq: Fassung ohne Flächen
python3 holes2.py S9x2 step=0          # J* in K2, neun Kirschen, etwa 6 min
python3 attack.py 7 90 1 2             # Zufallsangriff mit sieben Blöcken; recheck.py rechnet auffällige Fälle genauer nach
python3 local2.py 8 3 'touch codim2;touch plus1;touch cherry4'   # welche Regeln nötig sind
python3 blocks.py ; python3 big.py T12x2 ; python3 big2.py T12x2 6 0   # K1
python3 small_ideas.py i1              # ebenso i3, i4, i5; python3 level2.py für n > 20
```
