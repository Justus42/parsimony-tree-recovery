# Gegensuche zu J∃: kein Gegenbeispiel

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 7. Ziel war, die Vermutung J∃ aus `../gemeinsame-kirsche/BERICHT.md`, Abschnitt 1, zu widerlegen. **Das ist nicht gelungen. J∃ bleibt vermutet, bewiesen ist hier nichts.** Kein Mathematiker hat geprüft, nichts steht in Lean. Nur Abschnitt 4 (J_Σ genügt) hat eine frische Sitzung gegengelesen, keine Lücke gefunden (`../pruefungen/pr-127.md`). Alle Programme sind neu geschrieben, aus `../gemeinsame-kirsche/` ist nur das bekannte Paar mit n = 15 als Kontrolle übernommen.

## 0. Kurz

| Frage | Ergebnis | Art |
|---|---|---|
| Gegenbeispiel zu J∃? | **keins gefunden** | Rechnung |
| Alle Paare aus einzelnen Blättern, n = 9 bis 12, Ordnungen 0 bis 36 | J∃ hält, dort sogar J für **jede** passende Kirsche | vollständig, Gleitkomma |
| n = 13 für T mit zwei Kirschen und jedes S; n = 13 und 14 für jedes T, wenn S alle Kirschen von T hat | J∃ hält | vollständig, Gleitkomma |
| Gezielte Suche n = 13 bis 40 | J∃ hält | Stichprobe |
| Rettet es J für jede Kirsche, wenn T nur zwei Kirschen hat? | **nein**, falsch bei n = 18 | exakt gezählt |
| Hält J für jede Kirsche, die S **nicht** hat? | **nein**, falsch bei n = 22 | exakt gezählt |
| Hat J∃ Luft, also Zuwachs ≥ c·Vorsprung mit festem c > 0? | **in Ordnung 1 nein** | exakt für n = 12, 16, 20, 30, 40, Muster klar |
| Neue Aussage J_Σ (Summe über alle passenden Kirschen) | reicht auch für die ganze Vermutung, kein Gegenbeispiel | Handbeweis und Rechnung |

**Bezeichnungen** wie im Bericht zu J∃. *Zuwachs* einer Kirsche {i,j} von T ist F(T,S) − F(T−ij, S−ij), sein Koeffizient bei w^j ist die *Ordnung* j. J(i,j) heißt: Kein Koeffizient des Zuwachses ist negativ. Ordnung 0 ist nach dem dortigen Bericht nie negativ. „100“ und größer in den Programmausgaben ist das zweite Blatt einer gemeinsamen Kirsche.

## 1. Was abgedeckt ist

**Vollständig** (`exhaust.cpp`, `chain_all.cpp`). „Paare“ zählt jede Form von T einmal und S bis auf das Vertauschen der zwei Blätter einer Kirsche von T.

| Bereich | Paare | Verstöße gegen J∃ | kleinster Zuwachs der besten Kirsche, Ordnung 1 |
|---|---|---|---|
| n = 9, 10, 11, alle T, alle S | 80.524.230 | 0 | 6, 4, 4 |
| n = 12, alle T, alle S | 2.546.715.600 | 0 | 4 |
| n = 13, alle T, S hat alle Kirschen von T | 54.579.420 | 0 | 2 (über alle Paare, auch mit weniger Blöcken) |
| n = 13, T mit genau zwei Kirschen, alle S | 3.812.834.025 | 0 | 2 |
| n = 14, alle T, S hat alle Kirschen von T | 1.094.169.195 | 0 | 2 |
| Ordnung 1 allein: 7, 8 oder 9 beliebige Blätter und dazu eine gemeinsame Kette aus 24 Blättern an jeder Stelle, n = 31 bis 33 | 192.931.200 | 0 | 2 |

Die Werte in der letzten Spalte gelten, wo nichts anderes steht, für Paare mit mindestens neun Blöcken, in der Kettenzeile für alle Paare. Die 2 kommt von einzelnen Nachbartauschen.

**Stichproben** (simuliertes Abkühlen, je Lauf unter einer Minute):

| Suche | Umfang | schlechtestes Paar |
|---|---|---|
| alle Ordnungen 1 bis 36, n = 13 bis 20, S hat alle 2 bis 7 Kirschen (`high.cpp`) | 174 Mio. Auswertungen | siehe Abschnitt 2 |
| Ordnung 1, teils 2 und 3, n = 15 bis 40 (`low.cpp`, `low_any.cpp`, `chain.cpp`) | rund 500 Mio. Auswertungen | siehe Abschnitt 2 |

**Positivkontrolle.** Die beiden Zählwege in `trees.h` und `engine.h` und das getrennt geschriebene `check.py` geben für das bekannte Paar mit n = 15 dieselben Zahlen (7, −1, 147/2, 172). Funde der Programme für niedrige Ordnungen (n = 18, 22, 24, 26) hat `check.py` exakt bestätigt. Die Suche `high.cpp` findet ohne Vorgabe selbst einen solchen Fall bei n = 15 mit vier Kirschen, nach 26 Sekunden. Eine Suche nach „keine Kirsche“ lässt sich so nicht kontrollieren, weil kein Beispiel bekannt ist.

**Nicht abgedeckt:** bei n = 13 ein T mit drei oder mehr Kirschen, von denen S mindestens eine nicht hat; bei n = 14 jedes S, dem eine Kirsche von T fehlt; von n = 15 an nur Stichproben; Ordnungen über 36 (nur 80 zufällige Paare exakt bis Ordnung 120, `check.py`); hohe Ordnungen ab n = 21. Gemeinsame Blöcke mit mehr als einem Blatt sind enthalten, soweit n reicht.

## 2. Wie knapp es wird

Maß: Zuwachs der besten Kirsche in Ordnung j, geteilt durch den Vorsprung F in Ordnung j − 1. Null wäre die Grenze.

- **Ordnung 2 und höher: nicht knapp.** Bei zwei Kirschen liegt der kleinste Wert je nach Ordnung zwischen 0,48 und 0,65 und ändert sich von n = 11 bis n = 15 kaum. Bei Ordnung 2 sind es 0,51 bei n = 21 und 0,51 bei n = 40 mit langer Kette. Der kleinste Wert überhaupt war 0,44 (n = 16, fünf Kirschen, Ordnung 2). Am engsten sind Paare mit wenigen kleinen Umbauten.
- **Ordnung 1: im Verhältnis immer knapper, absolut nie unter 2.** Drei Familien, jeweils T eine Raupe mit genau zwei Kirschen:

| S entsteht so | Zuwachs der beiden Kirschen in Ordnung 1 | F in Ordnung 0 |
|---|---|---|
| eine Kirsche {2,3} von einem Ende an das Blatt 0 der anderen Kirsche {0,1} gehängt | **4** für {0,1}; {2,3} ist nicht passend | n − 4 |
| beide Enden mitten ineinander gemischt, S trennt beide Kirschen | **11 und 11** | 2n − 9 (n = 24, 32, 36, 38, 40) |
| dasselbe, S behält beide Kirschen | n − 4 und n − 4 | (7n − 60)/2 (n = 18, 20, 22, 24, 26, 32, 38) |

Zeile 1 ist für n = 12, 16, 20, 30, 40 exakt gezählt, Zeile 2 bei n = 24. Der Rest sind Funde der Suche. Die Formeln sind an diesen Werten abgelesen, nicht bewiesen.

**Folge für einen Beweis.** Zeile 1 zeigt: Der Zuwachs kann beschränkt bleiben, während der Vorsprung mit n wächst. Eine Verschärfung „Zuwachs ⪰ c·w·F mit festem c > 0“ ist also falsch, wenn das Muster so weitergeht. Ein Beweis von J∃ darf in Ordnung 1 nichts verschenken, was mit n wächst.

## 3. Einzelne Kirschen versagen öfter als bekannt

Alle Zahlen hier sind exakt, gezählt mit Fitch und mit Wegen nach Menger, bis n = 22 zusätzlich mit Sankoff über alle Färbungen (`check.py`, Bäume dort und in `ergebnisse/check.txt`).

1. **Nur zwei Kirschen in T, S hat beide.** n = 18: Zuwachs von {0,16} ist 10, **−1**, 178, … Bei n = 26 sind es **−9** für die eine und +58 für die andere Kirsche. Die Suche fand weiter −15 bei n = 32 und −21 bei n = 38, das passt zu 17 − n. Die andere Kirsche hat dort 76 und 94, das passt zu 3n − 20.
2. **Kirschen, die S nicht hat.** n = 22: Zuwachs von {0,1} ist 15, **−1**, 496, …, der von {2,3} ist 17, 46, 604, … Die kurze Suche bis n = 14 im Bericht zu J∃ konnte das nicht sehen.

Damit fällt auch die naheliegende Regel „nimm eine Kirsche, die S nicht hat“. In den drei Fällen, die bis Ordnung 39 exakt gerechnet sind (n = 15, 18, 22), ist nur Ordnung 1 negativ.

**Warum sie nicht gemeinsam versagen** (Deutung, kein Beweis). Schlecht wird eine Kirsche, die in S ungefähr an ihrem Platz bleibt und in deren Nähe etwas von weit her landet. Die Kirsche, die weit gewandert ist, hat dann einen großen Zuwachs. Damit alle Kirschen schlecht sind, müssten alle an ihrem Platz bleiben und zugleich Besuch von weit her bekommen, der keine Kirsche ist. Einzelne Blätter und kleine Gruppen als Besuch haben in einer kurzen Probe mit n = 20 und 30 keinen negativen Zuwachs erzeugt (Programm nicht im Repo).

## 4. Eine Aussage, die auch reicht: J_Σ

> **J_Σ (vermutet).** Hat das Paar T ≠ S mindestens neun gemeinsame Blöcke, dann ist Σ (F(T,S) − F(T−ij, S−ij)) ⪰ 0, summiert über alle passenden Kirschen {i,j} von T.

**J_Σ genügt** für P⁺ bei allen Paaren T ≠ S außer (2,2,2,2) und für die ganze Vermutung (behauptet, gegengelesen, Handbeweis, stützt sich auf Satz 1 und 1a aus `../gemeinsame-kirsche/`). *Beweis.* Induktion nach n wie in Satz 1. Sei p die Zahl der passenden Kirschen, p ≥ 1 nach Satz 1a. J_Σ sagt p·F(T,S) ⪰ Σ F(T−ij, S−ij). Rechts hat jeder Summand nach Annahme nur positive Koeffizienten, also auch F(T,S). ∎

Aus demselben Grund genügt „für jede Ordnung irgendeine passende Kirsche“, auch wenn es für verschiedene Ordnungen verschiedene sind. Das folgt sowohl aus J∃ als auch aus J_Σ und ist die schwächste der drei Aussagen.

**Warum das nützlich sein kann.** In J_Σ muss man keine Kirsche auswählen und kann die schlechte gegen die weit gewanderte Kirsche aufrechnen. Dass eine der beiden Aussagen J_Σ und J∃ aus der anderen folgt, ist nicht zu sehen.

**Rechnung.** Kein Verstoß in allen vollständigen Rechnungen aus Abschnitt 1 (jede hat J_Σ mitgeprüft). In den Stichproben war der kleinste Mittelwert über die Kirschen, im Maß aus Abschnitt 2, 0,26 (n = 16, vier Kirschen, Ordnung 3). Bei zwei gemeinsamen Kirschen und n = 18 bis 32 war die kleinste Summe in Ordnung 1 immer 2, angenommen bei einem einzelnen Nachbartausch.

## 5. Empfehlung

1. J∃ und J_Σ sind nach dieser Suche glaubwürdig genug, um daran zu arbeiten. Eine weitere Gegensuche derselben Art lohnt nicht. Am ehesten fiele J∃ noch in Ordnung 1 bei großem n.
2. **Zuerst Ordnung 1 von J_Σ oder J∃ für alle n beweisen.** Dort ist es am knappsten, und es geht nur um Merkmale mit einer oder zwei Änderungen in T. Scheitert das, ist der Weg zu Ende, ohne dass man hohe Ordnungen angefasst hat.
3. Ein Beweis darf sich weder auf eine bestimmte Kirsche festlegen („eine, die S nicht hat“) noch in Ordnung 1 einen festen Anteil des Vorsprungs übrig behalten wollen.

## 6. Genauigkeit und Wiederholen

Die Suchprogramme zählen Merkmale exakt in ganzen Zahlen und rechnen nur die Umrechnung in Ordnungen mit Gleitkommazahlen. Ein Verstoß zählt ab einem relativen Wert von −10⁻⁷. „Vollständig“ heißt also: jedes Paar wurde ausgewertet, aber ohne exakten Beweis der Vorzeichen. Alle in Abschnitt 3 genannten Gegenbeispiele und Zeile 1 in Abschnitt 2 sind mit Brüchen gerechnet.

```
cd kirsche-gegensuche              # Python 3 mit numpy; g++ und eine CPU mit AVX-512 (vpopcntdq)
python3 check.py                   # exakt, gut 1 min
G="g++ -O3 -march=native -std=c++17 -Wno-ignored-attributes"
$G -o /tmp/engine_test engine_test.cpp && /tmp/engine_test          # zwei Zählwege im Vergleich, Kontrolle n = 15
$G -o /tmp/exhaust exhaust.cpp && /tmp/exhaust 11 0 2 9 0 4         # n, S beliebig (0) oder mit allen Kirschen (1), Kirschen von bis, Teil, Teile
$G -o /tmp/high high.cpp && /tmp/high 15 4 50 1 20000 1 36 1        # Kontrolle: findet eine schlechte Kirsche; letzte Zahl 0 = beste Kirsche
$G -DMAX_LEAVES=40 -o /tmp/low low.cpp && /tmp/low 26 2 2 45 1 60000 0 0 1
$G -DMAX_LEAVES=40 -o /tmp/low_any low_any.cpp && /tmp/low_any 24 2 2 40 1 40000 0 0 1
$G -DMAX_LEAVES=40 -o /tmp/chain_all chain_all.cpp && /tmp/chain_all 8 24 0 1
```
Zeiten: n = 12 vollständig etwa 19 Minuten auf 4 Kernen, neben anderer Last. n = 13 mit zwei Kirschen 24 Minuten, n = 14 vier Minuten. Ausgaben in `ergebnisse/`.

## 7. Was ein Prüfer besonders ansehen sollte

1. `exhaust.cpp`: ob das Weglassen vertauschter Kirschenblätter kein S verliert. Bei n = 9 stimmen die Kleinstwerte mit dem Lauf ohne Weglassen überein (`NOSYM=1`). Manche S werden doppelt gezählt, die Paarzahlen sind also leicht zu hoch.
2. `engine.h`: die Verdopplung D[2] = D[1] + 2z·D[0] für gemeinsame Kirschen.
3. Der kurze Beweis zu J_Σ in Abschnitt 4.
