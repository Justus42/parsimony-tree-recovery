# Gegensuche zu J★ und M★: kein Gegenbeispiel

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 8. Ziel war, J★ und M★ aus `../jede-kirsche/BERICHT.md` (Pull Request 140, Kopf 35f7899) zu widerlegen. **Das ist nicht gelungen. Beide bleiben vermutet, bewiesen ist hier nichts.** Kein Mathematiker hat geprüft, nichts steht in Lean, niemand hat gegengelesen. Alle Programme sind neu geschrieben. Dieser Zweig baut auf Pull Request 140 auf und enthält dessen Dateien unverändert.

## 0. Kurz

| Frage | Ergebnis | Art |
|---|---|---|
| Gegenbeispiel zu J★ oder M★? | **keins gefunden** | Rechnung |
| Alle Paare mit 11 Blättern, jede Kirsche und jedes Blatt, k ≤ 40 | beide halten | vollständig, Gleitkomma |
| Alle Paare mit 12 Blättern, jede Kirsche, k ≤ 40 | @@N12@@ | @@N12ART@@ |
| Gezielt am Rand n = 3k + 3, a = 0, für n = 12, 15, 18, 21 | J★ hält | Stichprobe |
| Paare aus früheren Suchen im Projekt (35.152 Stück, n = 7 bis 26) | beide halten, M★ nur bis n = 22 gerechnet | Gleitkomma |
| Geht der kleinste relative Gewinn mit wachsendem n gegen 0? | **am Rand kein Hinweis darauf**, er bleibt bei rund 4 bis 5 %, bis n = 311. Für festes kleines k fällt er etwa wie 1/n | Stichprobe |
| M★ | hat außerhalb eines trivialen Falls deutlich mehr Luft als J★ | Stichprobe |

Weil es keinen Treffer gibt, stellt sich die Frage nach einer Ersatzkirsche (Satz 1 braucht nur eine) nicht.

**Bezeichnungen** wie in Pull Request 140. *Wert* ist A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S), *Gewinn* die linke Seite von J★ oder M★, immer mit dem kleinsten erlaubten a. *Rand* heißt n + 2a = 3k + 3.

## 1. Kontrolle

- Außerhalb des Bereichs zählt `exh.cpp` für n = 7 und 8 dieselben Verstöße wie Pull Request 140: 0, 120 (3k + 2), 334 und 2.808 (3k + 1), 17.106 und 1.316.952 (3k). Das Programm findet Verstöße also, wenn es welche gibt.
- Einer der Verstöße bei n = 8, k = 2 ist mit ganzen Zahlen nachgerechnet: Gewinn −2 (`check.py`).
- `check.py` ist ein zweites Verfahren (Sankoff über alle Färbungen, für große Bäume eine Rekursion über Nachrichtenpaare, nur ganze Zahlen, kein gemeinsamer Code). Es bestätigt sieben der knappsten Funde bis n = 21 und dreizehn große Paare bis n = 100 auf alle ausgegebenen Stellen.

## 2. Was abgedeckt ist

**Vollständig** (`exh.cpp`; S bis auf Vertauschen der zwei Blätter einer Kirsche von T, manche S doppelt):

| n | Paare | geprüfte Kirschen | Verstöße J★ | Verstöße M★ |
|---|---|---|---|---|
| 11 | 152.223.768 | 522.298.984 | 0 | 0 |
| 12 | @@P12@@ | @@C12@@ | @@V12@@ | nicht gerechnet |

**Stichproben**, alle ohne Verstoß:

| Suche | Umfang |
|---|---|
| einzelne Blätter, n = 9 bis 21, simuliertes Abkühlen auf kleinen Gewinn (`ann.cpp`) | n ≤ 16 je Lauf 0,4 bis 2 Mio. Paare, n = 18 rund 140.000, n = 21 nur 15.000 |
| keine gemeinsame innere Kante, n = 12, 15, 18 (`ann.cpp`, `NOCOMMON=1`) | 0,2 bis 2 Mio. Paare |
| wenige Änderungen, k = 2 und 3, n bis 36 (`low.cpp`) | 24.000 bis 770.000 Paare je Lauf |
| bis zu drei große gemeinsame Blöcke, N = 13 bis 311 (`blk.cpp`) | je Lauf 0,5 bis 2 Mio. Paare |
| viele Umbauten, auch ineinander geschachtelt, N bis 150 (`many.cpp`) | je Lauf 2.000 bis 110.000 Paare |
| die Paare aus den Ordnern früherer Suchen, dort die Gegenbeispiele zu „J für jede Kirsche“ und die Familien aus `../umfaerben-gegensuche/` (`pairs.cpp`) | 105.216 Kirschen, 150.510 Blätter, k ≤ 61 |

**Nicht abgedeckt:** ab n = 13 ist alles Stichprobe. Bei n = 21 und bei vielen Umbauten ist die Suche dünn. n = 24 mit lauter einzelnen Blättern habe ich nur an vorhandenen Paaren gerechnet. Rechnungen in Gleitkomma sind kein exakter Beweis der Vorzeichen, ein Verstoß zählt ab relativ 10⁻⁹.

## 3. Wie knapp es wird

**Triviale Fälle vorweg.** Liegt {i,j} in einem gemeinsamen Block B mit d ≥ 3 Blättern, ist der Gewinn 2w·F(d−3) (Pull Request 140, Abschnitt 2). Er kann winzig oder 0 sein, ist nach P\* aber nie negativ. Ebenso bei M★: Bildet i mit einem Blatt x in T und S eine Kirsche, dann ist

    Δ(T,S) − Δ(T−i, S−i) = 2z·Δ(T−ix, S−ix),

und n + 2a ≥ 3k + 2 geht genau in den Bereich von P\* für das kleinere Paar über (k − 1, n − 2). Das folgt aus R[2] = R[1] + 2zR[0]. In einer Induktion ist M★ dort also geschenkt. Beide Fälle sind in den Suchen ausgelassen, in den vollständigen Rechnungen enthalten.

**J★, kleinster gefundener Gewinn geteilt durch Wert:**

| Am Rand mit a = 0 | n = 12, k = 3 | 15, 4 | 18, 5 | 21, 6 |
|---|---|---|---|---|
| Gewinn / Wert | 12/164 = 0,073 | 0,068 | 0,063 | 0,061 |

| Am Rand mit großem k, einzelne Blätter | n = 9 | 11 | 13 | 15 | 17 |
|---|---|---|---|---|---|
| k = 40 | 0,054 | 0,045 | 0,043 | 0,042 | 0,043 |

| Große gemeinsame Blöcke, Rand | N = 32 | 50 | 73 | 102 | 131 | 201 | 311 |
|---|---|---|---|---|---|---|---|
| kleinster Wert ab etwa a = 0 | 0,049 | 0,051 | 0,046 | 0,049 | 0,047 | 0,048 | 0,047 |

- **Der kleinste Gewinn flacht ab und geht nicht erkennbar gegen 0.** Es sind Funde einer Suche, keine Höchst- oder Tiefstwerte.
- **Immer dieselbe Bauart ist am knappsten:** In T hängt ((i,j),l) an einem Ende. In S sitzt l am anderen Ende, und {i,j} hängt gleich daneben, aber nicht direkt an l. Hinge ((i,j),l) in S als Ganzes dort, wäre der Gewinn genau 0 (trivialer Fall mit T−B = S−B). Man ist also nah an einem Gleichheitsfall, aber auf der richtigen Seite. Beispiel n = 15, k = 4, Kirsche {0,1}, Gewinn 72:
  T = (14,((7,8),(3,((5,(13,11)),((2,(((12,(4,(0,1))),9),10)),6))))), S = (14,(((4,(8,7)),(0,1)),(3,(((13,11),5),(6,(2,(10,(9,12)))))))).
- **Neben dem Rand** (n + 2a = 3k + 4) ist der kleinste Wert rund doppelt so groß.
- **Stark verschiedene Bäume** sind harmlos: ohne gemeinsame innere Kante ab k = 3 mindestens 0,18, bei n = 18 und k ≥ 4 mindestens 0,25.
- **Festes k, wachsendes n:** Bei k = 2 fällt der kleinste relative Gewinn etwa wie 1,2/n (0,091 bei n = 15, 0,034 bei n = 36). Der absolute Gewinn (über Färbungen bis auf Farbtausch) lag dort nie unter 4.

**M★ außerhalb des trivialen Falls:** ab k = 4 wächst der kleinste Wert mit n, von 0,25 (n = 10) auf 0,40 (n = 16). Nur bei k = 2 fällt er (0,083 bei n = 16).

## 4. Warum viele Umbauten J★ nicht kippen

Der aussichtsreichste Angriff war, dass sich die Störungen vieler ferner Umbauten an der Kirsche addieren. Gemessen habe ich den Gewinn geteilt durch das, was ohne Wechselwirkung zu erwarten wäre: Gewinn ohne die fernen Umbauten plus ein Viertel ihres Vorsprungs. Ein Gegenbeispiel bräuchte einen Wert unter 0.

| N | um 20 (k = 2) | 30 bis 40 | 50 bis 80 | 90 bis 150 |
|---|---|---|---|---|
| kleinster gefundener Wert | 0,53 | 0,62 | 0,62 | 0,69 |

Die Störung frisst also bis zur Hälfte des Gewinns auf, mehr fand die Suche nicht. Mit vielen Umbauten allein nähert sich Gewinn durch Wert ¼. Das passt zur Überschlagsrechnung: Am Rand schrumpft der Vorsprung je Blatt um den Faktor √3/2, zwei Blätter weniger lassen ¾ übrig. Das ist eine Deutung, kein Satz.

## 5. Empfehlung

1. J★ und M★ sind nach dieser Suche glaubwürdig genug, um daran zu arbeiten. Eine weitere Suche derselben Art lohnt nicht. Exakt gebrauchte Fälle sind damit nicht erledigt.
2. **M★ zuerst.** Es hat viel mehr Luft, und der einzige knappe Fall (i in gemeinsamer Kirsche) ist durch P\* für ein kleineres Paar erledigt.
3. Ein Beweis von J★ muss die Bauart aus Abschnitt 3 scharf treffen: Dort bleiben nur 4 bis 5 % übrig, und der Gleichheitsfall liegt direkt daneben. Abschätzungen, die einen festen Anteil des Vorsprungs verschenken, dürfen am Rand höchstens etwa 4 % kosten.

## 6. Wiederholen

```
cd jede-kirsche-gegensuche      # Python 3 mit numpy, g++, CPU mit AVX2 oder AVX-512
bash run.sh                     # Suchen, Kontrollen und check.py, rund 12 min auf 4 Kernen
/tmp/jk/exh 11 3 2 1 0 4 1      # n = 11 vollständig, Teile 0 bis 3, je rund 6 min
/tmp/jk/exh 12 3 2 1 0 4 0      # n = 12, nur J★, Teile 0 bis 3, je @@T12@@
```
Suchen mit Zeitgrenze liefern je nach Rechner etwas andere Zahlen. Ausgaben in `ergebnisse/`. Die Läufe zu n = 11 stammen von einer Fassung von `exh.cpp`, die die Arbeit anders auf die vier Teile verteilt, sonst gleich rechnet. In den Dateien zu n = 11 und 12 enthält „smallest positive gain/value“ die trivialen Fälle.

## 7. Was ein Prüfer besonders ansehen sollte

1. `exh.cpp`: ob das Weglassen vertauschter Kirschenblätter (Vergleich der Tiefe in S) kein S verliert.
2. `eng.h`, `inblock`: ob nur die trivialen Fälle ausgelassen werden.
3. Die Formel für M★ in einer gemeinsamen Kirsche (Abschnitt 3).

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6. **Quellen:** Pull Request 140 für die Aussagen, Baumpaare aus den genannten Ordnern des Repos. Aus dem Repo von Pomirleanu wurde nichts benutzt.
