# Gegensuche zu J★ und M★: kein Gegenbeispiel

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 8. Ziel war, J★ und M★ aus `../jede-kirsche/BERICHT.md` (Pull Request 140, Kopf 35f7899) zu widerlegen. **Das ist nicht gelungen. Beide bleiben vermutet, bewiesen ist hier nichts.** Kein Mathematiker hat geprüft, nichts steht in Lean, niemand hat gegengelesen. Alle Programme sind neu geschrieben. Der Ordner `../jede-kirsche/` kommt mit Pull Request 140.

## 0. Kurz

| Frage | Ergebnis | Art |
|---|---|---|
| Gegenbeispiel zu J★ oder M★? | **keins gefunden** | Rechnung |
| Alle Paare mit 11 Blättern, jede Kirsche und jedes Blatt, k ≤ 40 | beide halten | vollständig, Gleitkomma |
| 12 Blätter, jede Kirsche, k ≤ 40 | J★ hält in den gerechneten 48 Mio. Paaren, etwa 1 % aller Paare | Teilrechnung, wegen der 30-Minuten-Grenze nicht vollständig |
| Gezielt am Rand n = 3k + 3, a = 0, für n = 12, 15, 18, 21 | J★ hält | Stichprobe |
| Paare aus früheren Suchen im Projekt (35.152 Stück, n = 7 bis 26) | beide halten, M★ nur bis n = 22 gerechnet | Gleitkomma |
| Geht der kleinste relative Gewinn mit wachsendem n gegen 0? | **am Rand kein Hinweis darauf**, er bleibt bei rund 4 bis 5 %, bis n = 311. Für festes kleines k fällt er etwa wie 1/n | Stichprobe |
| M★ | kein Verstoß. **Berichtigt am 23.12.2026:** Hier stand „deutlich mehr Luft als J★“. Das trägt nicht, siehe Hinweis am Ende von Abschnitt 3 | Stichprobe |

Weil es keinen Treffer gibt, stellt sich die Frage nach einer Ersatzkirsche (Satz 1 braucht nur eine) nicht.

**Bezeichnungen** wie in Pull Request 140. *Wert* ist A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S), *Gewinn* die linke Seite von J★ oder M★, immer mit dem kleinsten erlaubten a. *Rand* heißt n + 2a = 3k + 3.

## 1. Kontrolle

- Außerhalb des Bereichs zählt `exh.cpp` für n = 7 und 8 dieselben Verstöße wie Pull Request 140: 0, 120 (3k + 2), 334 und 2.808 (3k + 1), 17.106 und 1.316.952 (3k). Das Programm findet Verstöße also, wenn es welche gibt.
- Einer der Verstöße bei n = 8, k = 2 ist mit ganzen Zahlen nachgerechnet: Gewinn −2 (`check.py`).
- `check.py` ist ein zweites Verfahren (Sankoff über alle Färbungen, für große Bäume eine Rekursion über Nachrichtenpaare, nur ganze Zahlen, kein gemeinsamer Code). Es bestätigt sieben der knappsten Funde bis n = 21 und dreizehn große Paare bis n = 100 auf alle ausgegebenen Stellen.

## 2. Was abgedeckt ist

**Alle Paare der Reihe nach** (`exh.cpp`; S bis auf Vertauschen der zwei Blätter einer Kirsche von T, manche S doppelt):

| n | Paare | geprüfte Kirschen | Verstöße J★ | Verstöße M★ |
|---|---|---|---|---|
| 11 | 152.223.768 | 522.298.984 | 0 | 0 |
| 12, nur 4 von 400 Teilen | 47.623.661 | 176.927.579 | 0 | nicht gerechnet |

**Stichproben**, alle ohne Verstoß:

| Suche | Umfang |
|---|---|
| einzelne Blätter, n = 9 bis 21, simuliertes Abkühlen auf kleinen Gewinn (`ann.cpp`) | n ≤ 16 je Lauf 0,6 bis 2,6 Mio. Paare, n = 18 rund 200.000, n = 21 nur 20.000 |
| keine gemeinsame innere Kante, n = 12, 15, 18 (`ann.cpp`, `NOCOMMON=1`) | je Lauf 0,2 bis 2 Mio. Paare |
| wenige Änderungen, k = 2 und 3, n bis 36 (`low.cpp`) | 24.000 bis 770.000 Paare je Lauf |
| bis zu drei große gemeinsame Blöcke, N = 13 bis 311 (`blk.cpp`) | je Lauf 0,5 bis 2 Mio. Paare |
| viele Umbauten, auch ineinander geschachtelt, N bis 150 (`many.cpp`) | je Lauf 5.000 bis 180.000 Paare |
| die Paare aus den Ordnern früherer Suchen, dort die Gegenbeispiele zu „J für jede Kirsche“ und die Familien aus `../umfaerben-gegensuche/` (`pairs.cpp`) | 105.216 Kirschen, 150.510 Blätter, k ≤ 61 |

**Nicht abgedeckt:** ab n = 12 ist nichts vollständig. Ein vollständiger Lauf für n = 12 bräuchte gut 70 Minuten auf 4 Kernen. Ein erster Versuch brach nach 30 Minuten ohne Ausgabe ab. Bei n = 21 und bei vielen Umbauten ist die Suche dünn. n = 24 mit lauter einzelnen Blättern habe ich nur an vorhandenen Paaren gerechnet. Rechnungen in Gleitkomma sind kein exakter Beweis der Vorzeichen, ein Verstoß zählt ab relativ 10⁻⁹.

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
| k = 40 | 0,054 | 0,045 | 0,043 | 0,042 | 0,044 |

| Große gemeinsame Blöcke, k bis N/3 + 7 | N = 32 | 50 | 102 | 201 | 311 |
|---|---|---|---|---|---|
| kleinster Wert | 0,049 | 0,051 | 0,049 | 0,048 | 0,047 |

- **Der kleinste Gewinn flacht ab und geht nicht erkennbar gegen 0.** Es sind Funde einer Suche, keine bewiesenen Kleinstwerte.
- **Immer dieselbe Bauart ist am knappsten:** In T hängt ((i,j),l) an einem Ende. In S sitzt l am anderen Ende, und {i,j} hängt gleich daneben, aber nicht direkt an l. Hinge ((i,j),l) in S als Ganzes dort, wäre der Gewinn genau 0 (trivialer Fall mit T−B = S−B). Man ist also nah an einem Gleichheitsfall, aber auf der richtigen Seite. Beispiel n = 15, k = 4, Kirsche {0,1}, Gewinn 72:
  T = (14,((7,8),(3,((5,(13,11)),((2,(((12,(4,(0,1))),9),10)),6))))), S = (14,(((4,(8,7)),(0,1)),(3,(((13,11),5),(6,(2,(10,(9,12)))))))).
- **Neben dem Rand** (n + 2a = 3k + 4) ist der kleinste Wert rund doppelt so groß.
- **Stark verschiedene Bäume** sind harmlos: ohne gemeinsame innere Kante ab k = 3 mindestens 0,18, bei n = 18 und k ≥ 4 mindestens 0,25.
- **Festes k, wachsendes n:** Bei k = 2 fällt der kleinste relative Gewinn etwa wie 1,3/n (0,054 bei n = 24, 0,036 bei n = 36). Der absolute Gewinn, Färbungen bis auf Farbtausch gezählt, lag bei n = 24 nie unter 4.

**M★ außerhalb des trivialen Falls:** ab k = 4 liegt der kleinste gefundene Wert für n = 12 bis 16 bei 0,40 oder darüber. Knapp wird es nur bei k = 2, dort fällt er mit n (0,083 bei n = 16).

> **Berichtigung (Schriftführer, 23.12.2026, nach Pull Request 157):** Die 0,40 ist eine Suchlücke, kein Rechenfehler. Die Suche hat nur das Minimum über alle k zugleich verfolgt, und das liegt fast immer bei k = 2. Mit festem k findet dasselbe Programm 0,24 bis 0,26 für k = 4 bis 6 (`../mstern-blatt/BERICHT.md`, Abschnitt 2). Den Wert 72/296 ≈ 0,243 bei n = 14, k = 4 hat der Schriftführer mit eigenem Programm exakt bestätigt. An gemeinsamen Kirschen ist es derselbe Gewinn wie bei J★, nur durch einen kleineren Vorsprung geteilt.

## 4. Warum viele Umbauten J★ nicht kippen

Der aussichtsreichste Angriff war, dass sich die Störungen vieler ferner Umbauten an der Kirsche addieren. Gemessen habe ich den Gewinn geteilt durch das, was ohne Wechselwirkung zu erwarten wäre: Gewinn ohne die fernen Umbauten plus ein Viertel ihres Vorsprungs. Ein Gegenbeispiel bräuchte einen Wert unter 0.

| N | um 20 (k = 2) | 30 bis 60 | 60 bis 89 | 90 bis 150 |
|---|---|---|---|---|
| kleinster gefundener Wert | 0,53 | 0,61 | 0,63 | 0,69 |

(Die Werte über N = 60 stammen aus Vorläufen, deren Ausgabe nicht im Repo liegt.)

Die Störung frisst also bis knapp zur Hälfte des Gewinns auf, mehr fand die Suche nicht. Mit vielen Umbauten allein nähert sich Gewinn durch Wert ¼. Das passt zur Überschlagsrechnung: Am Rand schrumpft der Vorsprung je Blatt um den Faktor √3/2, zwei Blätter weniger lassen ¾ übrig. Das ist eine Deutung, kein Satz.

## 5. Empfehlung

1. J★ und M★ sind nach dieser Suche glaubwürdig genug, um daran zu arbeiten. Eine weitere Suche derselben Art lohnt nicht. Bewiesen ist damit kein Fall.
2. **M★ zuerst.** (Überholt, siehe Berichtigung in Abschnitt 3: M★ ist nicht leichter als J★.) Es hat ab k = 4 viel mehr Luft, und der Fall, in dem der Gewinn 0 werden kann (i in einer gemeinsamen Kirsche), ist in einer Induktion durch P\* für ein kleineres Paar erledigt.
3. Ein Beweis von J★ muss die Bauart aus Abschnitt 3 scharf treffen: Dort bleiben nur 4 bis 5 % übrig, und der Gleichheitsfall liegt direkt daneben. Abschätzungen, die einen festen Anteil des Vorsprungs verschenken, dürfen am Rand höchstens etwa 4 % kosten.

## 6. Wiederholen

```
cd jede-kirsche-gegensuche      # Python 3 mit numpy, g++, CPU mit AVX2 oder AVX-512
bash run.sh                     # Suchen, Kontrollen und check.py, rund 10 min auf 4 Kernen
/tmp/jk/exh 11 3 2 1 0 4 1      # n = 11 vollständig, Teile 0 bis 3, je rund 6 min
/tmp/jk/exh 12 3 2 1 3 400 0    # n = 12, nur J★, ein Teil von 400, 45 s; gerechnet sind 3, 57, 111, 222
```
Suchen mit Zeitgrenze liefern je nach Rechner etwas andere Zahlen. Ausgaben in `ergebnisse/`. Die Läufe zu n = 11 stammen von einer Fassung von `exh.cpp`, die die Arbeit anders auf die vier Teile verteilt, sonst gleich rechnet. `edge_n9_k7`, `edge_n11_k7` und `edge_n15_k40` stammen aus Vorläufen mit `ann.cpp`, die Paare aus Abschnitt 2 letzte Zeile enthalten auch die aus `../jede-kirsche/`. In den Dateien zu n = 11 und 12 enthält „smallest positive gain/value“ die trivialen Fälle.

## 7. Was ein Prüfer besonders ansehen sollte

1. `exh.cpp`: ob das Weglassen vertauschter Kirschenblätter (Vergleich der Tiefe in S) kein S verliert.
2. `eng.h`, `inblock`: ob nur die trivialen Fälle ausgelassen werden.
3. Die Formel für M★ in einer gemeinsamen Kirsche (Abschnitt 3).

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6. **Quellen:** Pull Request 140 für die Aussagen, Baumpaare aus den genannten Ordnern des Repos. Aus dem Repo von Pomirleanu wurde nichts benutzt.
