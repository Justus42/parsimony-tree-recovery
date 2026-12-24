# Randneutrale Bausteine: bis 7 Blätter nur der Viererumbau

Stand 24.12.2026. Gehört zu Dots Bericht `../fremdberichte/2026-12-24-dot-display-graph-pilot.md`.

**Randneutral** heißt: Zwei verschiedene gewurzelte Bausteine auf denselben Blättern melden für jede Färbung dieselbe Farbmenge an der Wurzel ({0}, {1} oder beide).
Darauf stützt sich Dots Aussage für beliebig viele Umbauten ohne Mindestabstand (behauptet).

**Grenze (vollständig gerechnet):** Bis 7 Blätter ist außer dem balancierten Viererumbau, allein oder in einen größeren Baustein eingebettet, kein Baustein
randneutral. Viererumbau: aus ((a,b),(c,d)) mit vier einzelnen Blättern wird ((a,c),(b,d)) oder ((a,d),(b,c)).

**Herkunft:** Angabe von Justus vom 24.12.2026, ein Programm dazu lag uns nicht vor. Der Schriftführer hat die Rechnung mit eigenem Programm wiederholt, exakt über
alle Bäume und alle Färbungen (`randneutral.py`, Ausgabe `randneutral.txt`). Sie stimmt, und auch mit 8 Blättern kommt nichts hinzu, außer zwei Viererumbauten
nebeneinander. Kein Prüfurteil.

| Blätter | gewurzelte Bäume | randneutrale Paare | alle durch Viererumbauten |
|---:|---:|---:|---|
| 2 und 3 | 1 und 3 | 0 | – |
| 4 | 15 | 3 | ja |
| 5 | 105 | 15 | ja |
| 6 | 945 | 135 | ja |
| 7 | 10.395 | 1.575 | ja |
| 8 | 135.135 | 22.680 | ja |

**Folge:** Der Weg über Randneutralität trägt bei kleinen Bausteinen nur diese eine Sorte Umbau. Schon der Dreierumbau ist nicht randneutral (`dreier-pilot-dot.md`).
Ab 9 Blättern ist nichts gerechnet. Über Paare, die nicht randneutral sind, sagt die Rechnung nichts.
