# Kirschenschritt in Ordnung 1, und „jede Kirsche ab Ordnung 2“

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. Ausführlich in `../ordnung-eins/BEWEIS.md`. Nur Behauptungen und Rechnung. Die Beweise sind gegengelesen und halten (`../pruefungen/pr-130.md`), ohne Lean.

- **Ordnung 1 von J∃ oder J_Σ direkt: nicht bewiesen, aufgegeben.** Für eine einzelne Kirsche kann der Zuwachs mit der Länge einer gemeinsamen Kette linear fallen. Man müsste zwei Kirschen gegeneinander aufrechnen und bei kleinen Paaren jede Konstante treffen.
- **Umweg, der geht (behauptet, gegengelesen):** P⁺ in Ordnung 1 folgt ohne Induktion, indem man an jeder Kante, die S nicht hat, einzelne Blätter umfärbt. Der Kirschenschritt wird dann nur noch ab Ordnung 2 gebraucht.
- **„Ab Ordnung 2 gilt der Schritt für jede Kirsche“: falsch.** Exakt gerechnet bei n = 50, Ordnung 3, mit langer gemeinsamer Kette. Suchen mit weniger als etwa 46 Blättern sehen das nicht.
- **Blätter umfärben in höheren Ordnungen:** überträgt sich nicht unmittelbar. Ab zwei Änderungen gibt es Merkmale ohne Überschuss, die beim Umfärben trotzdem verlieren.
