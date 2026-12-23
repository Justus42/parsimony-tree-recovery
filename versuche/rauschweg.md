# J★ beweisen: nicht gelungen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. Nichts gegengelesen. Einzelheiten, Programme und die übrig gebliebene Aussage N in `../rauschweg/BERICHT.md`.

## Gefallen

1. **Kirschen von T nacheinander auflösen, S als Funktion mitführen.** Kein Weg, bei dem jeder Schritt ≥ 0 ist (n = 5 bis 8, alle getesteten Paare). Die verklebten Zwischenzustände erfüllen die Ungleichung nicht (bis n = 11). *Grund:* Der Gewinn entsteht erst in der Summe über mehrere Kirschen.
2. **Vorsprung auf die Knoten von T oder von S verteilen.** Einzelne Knoten sind negativ (n = 5 bis 9).
3. **Blätter der Reihe nach weglassen, sodass der Vorsprung nie wächst.** Keine passende Reihenfolge für 96 von 41.576 Paaren bei n = 8, k = 1 (exakt). Bei n = 9, k = 2 gibt es sie für alle Paare, aber nicht jedes Blatt taugt als erstes (208 Ausnahmen).
4. **Den ersten Blattschritt ohne S beweisen,** durch eine umkehrbar eindeutige Zuordnung von Stufe m − 1 nach Stufe m, die nur + in − ändert. Geht für m = 1, nicht für m = 2 (14 von 23 Formen bei 8 Blättern).
5. **Einzelne Blätter im Rauschweg.** Nur die Summe über alle Blätter ist ≥ 0, einzelne Blätter nicht (n = 7, Gleitkomma).
6. **Rauschweg für alle n ≥ 3k + 3.** Falsch bei n = 15, k = 1 und n = 24, k = 2 (exakt).

## Offen geblieben

Der Rauschweg N nahe am Rand: Der Vorsprung wächst, wenn alle Blattfarben gleichmäßig weniger verrauscht werden. Vermutet, exakt für alle Paare mit 6 bis 9 Blättern. Daraus folgt die Vermutung für dasselbe Paar. Ein Beweisansatz fehlt.
