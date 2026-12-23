# Ungleichung aus Lemma 3 (PR 120) für große k: Zwischenstand

Stand 23.12.2026, Claude Opus 5.6. Unfertig. Alles Gleitkomma, nichts behauptet, nichts geprüft.

**Abbruch:** Ein Sicherheitsfilter hat zweimal gestoppt: gleich zu Beginn des Auftrags (gegen 10:41 Uhr) und noch einmal beim Auswerten der Tabelle unten, vor dem nächsten Rechenschritt. Laut Koordinator wird danach nicht weitergearbeitet, bis neu entschieden ist.

**Ansatz:** t wird nur auf einem Teilbaum B mit m Blättern um höchstens 1 verändert, der Rest des Baums ist beliebig. Verlangt sind gleiche Paarzahlen für jeden Zustand des Rests einzeln.
Gerechnet ist der kleinste Wert von (k − 1)·E/c bei k = 20, n = 3k + 3. Ein Wert ≤ 0 widerlegt die Ungleichung für die jeweilige Fassung. Der knappste Nachbarbaum hat den Wert 1.

| B | m | nur gleiches Merkmal | mit Nachbarn | mit Blattpaaren |
|---|---|---|---|---|
| drei Kirschen | 6 | 1,0 | 1,0 | 1,0 |
| drei Kirschen und Viererast | 10 | −0,543 | 1,0 | 1,0 |
| zweimal drei Kirschen | 12 | −0,377 | 0,980 | 1,0 |
| dasselbe und Viererast | 16 | −1,957 | 0,980 | 1,0 |
| ausgeglichen, 16 Blätter | 16 | 0,257 | 1,567 | 1,587 |
| dreimal drei Kirschen | 18 | nicht gerechnet | 0,965 | Zeitgrenze |

**Offen:** ob der Wert mit Blattpaaren bei größeren Teilbäumen unter 1 oder unter 0 fällt. Der zweite Teil des Auftrags (Submodularität) ist nicht begonnen.

Programme: `orb.py` (symmetrische Teilbäume), `cluster.py`, `big.py`. Hilfsdateien `full.py`, `sym.py`. Die Pfade in den Programmen zeigen auf `/tmp/w/regel` und müssen angepasst werden.
