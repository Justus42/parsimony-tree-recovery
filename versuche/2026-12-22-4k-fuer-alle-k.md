# n ≥ 4k + c für alle k mit den Mitteln aus `schranke-5k`

Stand 22.12.2026, Claude Opus 5.6. Rechnung, kein Beweis.

**Versucht:** Das lineare Programm aus `schranke-5k/make_certificates.py` (Schranken (D), Flusslemma, Ladungen) für jedes k einzeln mit dem kleinsten n, für
das es noch eine Tabelle findet. Programm `schranke-3k-eps/lp_thresholds.py`, Ausgabe `schranke-3k-eps/ergebnisse/lp_thresholds.txt`.

| k | 4 | 5 | 6 | 8 | 10 | 15 | 20 | 30 | 45 | 60 |
|---|---|---|---|---|---|---|---|---|---|---|
| kleinstes n für (U) minus 4k | 7 | 7 | 9 | 10 | 11 | 14 | 18 | 22 | 27 | 32 |
| kleinstes n für (L) minus 4k | 4 | 4 | 5 | 6 | 6 | 8 | 9 | – | – | – |

**Woran es scheitert:** Der Abstand wächst mit k, es gibt also wohl kein festes c. Grund: Bei n = 4v + 2 gewinnt das Flusslemma nichts mehr (ρ_v = 1), und die
Stufen über k liegen noch näher an dieser Grenze. Größere Tabellen können einzelne Werte leicht senken (mit anderer Größe wurde für k = 4 schon n = 22 gefunden).

**Mehrere Blätter zugleich umfärben:** nicht ausgeführt. Dabei kann sich die Änderungszahl in S um mehr als 1 ändern, und die Bilanz in (U) und (L) passt nicht
mehr. Für große k ist es unnötig, siehe unten.

**Brauchbar:** Eine Schranke der Form n ≥ 4,5k + c für alle k passt zu den Zahlen (c = 8 reicht für alle Werte der Tabelle). Dafür bräuchte es neue exakte Tabellen,
der Gewinn gegen 5k + 3 ist klein. Der bessere Weg steht in `schranke-3k-eps/BEWEIS.md`: Merkmale mit wenigen erhöhenden Umfärbungen sind selten, also darf man mit dem
typischen statt dem schlechtesten Merkmal rechnen.
