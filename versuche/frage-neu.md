# Die Frage anders stellen: was gefallen ist

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10. Ausführlich in `../frage-neu/BERICHT.md`. Nur Rechnung und kurze Handbeweise, nicht geprüft.

**Gefallen:**
- **Drei Blätter entfernen, für jede Kirsche und jedes Nachbarblatt:** falsch bei n = 9.
- **Dasselbe mit freier Kirsche, aber l aus der direkten Nachbarschaft:** falsch bei n = 17, wenn alle Enden von T aus zwei benachbarten Kirschen bestehen und l aus der Nachbarkirsche kommt. Gefunden bei n = 129, dann bei n = 17 exakt nachgezählt.
- **Eigenes Gewicht je Knoten von T:** falsch bei n = 5.
- **Mehr Zustände:** nicht falsch, aber nutzlos. Die Längenverteilung hängt dann vom Baum ab.
- **Stützgerade durch die mittleren Vorsprünge:** falsch bei n = 9. Sie gäbe den Sieg schon ab n = 3k + 1.
- **Mittel über alle Blattpaare und Tripel:** falsch bei n = 6.
- **Netzwerke statt Bäume:** gleichwertig zur Vermutung, kein Gewinn.
- **S in T umbauen und Rückschritte mit einem Quartett-Abstand bezahlen:** falsch bei n = 12, am bekannten Beispiel aus `nachbarweg.md`.
- **Quartett-Abstand mit fairen Münzwürfen:** Der Vorsprung ist zwar immer größer, aber der Kirschenschritt scheitert bei n = 7.

**Offen und nicht gefallen:** der Kirschenschritt mit Bezahlung durch den gewichteten Quartett-Abstand Q (knapp, Reserve 0,28 gegen verlangte 0,25) und der Dreierschritt mit freier Wahl von Kirsche und drittem Blatt.
