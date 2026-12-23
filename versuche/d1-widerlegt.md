# D₁ (ein Block an seinen Platz in T oder einen Knoten daneben) ist falsch

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler Runde 6. Exakt gerechnet, kein Mathematiker hat geprüft. Paare, Zahlen und Programme in `d1-angriff/BERICHT.md`. Überall n = 3k + 3.

- **Gefallen:** D₁ aus `behauptung-d-mittel.md`, für jedes k von 6 bis 31. Kleinstes Beispiel bei (21, 6) mit elf Blöcken. Der Effekt wird mit k nicht schwächer.
- **Gefallen:** dieselbe Regel mit *jeder* Stelle, die es in S − B und T − B gibt, für k = 9 bis 14.
- **Grund:** T ist eine lange Kette mit einem kleinen Baum an jedem Ende. In S sind beide Enden auf derselben Seite miteinander vermischt. Einen einzelnen Block zurückzuhängen zerreißt dort mehr, als es richtet.
- **Hält bisher, aber knapp:** ein Block an eine beliebige Stelle (kleinster Wert 0,0019) und Behauptung D selbst (0,0092, ab 16 Blöcken dünn gesucht).
- **Für neue Regeln:** Sie müssen größere Teile bewegen oder Schritte erlauben, die S nicht erkennbar näher an T bringen. Schneller Test: `python3 frontier.py check` mit den Paaren aus `d1-angriff/gegenbeispiele_d1.txt`.
