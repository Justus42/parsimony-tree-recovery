# Freie Ideensuche: sechs Ansätze, die gefallen sind

Stand 23.12.2026, KI-Sitzung (Claude Code) im Auftrag von Justus. Nicht gegengelesen, kein Mathematiker hat geprüft. Ausführlich in
`../freie-ideensuche/BERICHT.md`, nachzurechnen mit `../freie-ideensuche/check_killed.py`. Kein Gegenbeispiel zu Fischers Vermutung.

- **Gleichverteilung getrennt nach der Zahl der Blätter einer Farbe.** Hätte Lemma H in jeder Farbklasse geliefert. Falsch bei n = 6:
  Färbungen mit zwei Blättern einer Farbe und einer Änderung zählen Kirschen, und deren Zahl hängt vom Baum ab.
- **Symmetrie der gemeinsamen Verteilung von l(x,T) und l(x,S).** Falsch bei n = 7. Δ(T,S) und Δ(S,T) sind verschieden.
- **S fest, den Gewichtsbaum T durch Nachbartausche verbessern.** Die Formel dafür ist exakt und hübsch (Bericht, U4), aber es gibt
  viele Bäume T ≠ S ohne besseren Nachbarn: 492 bis 640 bei (8,1), 174 bis 378 bei (9,2). *Grund:* derselbe wie bei D₁, einzelne Schritte
  gehen in die falsche Richtung.
- **Kegel aller Vorsprungs-Polynome.** Die Vermutung ist linear in Δ, es genügten also die Extremstrahlen. Bei n = 9 sind das acht Paare,
  darunter solche mit 7, 8 und 9 gemeinsamen Teilbäumen. Einfache Paare spannen den Kegel nicht auf, die Facetten zeigen kein Muster.
- **Mittel der beiden „Reparaturen“ einer Kirsche von T in S.** Hält in rund 4.000 Zufallsfällen bis n = 12, falsch bei n = 11 am Beispiel
  aus `../j-unendlich/BERICHT.md`: Liegen die zwei Blätter in S drei Kanten auseinander, sind beide Reparaturen derselbe Baum.
- **h geteilt durch die Koeffizienten von (1+2z)^{(n−5)/2} ist log-konkav.** Falsch bei n = 11.

**Brauchbar bleibt:** die Umformungen U1 bis U5 und die Vermutung BV im Bericht. BV enthält die Vermutung und hält bisher, schließt die
Induktion aber nicht. *Grund:* Jede Aussage mit einer Bereichsgrenze j ≤ n/3 + c verlässt beim Schritt von n nach n − 1 ihren Bereich.
Eine Induktionsannahme muss für alle Stufen gelten und das Paar mit gemeinsamem Blatt mit dem Paar ohne verbinden (M★, J★).
