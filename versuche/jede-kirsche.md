# Beweis des Kirschenschritts für alle Ordnungen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. Ausführlich in `../jede-kirsche/BERICHT.md`. Nicht gegengelesen.

- **Nicht gelungen:** ein Beweis des Kirschenschritts. Übrig ist eine einfachere Zielaussage J★ (vermutet): Im Bereich n + 2a ≥ 3k + 3 gilt der Schritt für **jede** Kirsche.
- **Gescheitert:** j in S erst neben i hängen, dann beide entfernen. Falsch bei n = 13, für beide Richtungen zugleich.
- **Gescheitert:** Der Gewinn selbst wächst beim Entfernen einer zweiten Kirsche. Falsch, bei n = 9 passt manchmal keine zweite Kirsche.
- **Gescheitert:** Vorsprung als Integral über einen Winkel, dann Ungleichung an jeder Stelle (Momentenmethode). Bis 45° richtig für n ≤ 9, für sehr große Bäume mit vielen Umbauten falsch (Gleitkomma).
- **Gescheitert:** Ungleichung (E) aus Pull Request 134 mit 3/2 statt 2 ab Ordnung 2. In Ordnung 3 ist das Verhältnis bei n = 100 schon −0,84.
- **Warum der Beweis fehlt:** Ein Glied koppelt die beiden Stellen, an denen i und j in S hängen. Es kommt in keinem kleineren Paar vor, die Induktionsannahme sagt darüber nichts.
- **Brauchbar:** die Rückführung J★ ⇒ ganze Vermutung ohne Wahl der Kirsche, und die exakte Formel für das Entfernen eines Blatts (Lemma 1).
