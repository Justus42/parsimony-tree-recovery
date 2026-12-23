# Ideenrunde: Kirschenschritt mit Kirschen von S, Blockkirschen, M als Landschaft

Stand 23.12.2026, Claude Opus 5.5, Beweiser in Runde 9 (übernommen nach Sicherheitsfilter bei Opus 5.6, Pull Request 150). Ausführlich in `../kirsche-von-s/BERICHT.md`. Nichts gegengelesen.

- **Nicht gelungen:** ein Beweis von J★, M oder einer anderen Aussage, aus der die Vermutung folgt.
- **Übrig (vermutet):** J_S★, derselbe Kirschenschritt wie J★, aber mit einer Kirsche von S. Daraus folgt die Vermutung ebenso (Satz 1 dort, behauptet). Kein Verstoß für alle Paare mit 7 bis 10 Blättern, darüber nur Suchen.
- **Beobachtung:** Kirschen, die nur einer der Bäume hat, haben rund dreimal so viel Luft wie die knappsten Fälle von J★ (**berichtigt am 23.12.2026:** bei großen k nur Kirschen, die nur T hat, siehe `../lageanalyse/BERICHT.md`, Abschnitt 3). Knapp sind gemeinsame Kirschen. Wählt man gemeinsame Kirschen nur notfalls, bleiben Paare übrig, deren Kirschen alle gemeinsam sind, und dort ist es so knapp wie bei J★.
- **Gefallen:** J_S★ ohne Bereichsgrenze (n = 22, Ordnung 1) und mit Bereich 3k + 2 (n = 10, k = 10).
- **Gefallen:** zwei größte gemeinsame Blöcke entfernen, die in S eine Kirsche bilden, damit nie eine gemeinsame Kirsche entfernt wird. Falsch bei n = 9 für einen Block aus zwei Blättern plus ein Blatt, in hohen Ordnungen bei halbzahligem a.
- **Gefallen:** M als Landschaft. Die gewichtete Länge aus M hat schon bei n = 7 lokale Minima S ≠ T unter Nachbartauschen.
- **Gefallen:** den Schritt getrennt nach gleichen und verschiedenen Farben auf der Kirsche von S beweisen. Der Teil mit gleichen Farben ist für sich fast immer negativ.
- **Warum der Beweis fehlt:** Nach einer exakten Formel geht S nur über S − ij und die Stelle der Kirsche ein. Übrig bleibt ein Vorsprung des kleineren Paars mit anderen Gewichten, die von T abhängen und das Vorzeichen wechseln. Darüber sagt die Induktionsannahme nichts. Dieselbe Lücke wie bei J★, mit T und S vertauscht.
