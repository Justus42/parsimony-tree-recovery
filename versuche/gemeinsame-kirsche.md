# T und S gemeinsam um eine Kirsche von T verkleinern

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. Ausführlich in `../gemeinsame-kirsche/BERICHT.md`. Nur Behauptungen und Rechnung, ohne Lean. Der Schluss von J∃ auf die Vermutung ist gegengelesen (`../pruefungen/pr-124.md`), J∃ selbst ist vermutet.

- **Idee:** P⁺ durch Induktion. Entfernt man eine Kirsche von T aus beiden Bäumen, soll kein Koeffizient von F wachsen. Braucht keine gemeinsame Kante.
- **Für jede Kirsche: falsch** bei n = 15 (exakt gezählt), obwohl es für alle Paare mit höchstens acht Blöcken exakt stimmt.
- **Für mindestens eine passende Kirsche (J∃): offen.** Daraus folgte die ganze Vermutung. Ein Beweis fehlt.
- **Vorsprung als Summe nichtnegativer Terme:** Es gibt eine exakte Zerlegung in zwei kleinere Vorsprünge und einen Rest, in dem der Vorsprung nicht mehr vorkommt. Bei 7 und 8 Blättern ist der Rest an mindestens einer Stelle immer nichtnegativ, bei n = 11 nicht mehr.
- **Warum der Beweis hängt:** Man müsste abschätzen, wie oft ein beliebiges S an einer Stelle „unentschieden“ sendet, gewichtet mit den Änderungen von T. Und die Induktionsannahme ist zu schwach, um diese Störung zu bezahlen. Es braucht eine Annahme, nach der der Vorsprung mit der Zahl der Unterschiede wächst.
- **Auch gefallen:** beliebige zwei Blätter statt einer Kirsche (n = 7), gemischte Differenzen über zwei Kirschen (n = 8).
