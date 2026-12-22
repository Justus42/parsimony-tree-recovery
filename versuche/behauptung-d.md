# Behauptung D mit der Integralmethode angreifen

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4. Nur gerechnet, nicht geprüft. Zusammenhang: `sieben-bloecke/BEWEIS.md`, Abschnitt 5.

- **Was sich überträgt:** Die Formel aus `umhaengen/BEWEIS.md` gilt auch für zwei Bäume S, S' mit den Merkmalen eines dritten Baums T. Für eine feste Zahl gemeinsamer Teilbäume (Blöcke) wird daraus eine endliche Rechnung für alle k.
  Damit ist der Vergleich S gegen T bis sieben Blöcke erledigt (Status behauptet).
- **Woran es für alle Bäume scheitert:** Beim Umhängen zerfällt die Zählung in Produkte, die mit jedem Teil kleiner werden. Für allgemeine Paare fehlt so ein Zerfall, und damit eine Schranke, die für alle Blockzahlen auf einmal gilt.
- **D direkt ist der schwerere Weg:** Der Gewinn je Umhängen wird in der Familie „Leiter“ (PR 29) klein, obwohl S weit von T weg ist. Der Abstand S gegen T blieb in allen gerechneten Fällen mindestens so groß wie beim knappsten Nachbarn.
- **Auch keine Hilfe:** Eine Induktion über „mehr Blöcke, mehr Abstand“ trägt nicht. Der kleinste normierte Abstand ist 3,00 (5 Blöcke), 3,47 (6), 2,06 (7), 2,03 (8).
- **Ansatz, der offen bleibt:** Lemma H (dort, Abschnitt 4) schreibt die Summe für alle Baumpaare als (1 − z)·H(z) mit nichtnegativem H. Zu zeigen bliebe, dass die Koeffizienten von H bis k wachsen. Einen gleichmäßigen Beweis dafür habe ich nicht.
