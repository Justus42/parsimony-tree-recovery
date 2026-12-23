# Status

Eine Bildschirmseite, führt der Koordinator. Stand 23.12.2026, Stufe 3, Runde 9 von 15 läuft. Voraussetzungen, Belege und Urteile zu jedem Punkt: `STATUS-EINZELHEITEN.md`.

Die Vermutung: Ist n ≥ 3k + 3, dann gewinnt der richtige Baum T gegen jeden anderen Baum (n Blätter, Merkmale mit genau k Änderungen). **Sie ist im Ganzen offen.** Kein Mathematiker hat etwas hier geprüft.

## Geprüft (in Lean, mit Urteil einer frischen Sitzung)

- **Alle Bäume, alle k ≥ 1:** T gewinnt ab n ≥ 4,25k + 12, auch ab n ≥ 5k + 3. Für große k reicht weniger: n ≥ 3,75k + 130, 3,5k + 200 oder 3,25k + 520, besser erst ab k = 237, 252 und 509.
- **Alle Bäume, große k (Satz A):** Zu jedem ε > 0 gewinnt T ab n ≥ (3 + ε)k, sobald k groß genug ist. Wie groß, ist nicht beziffert.
- **Ganzer Bereich n ≥ 3k + 3, aber nur manche Bäume:** gegen Bäume, die durch ein einziges Umhängen entstehen, und gegen Bäume aus denselben höchstens sechs Teilbäumen.
- **Nur Wenn-dann:** Aus jeder der Aussagen D, P\* und J★ folgt die ganze Vermutung. Alle drei sind offen, für kein neues n und k ist damit etwas bewiesen. Neu ist J★ (151, Urteil 153).
- **Zweites Ziel (zufällig gezogene Merkmale):** Satz 1, 2 und 5 in `stichproben/`.

## Behauptet (ohne Lean)

- **k = 4, alle Bäume, ganzer Bereich.** Neu sind n = 15 bis 20, per Computer. Gegengelesen und ganz nachgerechnet, n = 15 auch auf einem zweiten Weg. Für k = 2 und 3 ebenso, dort gibt es auch fremde Ergebnisse.
- **Alle Bäume ab n ≥ 3k + √k,** aber erst ab einem riesigen, nicht bezifferten k. Gegengelesen.
- **Ganzer Bereich für besondere Baumpaare,** gegengelesen: höchstens neun gemeinsame Teilbäume, viele Nachbartausche, getrennte Gruppen von Umbauten. Weitere Klassen nur ab riesigem k oder n.
- **Ein neuer Induktionsschritt (J∃):** Eine Kirsche sind zwei Nachbarblätter von T. Für **mindestens eine** passende Kirsche soll gelten: Entfernt man sie aus beiden Bäumen, wächst der Vorsprung von T, geeignet umgerechnet, nicht. Daraus würde die ganze Vermutung für alle k folgen. Nur dieses „daraus folgt“ ist behauptet und gegengelesen. Dasselbe gilt für J_Σ, wo man die Summe über alle passenden Kirschen nimmt.
- **Die knappste Stufe von P⁺ (Ordnung 1):** gilt für alle Baumpaare ab 9 Blättern. Behauptet, gegengelesen, ohne Lean. Der Induktionsschritt wird damit nur noch ab Ordnung 2 gebraucht. Ein neuer Fall der Vermutung ist das nicht.
- **Zugang über V und M, trägt die ganze Vermutung nicht mehr:** Gelten zwei Aussagen ohne k, V und M, für ein Baumpaar, dann gewinnt T dort für jedes k im Bereich (behauptet, gegengelesen). Für einzelne Paare bleibt das richtig, aber **V ist nicht für alle Paare wahr**, siehe unten.
- **Bei m gemeinsamen Teilbäumen** gewinnt T für n ≥ 3k + 2m − 5, gegengelesen, unabhängig von V.
- **Grenze der Methode für k = 4:** Eine Formel für alle k ließ sich aus den Rechentabellen nicht ablesen. Die einfache Fassung ohne Blattpaare kann nicht für alle Bäume reichen (kurzer Handbeweis, vom Schriftführer gelesen und nachgerechnet, kein Prüfurteil).

## Offen

- Der Bereich ab k = 5 von n = 3k + 3 bis unter die geprüften Schranken. Bei k = 4 fehlt der Lean-Beweis, er ist derzeit zu rechenaufwendig.
- Die Hilfsaussagen D, P\* und P⁺, aus denen die ganze Vermutung folgen würde (bei P⁺ ist auch das nur behauptet). Zur Vermutung ist im Bereich n ≥ 3k + 3 kein Gegenbeispiel bekannt, zu den Hilfsaussagen auch nicht, bis auf ein ausgenommenes Paar mit acht Blättern bei P\* und P⁺.
- M: vermutet. M sagt, dass der Schwerpunkt des Vorsprungs weit genug oben liegt. Hält M mit etwas Abstand, folgt die Vermutung für alle k ab einer riesigen, nicht bezifferten Zahl (nur behauptet). Kein Gegenbeispiel bis auf das ausgenommene Paar mit acht Blättern, bis 11 Blätter alle Paare gerechnet.
- **V ist widerlegt:** Gegenbeispiel mit 20 Blättern, exakt gezählt, vom Schriftführer mit eigenem Programm bestätigt. Auch die schwächere Fassung mit Exponent 2n fällt, bei 28 Blättern. Für Fischers Vermutung ist das **kein** Gegenbeispiel.
- J★: Im Bereich n ≥ 3k + 3 darf man **jede** Kirsche von T entfernen, ohne dass der Vorsprung zu klein wird. Daraus würde die ganze Vermutung für alle k folgen, dieses „daraus folgt“ ist geprüft (siehe oben). Es genügt sogar **eine** geeignete Kirsche je Baumpaar. J★ selbst ist vermutet. Kein Gegenbeispiel: bis 10 Blätter alle Paare exakt, mit 11 Blättern alle Paare in Gleitkomma, darüber nur Suchen. Ein Beweis gelang nicht.
- N (Rauschweg): Würfelt man einen Teil der Blattfarben neu aus, soll der Vorsprung von T umso größer sein, je weniger man auswürfelt. **Widerlegt**, auch dort, wo N gebraucht würde: Paar mit 33 Blättern und k = 10, exakt gezählt, vom Schriftführer mit eigenem Programm bestätigt. Der Weg ist aufgegeben. Für Fischers Vermutung ist das **kein** Gegenbeispiel.
- K (Teilbaum-Fassung): T soll auch dann mindestens gleich gut sein, wenn man nur die Blätter eines Teilbaums von T sieht und den Rest auswürfelt. Vermutet, verlangt mehr als „mindestens gleich gut“ in der Vermutung. Kein Verstoß bei 7 bis 9 Blättern, darüber nur Suchen. Ein Gegenspieler greift K gerade an.
- J∃ und J_Σ selbst: vermutet. Ein Gegenspieler fand kein Gegenbeispiel, bis 12 Blätter für alle Paare gerechnet, ab 15 Blättern nur in Stichproben. Dass diese Fassung für **jede** Kirsche gilt, ist widerlegt. Sie verlangt alle Stufen ohne Bereichsgrenze. J★ verlangt nur n ≥ 3k + 3 und ist davon nicht betroffen. Offen ist auch die verwandte Ungleichung (E), die über bestimmte Kirschen von T mittelt. Aus ihr würde P⁺ folgen, wenn zwei noch fehlende Schritte gelingen.
- Ob die Methode für k = 4 für jedes k reicht. Dafür würde eine einzige Ungleichung genügen. Sie ist weder bewiesen noch widerlegt. Nutzt man zusätzlich eine Eigenschaft, die jeder Baum hat (Submodularität), genügen vielleicht schon direkte Nachbarn (Vermutung U, nur Gleitkomma).

## Nächster Schritt

- **Runde 9 läuft** seit 23.12.2026, 16:42 Uhr, spätestens bis 22:42 Uhr, als Ideenrunde. Sechs Aufträge bisher. Fertig: N ist widerlegt, und „aus J★ folgt die Vermutung“ ist in Lean geprüft. Es laufen: Ideen für J★ oder die ganze Vermutung (nach einem Filterabbruch mit Opus 5.5) und ein Gegenspieler zu K.
- **Offene Frage an Justus:** Der neue Lean-Satz ist nur ein Wenn-dann-Satz, die Vermutung ist damit nicht bewiesen. Zählt er allein als geprüfter Fortschritt der Runde? Das entscheidet Justus.
- Runde 8 ist zu Ende (zehn Aufträge, kein geprüfter Baustein). V ist gefallen, Beweise von M und J★ gelangen nicht. Neu waren die Vermutungen J★ (offen) und N (inzwischen widerlegt). M allein führt nicht mehr zur ganzen Vermutung.
- Vorgabe von Justus vom 23.12.2026: weiter an der ganzen Vermutung, auch auf unwahrscheinlichen Wegen, aber keine Sonderfälle mehr ohne erkennbaren Nutzen für alle k. Eine Runde hat höchstens 10 Aufträge oder 6 Stunden.
- Runden ohne geprüften Fortschritt: **3 von höchstens 4.** Bringt auch Runde 9 keinen, hält das Projekt nach Protokoll an, und Justus bekommt einen Bericht.
