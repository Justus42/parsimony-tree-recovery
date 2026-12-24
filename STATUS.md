# Status

Eine Bildschirmseite, führt der Koordinator. Stand 24.12.2026, Stufe 3, nach Runde 12 von 15. **Das Projekt pausiert seit dem 24.12.2026.** Voraussetzungen, Belege und Urteile zu jedem Punkt: `STATUS-EINZELHEITEN.md`.

Die Vermutung: Ist n ≥ 3k + 3, dann gewinnt der richtige Baum T gegen jeden anderen Baum (n Blätter, Merkmale mit genau k Änderungen). **Sie ist im Ganzen offen.** Kein Mathematiker hat etwas hier geprüft.

## Geprüft (in Lean, mit Urteil einer frischen Sitzung)

- **Alle Bäume, alle k ≥ 1:** T gewinnt ab n ≥ 4,25k + 12, auch ab n ≥ 5k + 3. Für große k reicht weniger: n ≥ 3,75k + 130, 3,5k + 200 oder 3,25k + 520, besser erst ab k = 237, 252 und 509.
- **Alle Bäume, große k (Satz A):** Zu jedem ε > 0 gewinnt T ab n ≥ (3 + ε)k, sobald k groß genug ist. Wie groß, ist nicht beziffert.
- **Ganzer Bereich n ≥ 3k + 3, aber nur manche Bäume:** gegen Bäume, die durch ein einziges Umhängen entstehen, und gegen Bäume aus denselben höchstens sechs Teilbäumen.
- **Ganzer Bereich, alle k ≥ 1, aber nur manche Bäume:** Eine Kirsche sind zwei Nachbarblätter von T. Unterscheidet sich S von T nur darin, wo diese zwei Blätter sitzen, und sind sie in S keine Kirsche, dann gewinnt T ab n ≥ 3k + 3. J★ gilt dort auch (170, Urteil 171). Für **alle** Bäume ist damit kein neues n und k bewiesen.
- **Nur Wenn-dann:** Aus jeder der Aussagen D, P\* und J★ folgt die ganze Vermutung. Alle drei sind offen, für kein neues n und k ist damit etwas bewiesen (für J★: 151, Urteil 153).
- **Zweites Ziel (zufällig gezogene Merkmale):** Satz 1, 2 und 5 in `stichproben/`.

## Behauptet (ohne Lean)

- **k = 4, alle Bäume, ganzer Bereich.** Neu sind n = 15 bis 20, per Computer. Gegengelesen und ganz nachgerechnet, n = 15 auch auf einem zweiten Weg. Für k = 2 und 3 ebenso, dort gibt es auch fremde Ergebnisse.
- **Alle Bäume ab n ≥ 3k + √k,** aber erst ab einem riesigen, nicht bezifferten k. Gegengelesen.
- **Ganzer Bereich für besondere Baumpaare,** gegengelesen: höchstens neun gemeinsame Teilbäume, viele Nachbartausche, getrennte Gruppen von Umbauten. Weitere Klassen nur ab riesigem k oder n.
- **Ganzer Bereich n ≥ 3k + 3 für beliebig viele balancierte Viererumbauten ohne Mindestabstand** (aus ((a,b),(c,d)) wird ((a,c),(b,d)) oder ((a,d),(b,c))), nur für Bäume, die sich ausschließlich darin unterscheiden: behauptet (Dot), von einer Begleitsitzung nachgerechnet, nicht unabhängig gegengelesen ([Bericht](fremdberichte/2026-12-24-dot-display-graph-pilot.md)).
- **Ein neuer Induktionsschritt (J∃):** Eine Kirsche sind zwei Nachbarblätter von T. Für **mindestens eine** passende Kirsche soll gelten: Entfernt man sie aus beiden Bäumen, wächst der Vorsprung von T, geeignet umgerechnet, nicht. Daraus würde die ganze Vermutung für alle k folgen. Nur dieses „daraus folgt“ ist behauptet und gegengelesen. Dasselbe gilt für J_Σ, wo man die Summe über alle passenden Kirschen nimmt.
- **Die knappste Stufe von P⁺ (Ordnung 1):** gilt für alle Baumpaare ab 9 Blättern. Behauptet, gegengelesen, ohne Lean. Der Induktionsschritt wird damit nur noch ab Ordnung 2 gebraucht. Ein neuer Fall der Vermutung ist das nicht.
- **Zugang über V und M, trägt die ganze Vermutung nicht mehr:** Gelten zwei Aussagen ohne k, V und M, für ein Baumpaar, dann gewinnt T dort für jedes k im Bereich (behauptet, gegengelesen). Für einzelne Paare bleibt das richtig, aber **V ist nicht für alle Paare wahr**, siehe unten.
- **Bei m gemeinsamen Teilbäumen** gewinnt T für n ≥ 3k + 2m − 5, gegengelesen, unabhängig von V.
- **Grenze der Methode für k = 4:** Eine Formel für alle k ließ sich aus den Rechentabellen nicht ablesen. Die einfache Fassung ohne Blattpaare kann nicht für alle Bäume reichen (kurzer Handbeweis, vom Schriftführer gelesen und nachgerechnet, kein Prüfurteil).

## Offen

- Der Bereich ab k = 5 von n = 3k + 3 bis unter die geprüften Schranken. Bei k = 4 fehlt der Lean-Beweis, er ist derzeit zu rechenaufwendig.
- Die Hilfsaussagen D, P\* und P⁺, aus denen die ganze Vermutung folgen würde (bei P⁺ ist auch das nur behauptet). Zur Vermutung ist im Bereich n ≥ 3k + 3 kein Gegenbeispiel bekannt, zu den Hilfsaussagen auch nicht, bis auf ein ausgenommenes Paar mit acht Blättern bei P\* und P⁺.
- M: vermutet. M sagt, dass der Schwerpunkt des Vorsprungs weit genug oben liegt. Hält M mit etwas Abstand, folgt die Vermutung für alle k ab einer riesigen, nicht bezifferten Zahl (nur behauptet). Kein Gegenbeispiel bis auf das ausgenommene Paar mit acht Blättern, bis 11 Blätter alle Paare gerechnet.
- **Widerlegt sind V, N, K und der Dreierschritt,** alles nur Hilfsaussagen. **Keins davon ist ein Gegenbeispiel zu Fischers Vermutung.** Alle Gegenbeispiele sind exakt gezählt und vom Schriftführer mit eigenem Programm bestätigt: V mit 20 Blättern, N (Rauschweg) mit 33, K (Teilbaum-Fassung, wie aufgeschrieben) mit 10 und 15, der Dreierschritt (neu in Runde 10) mit 15. Von K ist nur noch die engere Fassung ab k = 5 ohne Zusatzparameter offen.
- J★: Im Bereich n ≥ 3k + 3 darf man **jede** Kirsche von T entfernen, ohne dass der Vorsprung zu klein wird. Daraus würde die ganze Vermutung für alle k folgen, dieses „daraus folgt“ ist geprüft (siehe oben). Es genügt sogar **eine** geeignete Kirsche je Baumpaar. J★ selbst ist vermutet. Kein Gegenbeispiel: bis 10 Blätter alle Paare exakt, mit 11 Blättern alle Paare in Gleitkomma, darüber nur Suchen. Ein Beweis gelang nur für den Teilfall oben unter „Geprüft“. Offen ist der Fall, dass sich die Bäume auch ohne die Kirsche unterscheiden. Die Rechnung aus dem Teilfall lässt sich dorthin nicht übertragen (177).
- J_S★: wie J★, aber man entfernt eine Kirsche des **falschen** Baums S. Auch daraus würde die ganze Vermutung folgen (nur behauptet). Vermutet, kein Verstoß bis 10 Blätter, darüber nur Suchen.
- M★: ein verwandter Schritt, bei dem man ein einzelnes Blatt entfernt. Vermutet, kein Verstoß gefunden, ein Beweis gelang nicht. M★ ist nicht leichter als J★, eine frühere Zahl dazu war zu günstig. Neu in Runde 11: Aus M★ und einer weiteren offenen Aussage, X½, folgt J★ und damit die ganze Vermutung (nur behauptet, 177). Ein Gegenspieler fand zu beiden keinen Verstoß, suchte aber nur kurz und bis 18 Blätter (179). Gilt M★, dann verlangt X½ an einer Kirsche mehr als J★, leichter wird es damit nicht.
- **JQ und die Q-Aussage** (165). Q zählt mit Gewichten, wie viele Vierergruppen von Blättern S falsch gruppiert. JQ sagt: Entfernt man eine Kirsche, sinkt der Vorsprung von T mindestens um ein Viertel dessen, was Q verliert. Dazu soll Q im Bereich positiv sein. Aus beidem zusammen folgt die ganze Vermutung für alle k (nur behauptet). Beide sind vermutet, ein Gegenspieler fand keinen Verstoß (168), und JQ hält für alle Paare mit 10 Blättern an allen geprüften k (175, nicht ganz nachgerechnet). Bei JQ ist die Luft knapp, 0,2715 statt der verlangten 0,25.
- Vierer-Schranke (166): Der Vorsprung ist mindestens ein fester Bruchteil einer ähnlichen Vierergruppen-Zahl. Mit dem Bruchteil 1/2 widerlegt, mit einem kleineren offen. Der Gegenspieler rät, sie nicht weiterzuverfolgen.
- J∃ und J_Σ selbst: vermutet. Ein Gegenspieler fand kein Gegenbeispiel, bis 12 Blätter für alle Paare gerechnet, ab 15 Blättern nur in Stichproben. Dass diese Fassung für **jede** Kirsche gilt, ist widerlegt. Sie verlangt alle Stufen ohne Bereichsgrenze. J★ verlangt nur n ≥ 3k + 3 und ist davon nicht betroffen. Offen ist auch die verwandte Ungleichung (E), die über bestimmte Kirschen von T mittelt. Aus ihr würde P⁺ folgen, wenn zwei noch fehlende Schritte gelingen.
- **Aus der Ideenrunde:** Vier neue Hilfsaussagen sind vermutet, ohne Gegenbeispiel und ohne Beweisansatz: C½ (183), Brücke mit kleinem festem Bruchteil (181), Flächen-Systeme (184) und BV (185). Aus den ersten drei würde die ganze Vermutung folgen, aus BV am Rand n = 3k + 3 nur „mindestens gleich gut“ (alles nur behauptet). **Widerlegt durch Rechnung** ist der Paarfluss (182): Gegenbeispiel mit 228 Blättern (188), vom Schriftführer exakt nachgerechnet, kein Gegenbeispiel zur Vermutung.
- Ob die Methode für k = 4 für jedes k reicht. Dafür würde eine einzige Ungleichung genügen. Sie ist weder bewiesen noch widerlegt. Nutzt man zusätzlich eine Eigenschaft, die jeder Baum hat (Submodularität), genügen vielleicht schon direkte Nachbarn (Vermutung U, nur Gleitkomma).

## Nächster Schritt

- **Pause.** Vorgabe von Justus vom 23.12.2026: „Bleibt kein Weg übrig, pausiert das Projekt.“ Der Skeptiker nannte am Ende der Ideenrunde keinen Weg, der einen Beweisversuch wert ist (191). Es läuft kein Auftrag. **Weiter geht es erst, wenn Justus es sagt.**
- **Vor jeder neuen Idee:** die vier Prüffragen in [`ideenrunde/8-skeptiker.md`, Abschnitt 7](ideenrunde/8-skeptiker.md#7-empfehlung). Sie sieben schnell aus, woran die Ideen hier immer wieder gescheitert sind.
- **Runde 12, Ideenrunde** (23.12.2026, 22:48 Uhr, bis 24.12.2026, 2:05 Uhr, acht Aufträge): Paarfluss widerlegt, die vier übrigen Ideen weder widerlegt noch ausgewählt. Gezielte Suche nach einem Gegenbeispiel zur Vermutung selbst bei 18, 21 und 24 Blättern: keins gefunden (190), das ist kein Beleg für sie. Drei Ideen von Dot (ChatGPT) sind ebenfalls widerlegt (187).
- **Was von den älteren Wegen übrig ist:** J★, J_S★, JQ, M, M★ und X½ sind offen. V, N, K (wie aufgeschrieben) und der Dreierschritt sind gefallen.
- Runden ohne geprüften Fortschritt: **4 von höchstens 4** (Runden 3, 7, 8 und 11). Runde 12 zählt als Ideenrunde nicht mit, wohl aber zu den 15 Runden. Eine weitere Beweisrunde braucht die Zustimmung von Justus.
