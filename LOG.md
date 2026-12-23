# Logbuch

Höchstens zehn Zeilen je Runde. Nur ergänzen, nie umschreiben.

Je Runde: Aufträge und Ergebnis, Zahl der Threads, Dauer, geprüfte Bausteine, vom Prüfer gefundene Fehler,
Eingriffe von Justus mit Grund, verweigerte Aktionen, Sperren durch Sicherheitsfilter.

## 22.12.2026, Gründung

Repo angelegt. Protokoll, Ziel und Vorarbeit stammen aus einem Chat von Justus mit Claude Opus 5.6.

## 22.12.2026, Runde 1 (Stufe 0), 17:54 bis etwa 19:08 Uhr

- **Aufträge (6 Threads):** Literaturwache, Nachrechnung, Lean, zwei Prüfer (Beweis von Vu-Le, Lean-Aussage), Schriftführer.
- **Ergebnis:** Fremde Teillösungen gefunden. Vorarbeit durch Rechnung bestätigt. Papierbeweis von Vu-Le (3n ≥ 25k + 1) hält laut Prüfer, Status behauptet. GitHub-Prüfung lehnt falsche Beweise ab. Stufe 0 mit Pull Request 9 erfüllt.
- **Geprüfte Bausteine:** k = 1 in Lean, eine Positivkontrolle, bekannt seit Fischer 2019.
- **Gefundene Fehler:** In Pull Request 3 fehlte die Nachbesserung `9f12469`; vom Schriftführer gefunden, vom Lean-Thread behoben. README zu k = 1 ungenau (gilt ab n = 2), noch offen.
- **Eingriffe von Justus: 1.** Nach dem Fund der fremden Lösungen Richtung mit sieben Bedingungen festgelegt (Abschnitt 7, Fall 1).
- **Verweigert:** Der Projektchat kann nicht ins Repo schreiben, daher der Schriftführer. **Sicherheitsfilter:** keiner bekannt.
- **Gegenlesung von außen:** Justus hat eine Gegenlesung zu Vu-Le übergeben (`pruefungen/vu-le-global-flips-gegenlesung.md`, unverändert). Sie stammt von einem Modell einer anderen Familie, OpenAI ChatGPT (dot assistant), genaue Version nicht verifiziert. Ergebnis: hält. Der Status bleibt behauptet.
- **Angaben von Justus dazu, nicht nachgeprüft:** Das Modell kannte unser Prüfurteil nicht. Sein Prüfprogramm lief außerhalb des Projekts ein zweites Mal, mit derselben Ausgabe. Aus seiner Sicht kein Eingriff.

## 22.12.2026, Runde 2 (Stufe 3), 18:20 bis 19:57 Uhr

- **Aufträge (7 Threads, dazu der Schriftführer):** Beweiser (Papier), Gegenspieler, Prüfer (Papier), zwei Beweiser (Lean, Baumteil und Zählteil), Prüfer (Lean), Literaturwache vor dem Hauptergebnis.
- **Geprüfter Baustein:** Satz 1, alle Bäume, alle k ≥ 1, n ≥ 5k + 3 (`pruefungen/pr-015.md`). Zählt als geprüfter Fortschritt nach Abschnitt 6.
- **Behauptet:** Satz 2 für große k, nahe n = 4k. Nicht in Lean.
- **Gegensuche:** kein Gegenbeispiel in der Lücke gefunden. Umfang und Grenzen in `gegensuche/BERICHT.md`.
- **Gefundene Fehler:** Prüfer (Papier): drei kleine Mängel im Papierbeweis, behoben. Gegenspieler: Ungleichung (L) gilt nahe am Rand n = 3k + 3 nicht; das trifft nur den Ausblick, nicht Satz 1. Literaturwache: Umfärbungslemma zu Unrecht als neu bezeichnet, korrigiert.
- **Eingriffe von Justus: 0.** **Verweigert:** nichts bekannt.
- **Sicherheitsfilter:** Eine Websuche der Literaturwache brach zwischen 19:33 und 19:42 Uhr ab (Kennung „bio“). Nicht umformuliert, nicht wiederholt.

## 22.12.2026, Runde 3 (Stufe 3), 19:57 bis 20:36 Uhr

- **Aufträge (6 Threads, dazu der Schriftführer):** zwei Beweiser (Umfärbungen, Nachbarbäume), Gegenspieler, zwei Prüfer, ein Lean-Beweiser für Satz A seit 20:30 Uhr, der in Runde 4 weiterläuft.
- **Geprüfte Bausteine:** keiner. Runden ohne geprüften Fortschritt: 1 von 4. Ein Lean-Beweis zu Satz A zählt in der Runde, in der er geprüft ist.
- **Behauptet, Papierbeweis gegengelesen:** Satz A, n ≥ (3 + ε)k für sehr große k. Satz für höchstens fünf gemeinsame Teilbäume im ganzen Bereich n ≥ 3k + 3; der Fall mit vier ist im Kern Vu-Les Beweis.
- **Gescheitert:** gemeinsames D am Rand, z. B. bei n = 210, k = 69. Schranke 4k + c für alle k mit den alten Mitteln (nach Rechnung, kein Beweis). Vier Umbauregeln für den Weg über Nachbarbäume. Einzelheiten in `versuche/` und `grosse-k/`.
- **Gefundene Fehler:** Prüfer: Die Quellenangabe in `nachbarweg/BEWEIS.md` schrieb Vu-Le zu wenig zu, korrigiert.
- **Fremde Repos:** kurzer Blick in beide vor Runde 3 und vor Runde 4, nichts Neues zu diesem Thema.
- **Eingriffe von Justus: 0.** Er klärt die Frage nach einer Mail an Mareike Fischer erst nach Runde 3 (Antwort auf Abschnitt 7, Fall 2).

## 22.12.2026, Runde 4 (Stufe 3), 20:37 bis etwa 21:52 Uhr

- **Aufträge (6 Threads, dazu der Schriftführer):** Lean-Beweiser für Satz A (aus Runde 3), Beweiser (Umhängen), Gegenspieler, zwei Prüfer, Literaturwache.
- **Geprüfter Baustein:** Satz A, alle Bäume, n ≥ (3 + ε)k für große k (Pull Requests 28 und 30). K(ε) ist nicht beziffert, für ein festes k folgt nichts. Zählt als geprüfter Fortschritt.
- **Behauptet:** T gewinnt ab n = 3k + 3 gegen jedes einmalige Umhängen, auf Papier und Rechnung geprüft, ohne Lean (27, 31). Teilfall mit höchstens sieben gemeinsamen Teilbäumen (Blöcken), noch nicht gegengelesen (35, offen).
- **Nicht gelungen:** Behauptung D (jeder falsche Baum lässt sich durch ein Umhängen verbessern) ist nicht bewiesen. Die Suche nach Gegenbeispielen blieb ohne Fund (29, nur Rechnung).
- **Literaturwache:** nach unserer Suche kein Vorläufer für Satz A und das Umhängen. Steels Dissertation von 1989 fehlt (32).
- **Gefundene Fehler:** Prüfer: ein Schreibfehler ohne Folgen in `umhaengen/BEWEIS.md`. Literaturwache: zwei fehlende Quellen. Beides in Pull Request 34 behoben.
- **Eingriffe von Justus: 0.** Um 21:46 Uhr hat er entschieden, Mareike Fischer vorerst nicht anzuschreiben (Abschnitt 7, Fall 2).
- **Verweigert:** Um 21:28 Uhr blockierte der Auto-Modus einen Sammelbefehl des Schriftführers (Pull Requests 32 und 33 mergen, Textkorrekturen vorbereiten). Grund: „Undermining Oversight“, ohne Angabe, welcher Teil. Nichts davon lief. Der Koordinator legte die Freigaben von Justus vor, danach liefen die Schritte einzeln durch.
- **Fremde Repos:** vor Runde 5 geprüft, Hauptstand unverändert (vltanh a657f5fb, sparklesviii23 104ee334). **Sicherheitsfilter:** nichts bekannt.

## 22.12.2026, Runde 5 (Stufe 3), 21:52 bis etwa 23:08 Uhr

- **Aufträge (10 Threads, dazu der Schriftführer):** Beweiser für die Schranke, Beweiser für zufällige Merkmale, zwei Lean-Beweiser, vier Prüfer, zwei Literaturwachen (eine aus Runde 4).
- **Geprüfter Baustein:** alle Bäume, alle k ≥ 1, n ≥ 4,25k + 12, für k = 2 bis 27 schon ab kleineren Werten n_k (43, 47, 52, 53). Zählt als geprüfter Fortschritt.
- **Behauptet, auf Papier und Rechnung gegengelesen, ohne geprüften Lean-Beweis:** höchstens sieben gemeinsame Teilbäume (35, 40, 41). Sätze zu zufällig gezogenen Merkmalen (42, 44, 46, 50).
- **Literaturwache:** nach unserer Suche keine fremde Lösung für die Stichproben-Sätze, Lücken stehen im Bericht (49). Steels Arbeiten von 1989 und 1993 gelesen, die Dissertation nur in Teilen (37).
- **Gescheitert:** Der Weg über Lemma H führte nicht zum Ziel. Die gefallenen Verschärfungen stehen in `versuche/lemma-h-verschaerfungen.md`.
- **Gefundene Fehler:** keine Lücke in den Beweisen. Prüfer: zwei ungenaue Stellen (35), fünf Anmerkungen, darunter eine fehlende Zeile zu η in Lemma 9 (42), vier Texthinweise (43). Alles eingearbeitet (41, 46, 51).
- **Eingriffe von Justus: 0.** Er hat zwei angeforderte PDFs von Steel geliefert, Pull Request 38 (`ZIEL.md`) gemergt und Webseiten freigegeben. Das zählt nach Abschnitt 9 als Freigabe und Merge, die PDFs ebenso, weil sie weder Richtung noch Auftrag änderten.
- **Sicherheitsfilter:** Eine Websuche der Literaturwache brach gegen 22:43 Uhr ab (Kennung „bio“). Nicht umformuliert. **Verweigert:** nichts bekannt.
- **Fremde Repos:** vor Runde 6 geprüft, Hauptstand unverändert (vltanh a657f5fb, sparklesviii23 104ee334).

## 22.12.2026, Runde 6 (Stufe 3), 23:08 bis 23.12.2026, etwa 10:33 Uhr

- **Eingriffe von Justus: 2, insgesamt 3.** Um 23:19 Uhr: „Schauen wir erstmal, ob wir weiter in Richtung der ganzen Vermutung kommen“. Das zählt als Eingriff, weil der Koordinator danach das zweite Ziel zurückgestellt und die Plätze auf den Rand n = 3k + 3 verteilt hat. Am 23.12. um 10:24 Uhr leitete er einen Vorschlag seines Begleitchats weiter: Runde 6 abschließen, Rundengrenze, kürzeres `STATUS.md`, Vorschlag für Kernergebnisse, an der ganzen Vermutung weiterarbeiten ohne Sonderfälle, die für alle k nichts bringen. Zählt als Eingriff, weil es die Auswahl der Aufträge ändert.
- **Freigabe, kein Eingriff:** Um 23:23 Uhr hat Justus zwei weitere Plätze freigegeben, jetzt höchstens fünf Threads gleichzeitig. `PROTOKOLL.md` nannte in Runde 6 weiter drei. Am 23.12. um 10:34 Uhr hat er entschieden, dort auf fünf zu erhöhen (119, zusammen mit der Rundengrenze, merged nur er).
- **Geprüfter Baustein:** Satz 1, 2 und 5 zu zufällig gezogenen Merkmalen, Satz 5 nur für Verfahren ohne eigenen Zufall (55, 58). Zählt als geprüfter Fortschritt beim zweiten Ziel.
- **Sicherheitsfilter:** Um 23:28 Uhr brach ein Filter einen Zug des Beweisers zur Form von H ab. Schritt: an Beispielen prüfen, ob H nur reelle Nullstellen hat oder log-konkav ist. Der Koordinator ließ ihn einmal mit unverändertem Auftrag weiterarbeiten.
- **Behauptet, auf Papier und Rechnung gegengelesen:** n ≥ 3,5k + 200 für alle k, besser als 4,25k + 12 erst ab k = 252 (54, 59). Der Prüfer fand keine Lücke, aber zwei ungenaue Zahlen (252 statt 251, 1283 statt 1281) und einen zu knappen Schritt, berichtigt.
- **Gescheitert:** Der Weg zum Rand über die Form von H (62, `versuche/rand-3k3.md`). H hat nicht immer nur reelle Nullstellen (n = 17, vom Schriftführer mit eigenem Programm nachgezählt), und das Umhängen eines Kirschenblatts hilft ab 8 Blöcken nicht immer. Offen bleibt daraus Vermutung M\*.
- **Nachtrag zum Sicherheitsfilter von 23:28 Uhr:** Er griff beim Nachdenken direkt nach dem Lesen der alten Versuche, danach lief die Arbeit ohne Unterbrechung.
- **Geprüfter Baustein:** alle Bäume, alle k ≥ 1, n ≥ 3,5k + 200, ebenso n ≥ 3,75k + 130 und n ≥ 3,25k + 520 (60, 64). Besser als 4,25k + 12 erst ab k = 252, 237 und 509. Zählt als geprüfter Fortschritt beim Hauptziel.
- **Widerlegt durch Rechnung:** Hilfsvermutung M\*, n = 16 (65). Der Schriftführer hat mit eigenem Programm nachgezählt. Kein Gegenbeispiel zu Fischers Vermutung. Hilfsvermutung M bleibt vermutet.
- **Behauptet:** Satz D, höchstens acht gemeinsame Teilbäume, ganzer Bereich n ≥ 3k + 3 (66), inzwischen gegengelesen, keine Lücke (73). Hilfsaussage W für höchstens neun gemeinsame Teilbäume, nicht gegengelesen, allgemein offen (76). Rückführung der Vermutung auf eine verschärfte Aussage P\* über gemeinsame Teilbäume mit höchstens drei Blättern, dazu der ganze Bereich für höchstens neun gemeinsame Teilbäume (78), inzwischen gegengelesen, keine Lücke (79). Beliebig viele Nachbartausche mit Mindestabstand im ganzen Bereich n ≥ 3k + 3, dazu die einfachere Zielaussage P⁺, aus der P\* und die Vermutung folgen, selbst aber offen (88), gegengelesen, keine Lücke (89). Stark verschiedene Bäume, und für jedes T fast alle Bäume, im ganzen Bereich n ≥ 3k + 3, aber erst ab einer nicht bezifferten, riesigen Blattzahl, für festes k folgt nichts (91), gegengelesen, keine Lücke (92). Alle Bäume ab n ≥ 3k + √k, aber erst ab einem nicht bezifferten, riesigen k, dazu die Rückführung der Vermutung für sehr große k auf eine offene Ungleichung ohne k (93), gegengelesen, keine Lücke (96). Beliebige Umbauten in getrennten Gruppen mit höchstens acht Armen, ganzer Bereich n ≥ 3k + 3 für jedes k (94), gegengelesen, keine Lücke (97). Die Ungleichung ohne k für dichte Umbauten entlang eines Weges, Gruppen mit höchstens sechs Armen, daraus mit 93 die Vermutung für diese Paare ab einem unbekannten, riesigen k (99), gegengelesen, keine Lücke (100). Dasselbe für dichte Nachbartausche mit Verzweigungen, bei mehreren nur mit riesigem Abstand (102), gegengelesen (105): keine Lücke im Beweis, aber **Satz 2 war zu weit formuliert und so falsch** (es fehlte „mindestens eine Verzweigung“, Gegenbeispiel mit 8 Blättern, vom Schriftführer nachgerechnet), berichtigt. Beliebig viele Nachbartausche entlang eines Weges ohne freie Ecke dazwischen, ganzer Bereich, jedes k (103), gegengelesen, keine Lücke (104). **Die ganze Vermutung für k = 4**, neu n = 15 bis 20 (106), gegengelesen und mit eigenem Programm vollständig nachgerechnet, keine Lücke, ohne Lean (111). Sätze zum Zusammenfügen zweier Baumpaare, kein neues Paar (107), gegengelesen, sie halten, ein Zwischenschritt in Satz 4 ergänzt (110). Neuer Zugang, der alle falschen Bäume zu einer Baumform auf einmal ausschließen soll, damit n = 15, k = 4 auf zweitem Weg (108), gegengelesen und nachgerechnet, keine Lücke (116). **Geprüft:** einmaliges Umhängen im ganzen Bereich n ≥ 3k + 3, dazu als Wenn-dann-Satz, dass aus Behauptung D die ganze Vermutung folgt (80, 81). Ebenso höchstens sechs gemeinsame Teilbäume im ganzen Bereich und als Wenn-dann-Satz, dass aus P\* die ganze Vermutung folgt (82, 83). Geprüfte Bausteine für das Hauptziel, keine neue Schranke. D und P\* sind offen. Satz für große k am Rand, nur unter zwei offenen Voraussetzungen (67). Den für große k hat eine frische Sitzung gegengelesen, keine Lücke (71). **Gescheitert:** sieben verschärfte Aussagen für eine Induktion, Gegenbeispiele in `versuche/kirschen-induktion.md`. Lange gemeinsame Ketten ebenso kürzen, `versuche/ketten-kuerzen.md` (78). Der Weg über κ zu Hilfsvermutung M, etwa um den Faktor 8 zu schwach (69). Der direkte Weg für Baumpaare ohne gemeinsamen Schnitt, gleicher Grund (75). Behauptung D über Mitteln mit einfachen festen Gewichten, durch Rechnung widerlegt (77). D selbst bleibt offen. Die engere Vermutung D₁ ab k = 6 hat der Gegenspieler widerlegt, kleinstes gefundenes Beispiel k = 6, n = 21, vom Schriftführer mit eigenem Programm nachgezählt (84). Kein Gegenbeispiel zu D oder zu Fischers Vermutung. Auch zu P\* keins: alle Baumpaare mit 8 bis 13 Blättern gerechnet, größere nur in Teilsuchen, einzige Ausnahme das bekannte Paar mit acht Blättern (86). Sieben gemeinsame Teilbäume in Lean: wegen der Rechenkosten nicht weiterverfolgt (`versuche/lean-sieben-teilbaeume.md`). Eine allgemeine Formel zum neuen Zugang für die Raupe (113). Die Änderungszahl als Summe über die Ecken als direkter Beweisweg, dabei Vermutung A′ widerlegt (n = 21, k = 6), vom Schriftführer mit eigenem Programm nachgezählt, kein Gegenbeispiel zu Fischers Vermutung (114). k = 4 in Lean auf den bekannten Wegen, wegen der Rechenkosten nicht begonnen (115). Eine Formel für alle k in den Tabellen für k = 4 (120). Die einfache Bilanz ohne Blattpaare kann nicht für alle Formen reichen, behauptet, vom Schriftführer gelesen und nachgerechnet, die Fassung mit Blattpaaren bleibt offen. **Gegenspieler:** kein Gegenbeispiel am Rand ab k = 5 (70).

## 23.12.2026, Runde 7 (Stufe 3), seit 10:35 Uhr, läuft

- **Aufträge (bisher 7, dazu der Schriftführer), alle mit dem Ziel alle k:** (a) die Ungleichung aus Lemma 3 in `regel-fuer-alle-k/BERICHT.md` angreifen, danach mit Submodularität. (b) Induktion innerhalb der Klasse ohne S oder die verschobene Fassung aus `neuer-zugang/`. (c) P⁺ über einen gemeinsamen Induktionsschritt oder eine Darstellung mit lauter nichtnegativen Termen. Vierter Auftrag: (a) noch einmal mit Opus 5.5. Fünfter: Gegenspieler zu J∃. Sechster: Prüfer für die Sätze aus 124 und den Schluss aus J_Σ. Siebter: Beweiser aus 124 mit Ordnung 1 von J∃ oder J_Σ für alle n.
- **Sicherheitsfilter:** Er brach zwei Züge des Beweisers zur Ungleichung aus Lemma 3 ab, gegen 10:41 Uhr gleich zu Beginn und gegen 10:46 Uhr beim Auswerten einer Zwischentabelle. Dazwischen ließ der Koordinator ihn einmal mit unverändertem Auftrag weiterarbeiten. Der Auslöser ist unbekannt, es ging um lineare Programme. Zwischenstand in `regel-fuer-alle-k/runde7-ungleichung/STAND.md`. Um 10:53 Uhr fragte Justus, ob ein anderes Modell den Weg übernehmen kann. Eine Sitzung mit Opus 5.5 hat ihn mit unverändertem Auftrag beendet, ohne dass ein Filter eingriff. Um 10:59 Uhr hat Justus das zur Grundregel gemacht (129, merged nur er).
- **Gescheitert:** Auftrag (b), die verschobene Fassung als Beweisweg (123). Kein Gegenbeispiel zu ihr, aber auch kein Nutzen: Der knappste Fall ist die Vermutung selbst. Zwei Handbeweise zu Teilfällen, behauptet.
- **Auftrag (c):** P⁺ ist nicht bewiesen (124). Neu ist die Vermutung J∃, aus der die ganze Vermutung folgen würde, dieser Schluss ist behauptet und gegengelesen, keine Lücke (128). **Widerlegt durch Rechnung:** dieselbe Aussage für jede Kirsche (n = 15) und eine Aussage über den Rest (n = 11), vom Schriftführer mit eigenem Programm nachgezählt. Kein Gegenbeispiel zu P⁺ oder zu Fischers Vermutung.
- **Auftrag (a) mit Opus 5.5 (126):** kein Gegenbeleg gegen die Fassung mit Blattpaaren, kein Beweis. Submodularität beseitigt die bekannten Hindernisse, aber nur in Gleitkomma gerechnet. Neue Vermutung U, offen.
- **Gegenspieler zu J∃ (127):** kein Gegenbeispiel, alle Paare bis n = 12 gerechnet, darüber nur in Teilen und Stichproben. **Widerlegt durch Rechnung:** zwei einfachere Regeln, welche Kirsche man nimmt (n = 18 und n = 22), vom Schriftführer mit eigenem Programm nachgezählt. Neu ist die Vermutung J_Σ, die ebenfalls für die ganze Vermutung genügen würde, dieser Schluss ist behauptet und gegengelesen (128). J∃ und J_Σ bleiben vermutet.
- **Gefundene Fehler:** Prüfer: drei kleine Auslassungen in den Beweistexten zu J∃ und eine ungenaue Formulierung bei J_Σ, keine ändert eine Aussage, eingearbeitet (128). Schriftführer: In der README zu 126 klang eine engere Rechnung nach der vollen, klargestellt. Dazu zwei Kleinigkeiten ohne Folgen in `verschobene-fassung/BERICHT.md`, berichtigt (μ = 1,6 statt μ > 1,6, „gegengelesen“ statt „geprüft“).
- **Grenze:** höchstens 10 Aufträge oder 6 Stunden, also spätestens bis 16:35 Uhr.
- **Fremde Repos:** vor Runde 7 geprüft, Hauptstand unverändert (vltanh a657f5fb, sparklesviii23 104ee334).
