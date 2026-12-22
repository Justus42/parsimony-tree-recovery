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
