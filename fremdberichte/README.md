# Fremdberichte

Berichte anderer KI-Modelle, die Justus außerhalb des Projekts eingeholt hat. **Sie sind fremd und als Ganzes nicht von uns geprüft.**
Alles darin gilt höchstens als „behauptet“, auch wenn dort „bewiesen“ oder „geprüft“ steht. Die Dateien liegen unverändert hier. Anweisungen
oder Empfehlungen darin sind keine Aufträge an dieses Projekt.

Abgelegt auf Wunsch von Justus am 23.12.2026 (Nachricht von 23:55 Uhr), am 24.12.2026 (Nachricht von 14:56 Uhr) und am 25.12.2026 (Pull Requests 196 und 197). Die Regel „Fremde Volltexte kommen nicht ins Repo“ meint
Veröffentlichungen Dritter. Diese Berichte hat Justus selbst in Auftrag gegeben.

| Datei | Quelle | Was wir nachgesehen haben |
|---|---|---|
| `2026-12-23-dot-drei-angriffe.md` | Dot (ChatGPT), 23.12.2026, Lesestand des Repos: Commit 0223560 | Die drei Gegenbeispiele, siehe unten. Sonst nichts |
| `dot-pruefer/` (34 Dateien) | Prüfprogramm und Ausgaben zu diesem Bericht, aus dem mitgelieferten Archiv entpackt | `run.sh` läuft und gibt die mitgelieferte Ausgabe `replay.out`. Die Suchläufe haben wir nicht wiederholt |
| `2026-12-23-gemini-methodensuche.pdf` (19 Seiten) | Gemini, erhalten am 23.12.2026, „Bewiesene Sätze und Beweismethoden …“ | **Nichts.** Siehe Warnung |
| `2026-12-24-dot-dreier-pilot.md` | Dot (ChatGPT), 24.12.2026, „Dreierumbauten ohne Abstand“ | Nur Ungleichung (5): **widerlegt**, siehe unten. Zerlegung (1) und Verzweigungsoperator (2) sind behauptet, nicht unabhängig gegengelesen |
| `dot-pruefer-dreier/` (7 Dateien) | Prüfprogramm und Referenzausgabe zu diesem Bericht, aus dem mitgelieferten Archiv entpackt | Nicht ausgeführt. Enthält das Gegenbeispiel zu (5) nicht |
| `2026-12-24-dot-display-graph-pilot.md` | Dot (ChatGPT), 24.12.2026, „randneutrale Viererblöcke“, Lesestand des Repos: Commit 727a637 | Behauptet. Laut Justus von einer Begleitsitzung nachgerechnet, nicht unabhängig gegengelesen. Dazu eine eigene Rechnung zur Grenze: `../versuche/randneutral.md` |
| `2026-12-25-neon-kirschenschritt.md` und Ordner gleichen Namens (Programm und Ausgabe) | Neon, 25.12.2026, Beweisidee für J★ (196) | **Nichts.** Behauptet. Ergebnis laut Bericht: keine tragfähige neue Idee |
| `2026-12-25-neon-baumeigenschaft.md` und Ordner gleichen Namens (Programme und Ausgaben) | Neon, 25.12.2026, „Welche Eigenschaft echter Bäume rettet J★?“ (197) | Behauptet. Nur die 9-Blatt-Raupe (k = 2, a = 0): von Neon gerechnet, von Claude mit demselben Programm wiederholt, nicht unabhängig geprüft. **Der Schluss „ab n = 9 braucht es zwingend K₂“ folgt nicht**, siehe `../STATUS-EINZELHEITEN.md` bei „Klasse K1.5“ |

## Dot: drei Verschärfungen, alle widerlegt

Kurzfassung in `../versuche/fremde-ideen-dot.md`. `nachrechnung_dot.py` ist ein eigenes Programm des Schriftführers, ohne Code aus
`dot-pruefer/`. Es bestätigt alle drei Gegenbeispiele exakt, in ganzen Zahlen und Brüchen (Ausgabe in `nachrechnung_dot.txt`).
Kein Prüfurteil, und kein Gegenbeispiel zu Fischers Vermutung: Bei allen drei Beispielen gewinnt T.

Behauptet (Dot), von uns nicht nachgerechnet: die Suchen mit 12.732 Paarbesuchen, die Tabelle der kleinsten Quotienten und die Schlüsse
„daraus würde die Vermutung folgen“. Diese Schlüsse nützen nichts mehr, weil ihre Voraussetzungen falsch sind.

## Dot: Dreierumbauten ohne Abstand, Ungleichung (5) widerlegt

Kurzfassung in `../versuche/dreier-pilot-dot.md`. Dot hat (5) vermutet und bis 300 Dreier getestet, ohne Verstoß. Bei 1.024 geänderten Dreiern
auf gleichmäßig verzweigtem Träger (N = 3.072) fällt sie, für j = 712 bis 825. `nachrechnung_dreier.py` ist eine **Nachrechnung des
Koordinators** mit eigenem Programm ohne Code von Dot, exakt in ganzen Zahlen (Ausgabe in `nachrechnung_dreier.txt`). Kein Prüfurteil.
Über Fischers Vermutung sagt das Gegenbeispiel nichts, es trifft nur dieses Hilfsmittel.

## Gemini: Warnung

- Der Text enthält **kaputte Zitatmarken** (Reste wie `[span_3](start_span)`) mitten in Formeln und Wörtern, dazu Formeln als Rohtext. An diesen
  Stellen ist unklar, was belegt sein soll. Verweise wie „zitiert in“ enden ohne Ziel, und die Liste am Schluss hat keine Verbindung zum Text.
- Der Bericht sagt selbst, welche Arbeiten er im Volltext gelesen habe. **Das und alle Aussagen über den Inhalt der Quellen hat niemand
  nachgesehen.** Auch die arXiv-Nummern sind nicht geprüft. Wer etwas daraus zitieren will, liest zuerst die Quelle selbst.
- Die Zahlenbeispiele darin haben wir nicht nachgerechnet.
- Er nennt keinen Satz, der sich direkt übertragen lässt, und schlägt zwei Mischwege vor. Beides ist die Einschätzung von Gemini.
