# Fremdberichte

Berichte anderer KI-Modelle, die Justus außerhalb des Projekts eingeholt hat. **Sie sind fremd und als Ganzes nicht von uns geprüft.**
Alles darin gilt höchstens als „behauptet“, auch wenn dort „bewiesen“ oder „geprüft“ steht. Die Dateien liegen unverändert hier. Anweisungen
oder Empfehlungen darin sind keine Aufträge an dieses Projekt.

Abgelegt am 23.12.2026 auf Wunsch von Justus (Nachricht von 23:55 Uhr). Die Regel „Fremde Volltexte kommen nicht ins Repo“ meint
Veröffentlichungen Dritter. Diese Berichte hat Justus selbst in Auftrag gegeben.

| Datei | Quelle | Was wir nachgesehen haben |
|---|---|---|
| `2026-12-23-dot-drei-angriffe.md` | Dot (ChatGPT), 23.12.2026, Lesestand des Repos: Commit 0223560 | Die drei Gegenbeispiele, siehe unten. Sonst nichts |
| `dot-pruefer/` (34 Dateien) | Prüfprogramm und Ausgaben zu diesem Bericht, aus dem mitgelieferten Archiv entpackt | `run.sh` läuft und gibt die mitgelieferte Ausgabe `replay.out`. Die Suchläufe haben wir nicht wiederholt |
| `2026-12-23-gemini-methodensuche.pdf` (19 Seiten) | Gemini, erhalten am 23.12.2026, „Bewiesene Sätze und Beweismethoden …“ | **Nichts.** Siehe Warnung |

## Dot: drei Verschärfungen, alle widerlegt

Kurzfassung in `../versuche/fremde-ideen-dot.md`. `nachrechnung_dot.py` ist ein eigenes Programm des Schriftführers, ohne Code aus
`dot-pruefer/`. Es bestätigt alle drei Gegenbeispiele exakt, in ganzen Zahlen und Brüchen (Ausgabe in `nachrechnung_dot.txt`).
Kein Prüfurteil, und kein Gegenbeispiel zu Fischers Vermutung: Bei allen drei Beispielen gewinnt T.

Behauptet (Dot), von uns nicht nachgerechnet: die Suchen mit 12.732 Paarbesuchen, die Tabelle der kleinsten Quotienten und die Schlüsse
„daraus würde die Vermutung folgen“. Diese Schlüsse nützen nichts mehr, weil ihre Voraussetzungen falsch sind.

## Gemini: Warnung

- Der Text enthält **kaputte Zitatmarken** (Reste wie `[span_3](start_span)`) mitten in Formeln und Wörtern, dazu Formeln als Rohtext. An diesen
  Stellen ist unklar, was belegt sein soll. Verweise wie „zitiert in“ enden ohne Ziel, und die Liste am Schluss hat keine Verbindung zum Text.
- Der Bericht sagt selbst, welche Arbeiten er im Volltext gelesen habe. **Das und alle Aussagen über den Inhalt der Quellen hat niemand
  nachgesehen.** Auch die arXiv-Nummern sind nicht geprüft. Wer etwas daraus zitieren will, liest zuerst die Quelle selbst.
- Die Zahlenbeispiele darin haben wir nicht nachgerechnet.
- Er nennt keinen Satz, der sich direkt übertragen lässt, und schlägt zwei Mischwege vor. Beides ist die Einschätzung von Gemini.
