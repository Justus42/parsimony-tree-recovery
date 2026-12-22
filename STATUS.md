# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Stufe:** 3, das Hauptziel. Stufe 0 erfüllt, Prüfung in Stufe 2 bestanden (`pruefungen/vu-le-global-flips.md`).
- **Runden:** 2 von 15 abgeschlossen. Runde 3 läuft seit 19:57 Uhr: zwei Beweiser auf verschiedenen Wegen unter n = 5k, ein Gegenspieler.
- **Runden ohne geprüften Fortschritt:** 0 von höchstens 4.
- **Geprüft:**
  - **Satz 1: T gewinnt gegen alle Bäume für alle k ≥ 1 und n ≥ 5k + 3.** Lean-Beweis in `lean/`, Urteil in `pruefungen/pr-015.md` zu Commit `32ac7d6`. Der Ordner `lean/` auf main entspricht diesem Commit.
  - k = 1 ab n = 2 (`pruefungen/pr-009.md`). Bekannt seit Fischer 2019, dient als Kontrolle.
- **Behauptet, nur Papierbeweis gegengelesen:**
  - Satz 2: für große k schon nahe n = 4k (`schranke-5k/BEWEIS.md`, Urteil in `pruefungen/pr-010.md`). Nicht in Lean.
  - Vu-Les eigener Beweis für 3n ≥ 25k + 1 (fremdes Ergebnis). Die Aussage selbst folgt inzwischen aus Satz 1.
- **Offen:** 3k + 3 ≤ n < 5k + 3 ab k = 4. Dort ist kein Gegenbeispiel gefunden (`gegensuche/BERICHT.md`, nur Rechnung). Für k = 2 und k = 3 gibt es fremde Ergebnisse (`literatur/`).
