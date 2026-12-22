# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Stufe:** 3, das Hauptziel. Stufe 0 erfüllt, Prüfung in Stufe 2 bestanden (`pruefungen/vu-le-global-flips.md`).
- **Runden:** 3 von 15 abgeschlossen. Runde 4 läuft seit 20:37 Uhr: Lean-Beweis für Satz A (fertig und geprüft), ein Beweiser für das Umhängen eines Teilbaums (behauptet, siehe unten), ein Gegenspieler dazu. Der Beweiser greift noch in dieser Runde Behauptung D an: Jeder falsche Baum lässt sich durch ein Umhängen verbessern.
- **Runden ohne geprüften Fortschritt:** 1 von höchstens 4 (Runde 3).
- **Geprüft:**
  - **Satz 1: T gewinnt gegen alle Bäume für alle k ≥ 1 und n ≥ 5k + 3.** Lean-Beweis in `lean/`, Urteil in `pruefungen/pr-015.md` zu Commit `32ac7d6`. Seitdem kamen in `lean/` nur neue Dateien, Importe und ein README-Abschnitt dazu.
  - **Satz A: Zu jedem ε > 0 gibt es ein K(ε), so dass T für alle k ≥ K(ε) und n ≥ (3 + ε)k gegen alle Bäume gewinnt.** Lean-Satz `PhyloTree.exists_isUniqueMPTree` in `lean/Parsimony/LargeK.lean`, Commit `e452f5f`, Urteil in `pruefungen/pr-028.md`. Der Ordner `lean/` auf main entspricht diesem Commit. **K(ε) ist nicht beziffert, für ein festes k folgt nichts.** Nach unserer Suche kein Vorläufer gefunden, Steels Dissertation von 1989 nicht eingesehen (`literatur/2026-12-22-literaturwache-3k-eps.md`).
  - k = 1 ab n = 2 (`pruefungen/pr-009.md`). Bekannt seit Fischer 2019, dient als Kontrolle.
- **Behauptet, nur Papierbeweis gegengelesen:**
  - Teilfall im ganzen Bereich n ≥ 3k + 3: T gewinnt gegen jeden Baum, der aus höchstens fünf gemeinsamen Teilbäumen anders zusammengesetzt ist (`nachbarweg/BEWEIS.md`, Urteil in `pruefungen/pr-023.md`). Der Fall mit vier (Nachbarbäume) ist im Kern Vu-Les Beweis.
  - Einmaliges Umhängen, ganzer Bereich n ≥ 3k + 3: T gewinnt gegen jeden Baum, der durch Umhängen **eines einzigen** Teilbaums entsteht (`umhaengen/BEWEIS.md`). Rechnergestützt. Eine frische Sitzung hat Text und Rechnung geprüft und keine Lücke gefunden (`pruefungen/pr-027.md`). Ein Lean-Beweis fehlt.
  - Satz 2: für große k schon nahe n = 4k (`schranke-5k/BEWEIS.md`, Urteil in `pruefungen/pr-010.md`). Nicht in Lean.
  - Vu-Les eigener Beweis für 3n ≥ 25k + 1 (fremdes Ergebnis). Die Aussage selbst folgt inzwischen aus Satz 1.
- **Offen:** 3k + 3 ≤ n < 5k + 3 ab k = 4. Dort ist kein Gegenbeispiel gefunden (`gegensuche/BERICHT.md` und `grosse-k/BERICHT.md`, nur Rechnung). Für k = 2 und k = 3 gibt es fremde Ergebnisse (`literatur/`).
