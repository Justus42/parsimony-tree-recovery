# Status

Eine Bildschirmseite. Führt der Koordinator. Stand 22.12.2026.

- **Stufe:** 3, das Hauptziel. Stufe 0 erfüllt, Prüfung in Stufe 2 bestanden (`pruefungen/vu-le-global-flips.md`).
- **Runden:** 4 von 15 abgeschlossen. Runde 5 läuft seit 21:52 Uhr: ein Lean-Beweis der neuen Schranke n ≥ 4,25k + 12, ein Beweiser für eine Schranke unter 4k, eine Literaturwache zum zweiten Ziel.
- **Runden ohne geprüften Fortschritt:** 1 von höchstens 4 (Runde 3). Runde 4 hatte geprüften Fortschritt (Satz A).
- **Geprüft:**
  - **Satz 1: T gewinnt gegen alle Bäume für alle k ≥ 1 und n ≥ 5k + 3.** Lean-Beweis in `lean/`, Urteil in `pruefungen/pr-015.md` zu Commit `32ac7d6`. Seitdem kamen in `lean/` nur neue Dateien, Importe und ein README-Abschnitt dazu.
  - **Satz A: Zu jedem ε > 0 gibt es ein K(ε), so dass T für alle k ≥ K(ε) und n ≥ (3 + ε)k gegen alle Bäume gewinnt.** Lean-Satz `PhyloTree.exists_isUniqueMPTree` in `lean/Parsimony/LargeK.lean`, Commit `e452f5f`, Urteil in `pruefungen/pr-028.md`. Der Ordner `lean/` auf main entspricht diesem Commit. **K(ε) ist nicht beziffert, für ein festes k folgt nichts.** Nach unserer Suche kein Vorläufer gefunden, auch nicht bei Steel: Arbeit von 1993 ganz gelesen, Dissertation von 1989 nur in den einschlägigen Kapiteln, der Rest nach Stichworten bei schlechter Texterkennung. MathSciNet und Google Scholar sind nicht durchsucht (`literatur/2026-12-22-literaturwache-3k-eps.md`, Abschnitt 2a).
  - k = 1 ab n = 2 (`pruefungen/pr-009.md`). Bekannt seit Fischer 2019, dient als Kontrolle.
- **Behauptet, Papierbeweis gegengelesen, soweit nicht anders vermerkt:**
  - **Neue Schranke: T gewinnt gegen alle Bäume für alle k ≥ 1 und n ≥ 4,25k + 12**, für k = 2 bis 27 schon früher, etwa k = 4 ab n = 21 (`schranke-4-25k/BEWEIS.md`). Rechnergestützt. Von einer frischen Sitzung auf Papier und Rechnung geprüft, keine Lücke gefunden (`pruefungen/pr-043.md`). Der Lean-Beweis läuft. Die beste geprüfte Schranke für jedes k bleibt n ≥ 5k + 3.
  - Teilfall im ganzen Bereich n ≥ 3k + 3: T gewinnt gegen jeden Baum, der aus höchstens fünf gemeinsamen Teilbäumen anders zusammengesetzt ist (`nachbarweg/BEWEIS.md`, Urteil in `pruefungen/pr-023.md`). Der Fall mit vier (Nachbarbäume) ist im Kern Vu-Les Beweis.
  - Einmaliges Umhängen, ganzer Bereich n ≥ 3k + 3: T gewinnt gegen jeden Baum, der durch Umhängen **eines einzigen** Teilbaums entsteht (`umhaengen/BEWEIS.md`). Rechnergestützt. Eine frische Sitzung hat Text und Rechnung geprüft und keine Lücke gefunden (`pruefungen/pr-027.md`). Ein Lean-Beweis fehlt.
  - Derselbe Teilfall mit höchstens sieben gemeinsamen Teilbäumen: T gewinnt ab n = 3k + 3 (`sieben-bloecke/BEWEIS.md`). Rechnergestützt. Von einer frischen Sitzung auf Papier und Rechnung geprüft, keine Lücke gefunden (`pruefungen/pr-035.md`), ohne Lean.
  - **Zweites Ziel, teilweise beantwortet:** Wie viele zufällig aus A_k(T) gezogene Merkmale reichen, damit T mit hoher Wahrscheinlichkeit gewinnt (`stichproben/BEWEIS.md`)? Von einer frischen Sitzung auf Papier und Rechnung geprüft, keine Lücke gefunden (`pruefungen/pr-042.md`), ohne Lean.
    - k = 1: exakte Formel (Satz 1 dort). Festes k und großes n: Ordnung n·ln n, bis auf einen Faktor, der von k abhängt (Satz 2 und 4 dort).
    - k zwischen n/K und n/(3 + ε), n groß: Ordnung ln n, Faktor nicht beziffert (Satz 3 und 5 dort). **Satz 3 steht unter der Voraussetzung der Ungleichungen (U) und (L), die es nur als Papierbeweis gibt.**
    - Offen: der Bereich, in dem k wächst und k/n gegen 0 geht. Ob die Ergebnisse neu sind, ist noch nicht gründlich gesucht.
  - Satz 2: für große k schon nahe n = 4k (`schranke-5k/BEWEIS.md`, Urteil in `pruefungen/pr-010.md`). Nicht in Lean.
  - Vu-Les eigener Beweis für 3n ≥ 25k + 1 (fremdes Ergebnis). Die Aussage selbst folgt inzwischen aus Satz 1.
- **Offen:** 3k + 3 ≤ n < 5k + 3 ab k = 4. Wird die neue Schranke geprüft, schrumpft dieser Bereich, für k = 4 von n = 15 bis 22 auf n = 15 bis 20. Dort ist kein Gegenbeispiel gefunden (`gegensuche/BERICHT.md` und `grosse-k/BERICHT.md`, nur Rechnung). Für k = 2 und k = 3 gibt es fremde Ergebnisse (`literatur/`). Auch Behauptung D ist offen: Jeder falsche Baum lässt sich durch ein Umhängen verbessern. Auch dazu fand die Suche kein Gegenbeispiel (`umhaengen-suche/BERICHT.md`, nur Rechnung).
