# Unter 4k für alle k: welche Wege nicht weiterführten

Stand 22.12.2026, Runde 6, Claude Opus 5.6. Der Weg, der geklappt hat, steht in `../schranke-3-5k/BEWEIS.md`. Alles hier ist Fließkomma-Rechnung, also Hinweis und kein Beweis.

- **Geglättete Änderungszahl als Ladung.** Es gibt eine Funktion Φ mit Σ_i(Φ(x^i) − Φ(x)) = n − 3t(x) − 2/3 (bis auf einen exponentiell kleinen Term), wobei x^i das Merkmal mit umgefärbtem Blatt i ist (n = 4 bis 13 numerisch bestätigt). Das ersetzt die 4 im Umfärbungslemma im Mittel durch 3. Im linearen Programm für die Bilanz kam trotzdem nur etwa 4k + 6 heraus (k = 6, 10, 20, 40), ohne die alten Flüsse gar keine Lösung. Grund: Φ steigt bei manchen erhöhenden Umfärbungen kaum, und die Ladung lässt sich nicht nach s staffeln, ohne die Nullwechsel mitzubezahlen. Nicht widerlegt, aber es bräuchte neue Schranken für d/t und z/t in allen Bäumen.
- **Zwei Blätter oder ganze Kirschen zugleich umfärben.** Mit angenommenen Idealflüssen läge die Schwelle bei k = 20 bei etwa 3,6k. Ein Lemma, das solche Flüsse für alle Bäume liefert, fehlt. Nicht weiter verfolgt, weil der andere Weg fertig wurde. Für kleine k ist das weiter der Kandidat.
- **Vermutung M** (`../lemma-h/`). Gerechnet nur bis 7 Blöcke, kein Beweisansatz. Allein liefert sie keine Schranke für alle S.
- **Satz A direkt beziffern.** Das Zerschneiden in Stücke kostet zu viel, grob geschätzt K ≥ 10^5. Ersetzt durch das Zähllemma, das ohne Zerschneiden auskommt.
- **Ausnahmen mit einer gemeinsamen Schranke je Zustand zählen** (Tabelle 6 × 3, jeder Eintrag einzeln maximiert). Zu grob: Die Rate wurde positiv (+0,37 je Blatt bei n/k = 3,9). Man muss die fünf Summen eines Teilbaums gemeinsam führen, als Punkt in einer konvexen Menge.
- **Falle:** HiGHS meldete für die Bilanz zuerst „keine Lösung“. In Wahrheit war das Programm unbeschränkt, weil Fluss in Klassen mit t = s laufen durfte. Status der Lösung immer mit ausgeben.
