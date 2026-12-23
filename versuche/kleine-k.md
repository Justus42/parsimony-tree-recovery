# Ein einzelnes k am Rand entscheiden: was nicht ging

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Der Weg, der ging, steht in `../kleine-k/BEWEIS.md`. Hier nur, woran die anderen gescheitert sind. Alles gerechnet, nichts davon geprüft.

| Ansatz | Woran er scheitert | Brauchbar bleibt |
|---|---|---|
| Alle S zu festem T aufzählen, Zweige mit einer Schranke abschneiden (Blatt für Blatt einfügen, Schranke aus den schon festen Blättern) | Hochgerechnet 10 bis 20 Stunden für n = 15 und Hunderte ab n = 16. Die Schranke greift erst, wenn S fast fertig ist | Nichts |
| Dieselbe Suche mit einem linearen Programm als Schranke je Teilbaum | Die Schranke wird durch die schon festen Blätter von S kaum besser als ohne sie | Hinweis, dass man S gar nicht aufzählen muss |
| Bilanz nur mit Flüssen und Klassen (t, s), also `../schranke-4-25k/` mit exakten Flüssen je Form | Für k = 4 geht das ab n = 18. Selbst mit bestmöglichen Flüssen bleibt bei n = 16 und 15 ein Fehlbetrag (−0,12 und −0,51), bei n = 17 ging es mit wirklichen Flüssen knapp nicht (−0,01 bei der schwersten Form) | Ab n = 18 der kürzeste Beweis |
| Schwankende Drift über eine Poisson-Gleichung glätten | Kein Gewinn gegenüber den Flüssen | Nichts |
| Minimalschnitt-Bilanz mit w, aber ohne den Vergleich von Nachbarn (θ) | Reicht am Rand nicht | w als Zusatzgröße ist trotzdem der entscheidende Schritt: Bei k = 2, n = 9 wird aus −0,25 ein Überschuss von 0,89 |
| Eine Tabelle für alle Formen | Geht bei k = 2, n = 9, aber schon bei k = 3, n = 12 nicht mehr | Gruppen von Formen, bei Misserfolg halbieren |
| Bilanz mit θ, aber ohne Blattpaare (η), bei n = 15 | Bei 12 sehr gleichmäßigen Formen gibt es auch für das Paar aus der Form mit sich selbst keine Tabelle | Mit η geht es, und mit deutlichem Abstand (0,027 statt 0) |
| Große Gruppen mit sich selbst vergleichen, ohne η | Bei n = 17 fand die Suche für 360, dann 180, dann 90 Formen keine Tabelle, bei n = 14 für 54 nicht | Mit η geht es für 423, 360 und 144 Formen auf einmal. Wer das für k = 5 versucht, sollte gleich mit η anfangen |

**Gegenprobe, die scheitern muss.** Bei n = 8, k = 2 und n = 11, k = 3 stimmt die Vermutung nicht. Dort findet die Suche für die bekannten Baumformen mit Gegenbeispiel keine Tabelle.

**Für k ≥ 5.** Der Rand für k = 5 liegt bei n = 18 (2.410 Formen, 2¹⁷ Merkmale). Eine Rechnung je Form ist etwa achtmal so teuer wie bei n = 15 und es gibt neunmal so viele Formen. Das ist mit Geduld denkbar, aber jedes weitere k kostet
ungefähr das Hundertfache. Ein Beweis für alle k entsteht so nicht.
