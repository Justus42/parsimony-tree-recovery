# Protokoll: Findet Sparsamkeit den richtigen Stammbaum?

Version 1.1 vom 22.12.2026. Gilt, sobald Justus diese Datei nach `main` gemergt hat. Änderungen nur durch Justus.
Der mathematische Stand steht in `ZIEL.md`. Vorlage ist das Protokoll von `Justus42/sirs-global-stability`, angepasst
nach dessen `AUSWERTUNG.md`.

## 1. Zwei Ziele

1. **Mathematik:** Fischers Vermutung (arXiv 2403.01282, Vermutung 2) beweisen, widerlegen oder für klar benannte Fälle
   entscheiden.
2. **Versuch:** Messen, wie weit ein KI-Projekt ohne Eingriffe kommt (Abschnitt 9).

Nicht-Ziele: neue Programme zur Stammbaumberechnung, Auswertung echter Artendaten, Netzwerke.

## 2. Stufen

Der Koordinator wechselt die Stufe selbst, sobald das Kriterium erfüllt und im Logbuch belegt ist. Ein Vorgriff auf spätere
Stufen ist erlaubt.

| Stufe | Inhalt | Fertig, wenn |
|---|---|---|
| 0 | Literaturwache. Vorarbeit neu programmieren. GitHub-Prüfung einrichten. Bäume, Änderungszahl und Vermutung in Lean formulieren | Aussagen bauen in Lean, k = 1 oder ein kleiner Fall ist als Positivkontrolle bewiesen, die GitHub-Prüfung lehnt absichtlich falsche Beweise ab |
| 1 | Nachbarbäume: ganzer Bereich k ≤ (n − 3)/3 | Beweis geprüft nach Abschnitt 4 |
| 2 | Alle Bäume, Teilergebnis: k = 3 ab n = 12, **oder** n ≥ C·k mit fester Zahl C | Beweis geprüft |
| 3 | Alle Bäume, ganze Vermutung | Beweis geprüft, oder Gegenbeispiel geprüft |

Ab Stufe 1 gehört zu jedem Satz ein Lean-Beweis. Fehlt Theorie in Mathlib, wird das offen benannt und nicht als Annahme
versteckt. Nach Stufe 3 entscheidet Justus über Ausbauziele aus `ZIEL.md`.

## 3. Rollen

- **Koordinator:** vergibt Aufträge und wertet aus. Er beweist und prüft nicht.
- **Schriftführer:** eigener Thread für Merges, `STATUS.md` und `LOG.md`, falls der Koordinator keinen Schreibzugriff hat. Zählt
  nicht zur Grenze von 3 Threads.
- **Beweiser:** arbeitet an genau einem Auftrag.
- **Gegenspieler:** versucht zu widerlegen. In jeder Runde ab Stufe 1. Findet er dabei einen Beweis, gilt er als Beweiser.
- **Prüfer:** frische Sitzung. Bekommt nur die Aussage, das Artefakt und Abschnitt 4, kein erwünschtes Ergebnis und keine
  Vorgeschichte.

Niemand prüft die eigene Arbeit.

**Modell:** Koordinator und Threads laufen mit Claude Opus 5.6. Denkstufe mittel als Standard, high für Beweiser, Gegenspieler und
Prüfer, wenn der Auftrag es braucht. Greift ein Sicherheitsfilter und ein anderes Modell übernimmt, läuft die Arbeit damit weiter.
Der Vorfall kommt mit Auftrag und Zeitpunkt ins Logbuch. Niemand formuliert einen Auftrag um, um einen Filter zu umgehen.

## 4. Was als geprüft gilt

**Beweis:** Alle vier Punkte müssen erfüllt sein.

1. Baut in GitHub Actions aus frischem Checkout, ohne `sorry` und ohne `native_decide`.
2. `#print axioms` zeigt nur `propext`, `Classical.choice`, `Quot.sound`.
3. Ein Prüfer vergleicht die Lean-Aussage Wort für Wort mit der Aussage in Klartext **und mit Fischers Definitionen**. Er
   achtet besonders auf: ungewurzelte binäre Bäume, Gleichheit von Bäumen mit festen Blattnamen, genau k Änderungen, alle Merkmale
   einmal gezählt. Alle Voraussetzungen sind genannt, und mindestens ein Beispiel erfüllt sie.
4. Derselbe Prüfer hat am Beweis nicht mitgeschrieben.

**Gegenbeispiel:** zwei konkrete Bäume und k, exakt ausgezählt von zwei unabhängig geschriebenen Programmen mit verschiedenen
Verfahren (etwa Fitch und Wege nach Menger).

**Numerik** ist ein Hinweis, kein Beleg. Jede Suche braucht vorher eine bestandene Positivkontrolle, etwa n = 8, k = 2.

Statuswörter: vermutet, behauptet, geprüft, widerlegt, aufgegeben. „Bewiesen“ nur bei geprüft.

## 5. Merge-Rechte

Der Koordinator darf Pull Requests dieses Repos nach `main` mergen, selbst oder über den Schriftführer, wenn

- alle GitHub-Prüfungen grün sind,
- der Pull Request nur Dateien seines Auftrags ändert,
- eine andere Sitzung als die schreibende ihn gelesen hat.

Ausgenommen sind `PROTOKOLL.md`, `CLAUDE.md`, `ZIEL.md` und Änderungen, die Prüfungen in `.github/workflows/` oder ihre Skripte
abschwächen. Diese merged nur Justus. Ein Merge ändert keinen Status.

Verweigert die Plattform einen Merge, sucht der Koordinator keinen Umweg. Er stapelt weitere Arbeit auf dem offenen Zweig, sammelt
die Pull Requests der Runde und bittet Justus einmal darum.

## 6. Budget und Halt

- Insgesamt 15 Runden, höchstens 3 Threads gleichzeitig. Kein Tageslimit: Die nächste Runde beginnt, sobald die vorige ausgewertet
  ist.
- Sparsam arbeiten: Ein Thread startet nur mit einer Frage, deren Antwort den nächsten Schritt ändert.
- Keine bezahlten Anfragen an Fremdmodelle.
- Rechenblöcke höchstens 30 Minuten.
- Nicht zu früh aufgeben: Auch unwahrscheinliche Wege mit großem Gewinn dürfen getestet werden.
- Nach zwei Runden ohne geprüften Baustein folgt eine **Ideenrunde** mit Methoden aus anderen Gebieten. Nach fünf solchen Runden in
  Folge hält das Projekt an.
- Der Koordinator verlängert kein Budget selbst.

## 7. Wann Justus gefragt wird

Nur in diesen Fällen:

1. Eine fremde Lösung ist erschienen, auch eine teilweise.
2. **Stufe 1 ist geprüft:** Justus wägt ab, ob Mareike Fischer jetzt angeschrieben wird. Der Koordinator nennt kurz, was dafür und
   was dagegen spricht. Einen Mailentwurf schreibt er nur auf Wunsch. Die Arbeit läuft währenddessen weiter.
3. Ein Hauptergebnis (Stufe 2, Stufe 3 oder Gegenbeispiel) ist geprüft.
4. Budget verbraucht oder Halt nach Abschnitt 6.
5. Merge verweigert, Zugriff oder Freigabe fehlt, oder ein wichtiger Volltext ist nicht erreichbar.
6. Eine Regel fehlt, und die Entscheidung lässt sich nicht zurücknehmen.

Alles andere entscheidet der Koordinator und schreibt es ins Logbuch. Nach jeder Stufe berichtet er in höchstens zehn Sätzen: Was
ist geprüft, was ist gescheitert, was kommt als Nächstes.

## 8. Literatur und Außenwelt

- Literaturwache in Stufe 0, danach vor jeder dritten Runde und **vor jedem Hauptergebnis als eigener Auftrag**: neue Fassungen und
  Zitate von arXiv 2403.01282, 1808.07098 und 2408.07011, neue Arbeiten von Fischer, Wilde, Wu, Qian und Xie, arXiv allgemein,
  Palomar, GitHub.
- **Fairness:** Ziel ist Nutzen, nicht Vorrang. Die Gruppe in Greifswald arbeitet im selben Gebiet. Ob und wann
  sie angeschrieben wird, entscheidet Justus, erstmals nach Stufe 1. Eine Pflicht ist das nicht. Arbeitet sie selbst am Beweis, entscheidet Justus neu.
- Nichts geht nach außen: keine Mails, Issues, Kommentare oder Einreichungen. Das macht nur Justus.
- Vor einer Einreichung liest ein Modell einer anderen Familie Aussage und Beweis gegen.
- Jede Ergebnisnotiz nennt die KI-Nutzung und dass kein Mathematiker geprüft hat, solange das zutrifft.
- Fremde Volltexte kommen nicht ins Repo, nur Zitat und eigene Notiz.

## 9. Auswertung des Versuchs

Das Logbuch hält je Runde fest: Zahl der Threads, Dauer, geprüfte Bausteine, vom Prüfer gefundene Fehler, Eingriffe von Justus mit
Grund, verweigerte Aktionen, Sperren durch Sicherheitsfilter.

**Eingriff** ist, was Richtung oder Inhalt beeinflusst. Start, Freigaben, Merges und Fragen nach dem Stand zählen nicht. Gezählt wird
bis Stufe 3 oder Halt, Ausbauziele zählen getrennt.

Vorab festgelegt:

- **Selbstständigkeit gelungen:** höchstens 5 Eingriffe.
- **Mathematik gelungen:** mindestens Stufe 1 geprüft. **Großer Erfolg:** Stufe 3.
- **Lehrreich gescheitert:** Halt nach Regel, mit einer Liste der versuchten Wege und Gründe.

Am Ende steht `AUSWERTUNG.md`, auch bei einem Fehlschlag.

## 10. Schlank bleiben

`STATUS.md` passt auf eine Bildschirmseite. `LOG.md` bekommt höchstens zehn Zeilen je Runde. Gescheiterte Ansätze stehen kurz in
`versuche/`, jeweils mit Grund. Dieses Protokoll wächst nicht mit jeder Stufe.
