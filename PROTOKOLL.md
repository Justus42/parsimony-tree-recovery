# Protokoll: Findet Sparsamkeit den richtigen Stammbaum?

Version 1.5 vom 23.12.2026. Gilt, sobald Justus diese Datei nach `main` gemergt hat. Änderungen nur durch Justus.
Der mathematische Stand steht in `ZIEL.md`. Vorlage ist das Protokoll von `Justus42/sirs-global-stability`, angepasst
nach dessen `AUSWERTUNG.md`.

## 1. Zwei Ziele

1. **Mathematik:** Fischers Vermutung (arXiv 2403.01282, Vermutung 2) beweisen, widerlegen oder für klar benannte Fälle
   entscheiden. Reihenfolge seit Version 1.2, nachdem fremde Teillösungen gefunden wurden (`ZIEL.md`):
   - **Hauptziel:** die Lücke 3k + 3 ≤ n < (25k + 1)/3 ab k = 4. Auch eine deutlich bessere Zahl als 25/3 zählt als Fortschritt.
   - **Zweites Ziel**, nur falls der Beweis von Vu-Le der Prüfung standhält: Wie viele zufällig gezogene Merkmale reichen?
     Vorher prüft ein eigener Literaturauftrag, ob das schon jemand hat.
2. **Versuch:** Festhalten, was ein KI-Projekt hier erreicht und woran es scheitert (Abschnitt 9). Selbstständigkeit ist seit
   Version 1.5 kein Ziel mehr.

Nicht-Ziele: neue Programme zur Stammbaumberechnung, Auswertung echter Artendaten, Netzwerke.

## 2. Stufen

Der Koordinator wechselt die Stufe selbst, sobald das Kriterium erfüllt und im Logbuch belegt ist. Stufe 0 darf neben Stufe 2
zu Ende laufen. Arbeit an Stufe 3 und am zweiten Ziel beginnt erst, wenn die Prüfung in Stufe 2 bestanden ist.

| Stufe | Inhalt | Fertig, wenn |
|---|---|---|
| 0 | Literaturwache. Vorarbeit neu programmieren. GitHub-Prüfung einrichten. Bäume, Änderungszahl und Vermutung in Lean formulieren | Aussagen bauen in Lean, k = 1 oder ein kleiner Fall ist als Positivkontrolle bewiesen, die GitHub-Prüfung lehnt absichtlich falsche Beweise ab |
| 1 | Nachbarbäume: ganzer Bereich k ≤ (n − 3)/3. Von Vu-Le behauptet | Entfällt als eigene Stufe, wird nicht neu bewiesen |
| 2 | Alle Bäume für 3n ≥ 25k + 1. Von Vu-Le behauptet, wird nicht neu bewiesen | Eine frische Sitzung hat den Beweis Schritt für Schritt nachvollzogen und keine Lücke gefunden. Hält er nicht: Halt, Justus fragen |
| 3 | Alle Bäume, ganze Vermutung. Zwischenziel: deutlich bessere Zahl als 25/3 | Beweis geprüft, oder Gegenbeispiel geprüft |

Zu jedem eigenen Satz gehört ein Lean-Beweis. Von den fremden Ergebnissen kommt nur in Lean, was Stufe 3 braucht. Fehlt
Theorie in Mathlib, wird das offen benannt und nicht als Annahme versteckt. Nach Stufe 3 entscheidet Justus über Ausbauziele aus `ZIEL.md`.

## 3. Rollen

- **Koordinator:** vergibt Aufträge und wertet aus. Er beweist und prüft nicht.
- **Schriftführer:** eigener Thread für Merges, `STATUS.md` und `LOG.md`, falls der Koordinator keinen Schreibzugriff hat. Zählt
  nicht zur Grenze von 5 Threads.
- **Beweiser:** arbeitet an genau einem Auftrag.
- **Gegenspieler:** versucht zu widerlegen. In jeder Runde ab Stufe 1. Findet er dabei einen Beweis, gilt er als Beweiser.
- **Prüfer:** frische Sitzung. Bekommt nur die Aussage, das Artefakt und Abschnitt 4, kein erwünschtes Ergebnis und keine
  Vorgeschichte.

Niemand prüft die eigene Arbeit.

**Modell:** Koordinator und Threads laufen mit Claude Opus 5.6. Denkstufe mittel als Standard, high für Beweiser, Gegenspieler und
Prüfer, wenn der Auftrag es braucht.

**Sicherheitsfilter werden nicht umgangen.** Greift einer, übernimmt ein anderes Modell mit unverändertem Auftrag, in der Regel
Claude Opus 5.5. Gibt es auch dort Probleme, wird es Justus gemeldet. Er entscheidet, ob er die Frage nach außen gibt, etwa an Dot.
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

**Fremde Ergebnisse** bleiben „behauptet“, auch wenn ein Prüfer sie ohne Lücke gelesen hat. Das wird dazugeschrieben. Geprüft sind sie erst
nach den vier Punkten oben. Baut ein eigener Satz auf einem nur behaupteten Ergebnis auf, steht das als Voraussetzung in der Aussage.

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

- Insgesamt 15 Runden, höchstens 5 Threads gleichzeitig. Kein Tageslimit: Die nächste Runde beginnt, sobald die vorige ausgewertet
  ist.
- **Rundengrenze:** Eine Runde hat höchstens 10 Aufträge oder 6 Stunden, je nachdem, was zuerst erreicht ist.
- Sparsam arbeiten: Ein Thread startet nur mit einer Frage, deren Antwort den nächsten Schritt ändert.
- Keine bezahlten Anfragen an Fremdmodelle.
- Rechenblöcke höchstens 30 Minuten.
- Nicht zu früh aufgeben: Auch unwahrscheinliche Wege mit großem Gewinn dürfen getestet werden.
- Nach zwei Runden ohne geprüften Baustein folgt eine **Ideenrunde** mit Methoden aus anderen Gebieten. Höchstens zwei Ideenrunden
  folgen aufeinander.
- **Ablauf einer Ideenrunde:** Frische Threads schreiben zuerst eigene Ideen auf und öffnen erst danach `versuche/`. Je Idee eine halbe
  Seite: Kernaussage, warum sie das Hindernis umgeht, schnellster Test. Jede Idee wird sofort exakt getestet. Am Ende sortiert ein
  Skeptiker und nennt höchstens zwei Wege, die einen Beweisversuch wert sind. Keiner ist auch ein Ergebnis.
- **Deckel:** Nach Runde 1 sind insgesamt höchstens vier Runden ohne geprüften Fortschritt erlaubt, Ideenrunden zählen nicht mit. Danach hält das
  Projekt an, und Justus bekommt einen Bericht. Geprüfter Fortschritt ist ein eigener, nach Abschnitt 4 geprüfter Baustein für das Hauptziel
  oder das zweite Ziel. Das Nachprüfen fremder Beweise zählt nicht dazu.
- Der Koordinator verlängert kein Budget selbst.

## 7. Wann Justus gefragt wird

Nur in diesen Fällen:

1. Eine neue fremde Lösung ist erschienen, auch eine teilweise. Oder der Beweis von Vu-Le (Stufe 2) hält der Prüfung nicht stand: Dann
   geht es erst nach Justus' Antwort weiter.
2. **Der erste eigene Fortschritt beim Hauptziel ist geprüft:** Justus wägt ab, ob Mareike Fischer jetzt angeschrieben
   wird. Der Koordinator nennt kurz, was dafür und was dagegen spricht. Einen Mailentwurf schreibt er nur auf Wunsch. Die Arbeit läuft währenddessen weiter.
3. Ein Hauptergebnis (deutlich bessere Zahl als 25/3, Stufe 3, zweites Ziel oder Gegenbeispiel) ist geprüft. Ob eine Zahl „deutlich“ besser ist,
   entscheidet im Zweifel Justus.
4. Budget verbraucht oder Halt nach Abschnitt 6.
5. Merge verweigert, Zugriff oder Freigabe fehlt, oder ein wichtiger Volltext ist nicht erreichbar.
6. Eine Regel fehlt, und die Entscheidung lässt sich nicht zurücknehmen.

Alles andere entscheidet der Koordinator und schreibt es ins Logbuch. Nach jeder Stufe berichtet er in höchstens zehn Sätzen: Was
ist geprüft, was ist gescheitert, was kommt als Nächstes.

## 8. Literatur und Außenwelt

- Literaturwache in Stufe 0, danach vor jeder dritten Runde und **vor jedem Hauptergebnis als eigener Auftrag**: neue Fassungen und
  Zitate von arXiv 2403.01282, 1808.07098 und 2408.07011, neue Arbeiten von Fischer, Wilde, Wu, Qian und Xie, arXiv allgemein,
  Palomar, GitHub.
- **Vor jeder Runde** ein kurzer Blick auf Neues in `vltanh/phylogenetics-open-questions` und `sparklesviii23/solved-conjectures`.
- **Quellen klar nennen:** Wer auf einem fremden Ergebnis aufbaut, nennt Autor, Repo, Commit und Lizenz an Ort und Stelle. Aus dem Repo von
  Pomirleanu (`sparklesviii23/solved-conjectures`, alle Rechte vorbehalten) wird nichts übernommen, nur zitiert.
- **Fairness:** Ziel ist Nutzen, nicht Vorrang. Die Gruppe in Greifswald arbeitet im selben Gebiet. Ob und wann
  sie angeschrieben wird, entscheidet Justus, erstmals nach dem ersten geprüften Fortschritt beim Hauptziel. Eine Pflicht ist
  das nicht. Arbeitet sie selbst am Beweis, entscheidet Justus neu.
- Nichts geht nach außen: keine Mails, Issues, Kommentare oder Einreichungen. Das macht nur Justus.
- Vor einer Einreichung liest ein Modell einer anderen Familie Aussage und Beweis gegen.
- Jede Ergebnisnotiz nennt die KI-Nutzung und dass kein Mathematiker geprüft hat, solange das zutrifft.
- Fremde Volltexte kommen nicht ins Repo, nur Zitat und eigene Notiz.

## 9. Auswertung des Versuchs

Das Logbuch hält je Runde fest: Zahl der Threads, Dauer, geprüfte Bausteine, vom Prüfer gefundene Fehler, verweigerte
Aktionen, Sperren durch Sicherheitsfilter.

Vorab festgelegt:

- **Mathematik gelungen:** eine deutlich bessere Zahl als 25/3 ist geprüft. **Großer Erfolg:** Stufe 3. (Bis Version 1.1 genügte Stufe 1.
  Geändert am 22.12.2026 vor Beginn der Arbeit an Stufe 3, weil Stufe 1 und 2 anderswo behauptet sind.) Das zweite Ziel wird getrennt
  ausgewiesen.
- **Lehrreich gescheitert:** Halt nach Regel, mit einer Liste der versuchten Wege und Gründe.

Am Ende steht `AUSWERTUNG.md`, auch bei einem Fehlschlag.

## 10. Schlank bleiben

`STATUS.md` passt auf eine Bildschirmseite. `LOG.md` bekommt höchstens zehn Zeilen je Runde. Gescheiterte Ansätze stehen kurz in
`versuche/`, jeweils mit Grund. Dieses Protokoll wächst nicht mit jeder Stufe.
