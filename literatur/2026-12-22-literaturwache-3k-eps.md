# Literaturwache vor dem Hauptergebnis n ≥ (3 + ε)k, 22.12.2026 abends

Ergänzt `2026-12-22-literaturwache.md` und `2026-12-22-literaturwache-5k.md`, wiederholt sie nicht. Geschrieben von Claude Opus 5.6, kein Mathematiker hat
die Notiz geprüft. „Nicht gefunden“ heißt: im Suchumfang unten nicht gefunden.

**Nachtrag, 22.12.2026, spät abends:** Steels Dissertation von 1989 und seine Arbeit von 1993 lagen als PDF vor. Weder das Flusslemma noch unsere Sätze stehen in den gelesenen
Teilen (Abschnitt 2a). Geändert sind dafür auch die Tabelle in Abschnitt 2 und die Abschnitte 4 bis 6.

Gesucht wurde zu zwei eigenen, bisher nur behaupteten Sätzen:

- **Satz A:** alle Bäume, n ≥ (3 + ε)k, k sehr groß (`schranke-3k-eps/BEWEIS.md`).
- **Umhänge-Satz:** jedes einmalige Umhängen eines Teilbaums (SPR), n ≥ 3k + 3 (Pull Request 27, Stand e3b0822, noch nicht auf `main`).

## Kurzfassung

1. **Keinen der beiden Sätze, nichts Stärkeres und keine Lösung der ganzen Vermutung gefunden**, auch kein Gegenbeispiel.
2. **Vom typischen Flusslemma ist ein Baustein seit 1996 bekannt:** das Zerschneiden des Baums in fast unabhängige Stücke (Steel, Goldstein, Waterman). In
   `schranke-3k-eps/BEWEIS.md` fehlt diese Quelle. Das Lemma selbst habe ich nicht gefunden.
3. **Exakte Formel für die Summe beim beliebig weiten Umhängen:** nicht gefunden. Das Vorgehen dahinter (entlang des Wegs mit Fitch-Mengen rechnen) steht
   in einem anderen Zufallsmodell schon bei Vu-Le.
4. **Für k = 1 ist Behauptung D aus Pull Request 27 seit 2016 bewiesen** (Urheim, Ford, St. John). Auch diese Quelle fehlt bei uns.

## 1. Gibt es die Sätze schon?

**vltanh/phylogenetics-open-questions:** `main` weiter bei a657f5fb (19.12.2026). Alle Zweige und 1.986 Pull-Request-Köpfe neu geholt, der jüngste Commit überhaupt
ist a657f5fb. Die Fragedateien `fischer2025-correctness.1` und `.3` nennen Vermutung 1 (n ≥ 4k + 1) und Vermutung 2 (n ≥ 3k + 3) für alle Bäume offen.
Suche nach Issues mit „parsimony“: keine. Unter den zwölf zuletzt geänderten Pull Requests dazu ist nur 807 zu dieser Frage, der ist bekannt.

**sparklesviii23/solved-conjectures:** `main` jetzt bei 104ee334 (22.12.2026). Neu ist nur ein Commit zur elastischen Tarnung. An `fischer-k3` kein Commit seit dem 2.12.2026.
Issue 5 offen, seit 2.12. unverändert. Kein Pull Request mit „parsimony“.

**Sonst:** Die arXiv-Einträge zu Sparsamkeit nach dem 1.9.2026, die Arbeiten, die 1808.07098, 2408.07011 und 2303.03238 zitieren, die zbMATH-Einträge von Fischer seit 2024 und
die GitHub-Suche enthalten nichts zu dieser Frage. Beurteilt nach Titel.

**Am nächsten kommen:**

| Quelle | Aussage | Abstand zu uns |
|---|---|---|
| Vu-Le, `fischer2025-correctness.2-global-flips` | alle Bäume, 3n ≥ 25k + 1 | für große k schwächer als Satz A, gilt aber für jedes k |
| Vu-Le, `fischer2025-correctness.4-nni-parsimony-bound` | Nachbarbäume (NNI), n ≥ 3k + 3 | Spezialfall des Umhänge-Satzes |
| Vu-Le, `steel2006.1-short-edges-tbr` (Dezember 2026, nicht begutachtet) | T schlägt im Mittel jeden Baum, der durch einen TBR-Schritt entsteht (allgemeiner als Umhängen), genau für Änderungswahrscheinlichkeit p ≤ 0,1164… | anderes Modell: zufällige Änderungen je Kante statt aller Merkmale aus A_k(T). Weder folgt unser Satz daraus noch umgekehrt |
| Urheim, Ford, St. John 2016 (Zbl 1348.92116) | siehe Abschnitt 3 | nur Merkmale ohne Mehrfachänderung |

## 2. Baustein: typisches Flusslemma (Lemma 1 bis 5 in `schranke-3k-eps/BEWEIS.md`)

Gelesen: Steel, Goldstein, Waterman, *A central limit theorem for the parsimony length of trees*, Adv. Appl. Prob. 28 (1996) 1051–1071, im Folgenden SGW. Dort wird
jedes Blatt unabhängig gefärbt, und untersucht wird die Verteilung der Änderungszahl L.

| Bei uns | Bei SGW | Einordnung |
|---|---|---|
| Ein Blatt umfärben ändert die Änderungszahl um höchstens 1 | Beweis von Theorem 1 | **bekannt** |
| Anzahl \|A_v\|, unabhängig von der Baumform | zitiert nach Steel 1993; schon in Steels Dissertation 1989, Theorem 5.22 (Abschnitt 2a), und Carter u. a. 1990 | **bekannt**, bei uns genannt |
| Lemma 3: Baum in Stücke beschränkter Größe schneiden | Lemma 3 („tree-chopping lemma“): Stücke mit k bis 2k − 2 Blättern, höchstens eines kleiner | **im Kern bekannt.** Unser Zusatz: jedes Stück stößt an höchstens 4 Schnittkanten |
| (5): Σ Stücke ≤ t ≤ Σ Stücke + Zahl der Schnitte | Lemma 4: 0 ≤ L − Σ L(Stück) ≤ r − 1 bei r Stücken | **bekannt**, dieselbe Schranke |
| Stücke als unabhängig behandeln, dann ein Grenzwertsatz bzw. eine exponentielle Schranke | Beweis von Theorem 3 | **Idee bekannt** |
| Wahrscheinlichkeit der Nachricht an der Wurzel strebt gegen 1/3, hier (2) bei z = 1 | S. 1069, zitiert nach Charleston/Steel 1995 für ausgeglichene Bäume; dafür schon Steel 1989, Theorem 7.22 | Spezialfall **bekannt** |
| Lemma 1 und 2: Status weit entfernter Blätter fast unabhängig | nicht vorhanden | nicht gefunden |
| Lemma 4: u(x) und d(x) liegen außer mit exponentiell kleiner Wahrscheinlichkeit nahe am Mittel, gleichmäßig für alle Bäume und alle z | nicht vorhanden. SGW beschränkt nur L selbst (Theorem 1, Azuma-Hoeffding) | nicht gefunden |
| Lemma 5: daraus ein Fluss zwischen A_v und A_{v+1} | nicht vorhanden | nicht gefunden |

**Folgt Lemma 4 aus SGW?** Nach meiner Einschätzung nicht direkt. Theorem 1 dort nutzt, dass ein umgefärbtes Blatt L um höchstens 1 ändert. Für u und d gilt das
nicht, denn ein Blatt kann den Status vieler anderer ändern. Außerdem sind die Blätter bei Gewicht z^t mit z < 1 nicht unabhängig gefärbt. Wer SGW kennt, findet aber den
Weg über das Zerschneiden naheliegend.

## 2a. Nachtrag: Steel 1989 und Steel 1993

- **D:** M. A. Steel, *Distributions on bicoloured evolutionary trees*, Dissertation, Massey University, Februar 1989. PDF mit 209 Seiten, Titel bis Literaturverzeichnis.
- **A:** M. A. Steel, *Distributions on bicoloured binary trees arising from the principle of parsimony*, Discrete Appl. Math. 41 (1993) 245–261. PDF mit allen 17 Seiten.

Titel, Autor und Jahr stimmen. Seitenzahlen unten sind die gedruckten. Die PDFs liegen nicht im Repo.

**1. Flusslemma: nicht gefunden, auch nichts Gleichwertiges.** Nirgends in den gelesenen Teilen werden Blätter gezählt, deren Umfärben die Änderungszahl hebt oder senkt. Es gibt
keine Konzentration solcher Anzahlen und keinen Fluss zwischen A_v und A_{v+1}. Über die Verteilung der Änderungszahl selbst stehen dort nur Mittelwert und Varianz.

**2. Unsere Sätze und die Vermutung: nicht gefunden.** Keine der beiden Arbeiten fragt, ob T der beste Baum für A_k(T) ist, weder für alle Bäume noch für einmaliges Umhängen. Am nächsten
kommen drei Stellen, alle zu anderen Daten:

- **D, Theorem 7.28 (S. 144–145):** vergleicht einen speziellen Baum mit einem Nachbarbaum (NNI). Nur in zwei Fällen der Fitch-Mengen ändert sich die Änderungszahl, um +1 oder −1. Daraus
  folgt der mittlere Unterschied exakt. Die Daten sind zufällige Änderungen je Kante. Das Vorgehen ist mit unserer Rechnung beim Umhängen verwandt, die Aussage nicht.
- **D, Corollary 5.24 (S. 97–98), und A, Bemerkung 3 (S. 259):** Bei sehr vielen rein zufälligen Merkmalen ist der beste Baum im Mittel je Merkmal nicht besser als jeder feste. Das
  betrifft alle Färbungen, nicht nur A_k(T).
- **D, Theorem 7.36 und Conjecture 7.40 (S. 154, 159):** ob Sparsamkeit bei kleinen Änderungswahrscheinlichkeiten den richtigen Baum findet. Das ist eine andere Vermutung als unsere.

**3. Was wir benutzen und nennen müssen:**

| Bei uns | Quelle |
|---|---|
| \|A_v\| = 2^v [C(n−v, v) + C(n−v−1, v)], unabhängig von der Baumform | D, Theorem 5.22 (S. 94–96); A, Theorem 7.1 (S. 256–257). Mittelwert rund n/3 und Varianz rund 2n/27: ebenda und A, Corollary 7.2 |
| A_k(T) zerfällt an einer Kirsche in A_k für n − 1 Blätter und zwei Kopien von A_{k−1} für n − 2 Blätter (`ZIEL.md`, dort ohne Quelle) | Beweise derselben Sätze: D S. 94–95, A S. 257, Gleichung (1) |
| Änderungszahl = größte Zahl disjunkter Wege zwischen verschieden gefärbten Blättern (Menger; `ZIEL.md`, `gegensuche/`, `nachrechnung/`) | A, S. 253; D, Lemma 1.23 (S. 23) nur für den Fall n = 2k |
| Rekursion für die Nachricht an der Wurzel | bei zufälligen Änderungen je Kante D, Lemma 7.20 (S. 138); Grenzwert 1/3 für ausgeglichene Bäume und p ≥ 1/8 in Theorem 7.22 (S. 139–141) |

Der Mittelwert ist genau ((3n − 2) − (−2)^{1−n})/9. A, Bemerkungen 1 und 2 (S. 258–259), sagt außerdem: Bei mehr als zwei Farben oder nicht
binären Bäumen hängt die Anzahl von der Baumform ab.

**Zum zweiten Ziel (wie viele zufällige Merkmale reichen):** D, Corollary 8.22 (S. 185), zeigt für ein anderes Verfahren (Dreiergruppen von Blättern) und ein anderes Zufallsmodell, dass
polynomiell viele Merkmale genügen, etwa n⁵. Zu Sparsamkeit und A_k(T) sagt der Satz nichts.

**Was gelesen wurde:**

- **A ganz**, am Seitenbild. Die Datei hat keinen Text, also keine Texterkennung und keine Unsicherheit daraus.
- **D, vollständig:** S. 18–27 (zweifarbige Bäume), Abschnitt 5 (Sparsamkeit, S. 82–104) und Abschnitt 7 (Konsistenz, S. 126–166). Etwa die Hälfte davon am Seitenbild,
  darunter Theorem 5.22 mit Beweis.
- **D, einzelne Seiten:** Zusammenfassung, Einleitung, Inhaltsverzeichnis, 28, 54, 55, 57, 58, 62, 65, 106, 111, 115, 118, 119, 121, 168, 178–187, 192, 193, 195.
- **D, nur mit Stichworten durchsucht:** der Rest, also große Teile der Abschnitte 1 bis 4, 6 und 8. Nach Inhaltsverzeichnis geht es dort um das Zählen von Bäumen, Abstände
  zwischen Bäumen, Teilbäume, das Zufallsmodell und Vertrauensbereiche.

**Unsicher:** Die Texterkennung von D ist schlecht, Buchstaben sind getrennt und Formeln verstümmelt. Die Stichwortsuche (ohne Leerzeichen, 24 Wörter, darunter *parsimon*, *Fitch*, *recolour*,
*interchange*, *concentrat*) kann deshalb etwas übersehen. Nur in der Texterkennung gelesen sind S. 82–93, 97, 98, 100, 101, 103, 104 und Teile von Abschnitt 7, darunter die Theoreme
5.9, 7.22, 7.28 und 7.36. Beweise wurden nicht nachgeprüft.

## 3. Baustein: Formeln beim Umhängen (Pull Request 27)

- **Formel (7), Δ = X_B·Φ(d), für beliebig viele Teile: nicht gefunden.** Der Fall mit drei Teilen am Weg (Nachbarbäume) steht bei Fischer 2025 und in Polynomform bei Vu-Le. Das ist bei
  uns genannt.
- **Verwandtes Vorgehen:** `steel2006.1-short-edges-tbr` schiebt die Ansatzstelle ebenfalls den Weg entlang, verarbeitet die seitlichen Teilbäume mit
  Fitch-Mengen und gibt den mittleren Unterschied exakt als Rekursion an (Lemma „identity“). Eine geschlossene Form in den Teilbaumgrößen oder eine Aussage je Änderungszahl k gibt es dort nicht. Die
  Quelle sollte in `umhaengen/BEWEIS.md` als verwandt genannt werden.
- **Je Merkmal** ist der Unterschied beim Umhängen höchstens 1 (Fischer/Kelk 2016, Moulton/Wu 2015; dort als Schranke für den Abstand von Bäumen). Das ist kein Ergebnis über Summen.

**Urheim, Ford, St. John, *Characterizing local optima for maximum parsimony* (2016), Theorem 2:** Passen die Merkmale S ohne Mehrfachänderung auf genau einen binären Baum T, dann hat
jeder andere Baum T' durch **ein** Umhängen einen Nachbarn mit kleinerer Summe. A_1(T) erfüllt die Voraussetzung (eigene Folgerung). Das ist Behauptung D für k = 1.
Der Beweis fügt zwei Teilbäume zusammen, die in T Geschwister sind und in T' nicht. Für k ≥ 2 sagt er nichts. Ob diese Wahl des Schritts für k ≥ 2 taugt, steht dort nicht. Für Umhängen zu
Nachbarn (NNI) gilt die Aussage laut Theorem 3 nicht einmal für solche Merkmale allgemein.

## 4. Was wir als neu bezeichnen dürfen

Immer mit dem Zusatz „nach unserer Suche“ und, solange es zutrifft, „behauptet, nicht geprüft“.

**Ja:**

- Satz A als Aussage: T gewinnt gegen alle Bäume für n ≥ (3 + ε)k ab einem sehr großen k.
- Das typische Flusslemma (Lemma 4 und 5), dazu die Abschätzung für weit entfernte Blätter (Lemma 1 und 2).
- Der Umhänge-Satz für Umhängen über mehr als zwei Verzweigungen. Außerdem Formel (7) für mehr als drei Teile am Weg.

**Nein:**

- Die Formel für |A_v| und das Zerlegen von A_k(T) an einer Kirsche: Steel 1989, Theorem 5.22, und Steel 1993, Theorem 7.1.
- Das Zerschneiden des Baums und Ungleichung (5): SGW 1996, Lemma 3 und 4.
- Der Fall der Nachbarbäume: Vu-Le. Das Umfärben einzelner Blätter als Methode: Vu-Le und Pomirleanu (siehe zweite Notiz).
- Behauptung D für k = 1: Urheim, Ford, St. John.
- „Erster Beweis der Vermutung für n ≥ (3 + ε)k“ ohne den Zusatz „für sehr große k“. Das wäre falsch.

**Vorschläge für andere Dateien** (nicht mein Auftrag, daher nicht geändert):

1. `schranke-3k-eps/BEWEIS.md`, Einordnung und Abschnitt 4: SGW 1996, Lemma 3 und 4, als Quelle nennen. Das Lemma dort steht jetzt unter „neu gegenüber dem Repo (3 bis 5)“.
2. `umhaengen/BEWEIS.md`: Urheim u. a. bei Behauptung D nennen, `steel2006.1-short-edges-tbr` als verwandte Rechnung (Stand a657f5fb, Apache 2.0).
3. Nachtrag: `schranke-3k-eps/BEWEIS.md`, `umhaengen/BEWEIS.md` und `STATUS.md` nennen Steels Dissertation „nicht eingesehen“. Richtig ist jetzt: „in den einschlägigen Teilen
   gelesen, das Lemma nicht gefunden“ (Abschnitt 2a). Bei |A_v| kann 1989 als frühere Quelle dazu.
4. Nachtrag: `ZIEL.md` (ändert nur Justus) nennt für die Kirschen-Zerlegung und die Wege nach Menger keine Quelle. Vorschlag: Steel 1993.

## 5. Was gelesen wurde

**Gelesen**

- Steel 1993 ganz, Steels Dissertation 1989 in den einschlägigen Teilen (Umfang und Unsicherheiten in Abschnitt 2a).
- SGW 1996, Seiten 1051 bis 1070 (nur die von der Suche gelieferte Texterkennung, Formeln teils verstümmelt).
- Urheim, Ford, St. John, Autorenfassung: Aussagen und Beweise zu Theorem 1, 2 und 3, soweit im Auszug. Die Druckfassung nicht.
- Aus unserem Repo `schranke-3k-eps/BEWEIS.md` bis Abschnitt 8 und `umhaengen/BEWEIS.md` aus Pull Request 27. Auf Richtigkeit habe ich beide nicht geprüft.

**Nur Kurzfassung, README oder Auszug**

- Vu-Le, `steel2006.1-short-edges-tbr` (README und größerer Teil des Manuskripts), `steel2007-challenges.3-nni-parsimony`, `steel1995.2-first-shape-coefficient`,
  `steel2006.3-parsimony-character-capacity`, `sul2008.3-rf-spr-parsimony`, `fischer2025-correctness.3-global-scope`.
- Meir/Moon/Steel 2001 (*A limiting theorem on 2-coloured trivalent trees*, Congr. Numer. 150, 43–63; Besprechung in zbMATH): Normalverteilung der Änderungszahl, wenn Baum **und** Färbung zufällig sind.
- Charleston/Steel 1995 (Bull. Math. Biol. 57, 367–375; Besprechung in zbMATH): exakte Formeln zur Änderungszahl, teils unabhängig von der Baumform. Nichts zu Umfärbungen genannt.
- Fischer/Kelk 2016 und Moulton/Wu 2015 nur über Suchtreffer.

**Nicht erreichbar**

- Moon/Steel 1993 (Appl. Math. Lett. 6): nur Titel und Zitat bei SGW, danach die Normalverteilung im zweifarbigen Fall.

## 6. Suchumfang

arXiv-Schnittstelle (acht Abfragen, neueste zuerst; die zwei Autorensuchen nach Fischer und Wilde lieferten nichts), Semantic Scholar (Zitate zu fünf Arbeiten; 2403.01282 erneut mit leerer Liste, 2111.04385
wegen Abfragegrenze nicht erhalten), zbMATH (14 Abfragen), alphaXiv (fünf Suchen), Websuche (zehn Anfragen), GitHub-Suche nach Code, Issues, Pull Requests und Repos, je nur
die ersten Treffer. Im Nachtrag dazu die beiden PDFs und davor Abfragen an eine Kopie der Dissertation im Webarchiv. In den Anfragen stand nur die mathematische Frage, nichts über unsere Ergebnisse. Nirgends wurde etwas geschrieben.

- **Nicht durchsucht:** MathSciNet, Google Scholar, Zenodo. Palomar: Suchabfrage lieferte „Not found“, es gilt der Stand der ersten Notiz.
- **Sicherheitsfilter:** kein Abbruch bemerkt.
