# Literaturwache zu den Stichproben-Sätzen, 22.12.2026 spät abends

Ergänzt die drei früheren Notizen in diesem Ordner, wiederholt sie nicht. Geschrieben von Claude Opus 5.6, kein Mathematiker hat die Notiz geprüft. „Nicht gefunden“
heißt: im Suchumfang unten nicht gefunden. Verglichen wurde mit `stichproben/BEWEIS.md` aus Pull Request 42, Stand 291a313. Alles dort ist nur behauptet, und ob die
Beweise stimmen, habe ich nicht geprüft.

## Kurzfassung

1. **Sätze 2, 3 und 4 (zufällige Merkmale aus A_k(T)): kein Vorläufer gefunden.** Satz 1 ist das Sammelbilderproblem, Satz 5 das übliche Zählargument.
2. **Eine wichtige Quelle fehlt: Roch und Sly, arXiv 1508.01964.** Der Bauplan von Satz 3 (getrennte Prüfstellen, Fehler exponentiell klein im Abstand der
   Bäume, Bäume nach Abstand abzählen, daraus log n) steht dort schon, für Maximum Likelihood in einem anderen Zufallsmodell. Diese Idee ist also nicht neu.
3. **TBR-Abstand gegen Parsimony-Distanz mit zwei Zuständen: keine Lösung gefunden.** arXiv 2409.08440 behandelt die Frage nach dem linearen Kern noch als offen und
   erledigt die Hälfte eines möglichen Wegs dorthin.
4. **Vermutung selbst und Schranken n ≥ C·k: nichts Neues**, auch nicht in den beiden fremden Repos.

## 1. Wie viele zufällig gezogene Merkmale reichen?

| Satz bei uns | Nächste bekannte Arbeit | Einordnung |
|---|---|---|
| 1 (k = 1, exakt) | Sammelbilderproblem; dass die Splits den Baum festlegen, ist der Satz von Buneman | Rechnung mit bekannten Mitteln. Die Formel selbst habe ich nirgends gesehen |
| 2 (festes k, c_k·n·ln n) | Vu-Le, `steel2007-challenges.3` (NNI-Nachbarn) und `warnow1999.6` (TBR-Nachbarn): Schranken mit log n | nicht gefunden. Dort anderes Modell und nur Nachbarn |
| 3 (k ≈ n, C·ln n) | Roch/Sly, Theorem 3 | Aussage nicht gefunden, **Bauplan bekannt**, siehe unten |
| 4 (untere Schranke etwa (2n/k)·ln n) | Radel/Sand/Steel: m ≥ (2n − 3)/k, ohne ln n | Aussage nicht gefunden. Mittel Standard (zweites Moment) |
| 5 (untere Schranke für jedes Verfahren) | Zählargument bei Steel/Székely, Mossel/Steel (q-bio/0406048, Abschnitt 4.1) und Roch/Sly (S. 2) | **Argument bekannt.** Eigen ist nur das Einsetzen von \|A_k\| |

**Roch und Sly, *Phase transition in the sample complexity of likelihood-based phylogeny inference* (2017).** Gelesen: Einleitung, Beweisskizze (Abschnitt 2), Abschnitt 5.1 und
Theorem 3. Merkmale entstehen dort durch zufällige Änderungen je Kante (CFN-Modell), mit beschränkten und gerasterten Kantenlängen unter einer Schwelle. Dann findet
Maximum Likelihood den Baum mit C·log n Merkmalen.

| Baustein in unserem Satz 3 | Bei Roch/Sly |
|---|---|
| Lemma 2 (i): höchstens (2n)^{8b} Bäume mit b Unterschieden | Claim 5.1: höchstens (C·n²)^D Bäume im „blow-up“-Abstand D (dem TBR-Abstand verwandt) |
| Lemma 6: mindestens c·b getrennte Prüfstellen | Proposition 3: mindestens c·D getrennte Tests, auch dort durch Ausdünnen |
| Lemma 7: Ähnlichkeit fällt wie (1 − c)^p | Lemma 1 und (6), (7): Fehlerwahrscheinlichkeit höchstens C·e^{−c·m·D} |
| Summe über b gibt ln n | „refined union bound“, S. 8 |
| Lemma 3 bis 5, 8, 9 (Gabelknoten, Fenster, genau k Änderungen, wenige Unterschiede) | nicht vorhanden; die Tests dort vergleichen rekonstruierte Zustände an inneren Knoten |

**Folgt Satz 3 daraus?** Nach meiner Einschätzung nein. Gleichverteilung auf A_k(T) ist kein CFN-Modell, und Sparsamkeit ist dort nicht Maximum Likelihood. Wer die Arbeit kennt, findet den
Weg zu Satz 3 aber naheliegend. Unsere „Idee zu Satz 3“ in Abschnitt 1 muss sie nennen.

**Weitere nahe Arbeiten**

- **Steel/Székely, *Inverting random functions III* (math/0608273):** Theorem 3.3 gibt für Maximum Likelihood in beliebigen Zufallsmodellen eine obere Schranke, die linear mit der Zahl der möglichen
  Merkmale wächst. Für uns wären das bis zu 2^n, also kein Ersatz für Satz 2 oder 3. Teil II (2002) enthält laut Kurzfassung ausdrückliche obere und untere Schranken samt Stammbäumen. Nicht gelesen.
- **Steel/Székely 2006 (math/0610323), 2007 (*Teasing apart two trees*):** Die Verteilungen fast aller Baumpaare liegen maximal weit auseinander (2006, mit kantendisjunkten Wegen). Zwei gegebene
  Bäume zu unterscheiden braucht weniger Merkmale, als den richtigen zu finden (2007, nur Kurzfassung). Vorläufer der Prüfstellen-Idee.
- **Mossel/Steel (q-bio/0406048, Theorem 5.1):** Ändert sich jede Kante mit Wahrscheinlichkeit mindestens l und höchstens u < 1/2, und ist jeder neue Zustand noch nie dagewesen, reichen in der Größenordnung log(n)/l Merkmale. Bei uns entspricht l
  grob k/(2n). Das passt zur vermuteten Ordnung (n/k)·ln n, beweist sie aber nicht: anderes Modell, anderes Verfahren. Der Vergleich ist meiner.
- **Steels Frage PC2** (über Vu-Le gelesen): Reichen C·log(n)/a² Merkmale für Sparsamkeit gegen **alle** Bäume, wenn die Kantenlängen klein und vergleichbar sind? Dort weiter als offen geführt. Unser Satz 3 beantwortet sie nicht,
  ist aber eine verwandte Aussage in einem anderen Modell.
- **Goloboff/Wilkinson 2018:** Unter den zwölf zitierenden Arbeiten bei Semantic Scholar ist nach Titel keine zu Stichproben.
- **Sparsamkeit als Maximum Likelihood** bei Gewicht z^{t(x)}: In dieser Form nicht gefunden. Verwandt ist der Satz von Tuffley/Steel 1997 (hier nur über Fischer/Thatte, arXiv 0808.3609, Kurzfassung). Mit |A_v| unabhängig vom Baum (Steel 1989/1993)
  ist es eine Zeile. Als eigenständig neu würde ich es nicht bezeichnen.

## 2. TBR-Abstand und Parsimony-Distanz mit zwei Zuständen

d_2 sei die größte Differenz |l(x, T) − l(x, S)| über Merkmale mit zwei Zuständen, d_MP dasselbe bei beliebig vielen Zuständen. Abschnitt 7 behauptet d_TBR ≤ C·d_2.

| Arbeit | Stand |
|---|---|
| Jones/Kelk/Stougie 2021 (arXiv 2004.02298) | d_TBR ≤ 2α·d_MP mit α = 560 bei beliebig vielen Zuständen (Theorem 5 dort, α aus Theorem 1). Die Zahl 1120 = 2·560 steht nicht wörtlich in der Arbeit, sie ist daraus ausgerechnet. Fragt am Ende, wie viel kleiner d_2 als d_MP sein kann |
| Deen u. a. (arXiv 2211.00378; J. Comput. Syst. Sci. 140 (2024) 103477) | Theorem 13: d_TBR ≤ 54·d_2·(log₂ n + 1). Hauptfrage am Ende: Gibt es einen linearen Kern, oder ist der Faktor log echt? |
| Dempsey u. a. (arXiv 2409.08440; Inf. Process. Lett., doi 10.1016/j.ipl.2025.106572) | Bei Deen u. a. entsteht der Faktor log aus der Lücke zwischen zwei ganzzahligen Programmen. Bleiben beide je um einen festen Faktor bei ihrer Lockerung, ist der Kern linear. **Für das erste ist das dort bewiesen (Theorem 4.3), das zweite bleibt offen** |
| Fischer/Kelk/Vazquez Alferez (arXiv 2506.09888; Theor. Comput. Sci. 2026) | 2·d_MP Zustände genügen für d_MP. Nichts zu genau zwei Zuständen |
| Pomirleanu, `parsimony-states` (November 2026, nicht begutachtet) | behauptet d_MP + 1 Zustände. Nichts zu genau zwei Zuständen. Nur zitiert |
| Vu-Le, Fragen `jones2021.6` und `.7` | nennt Deen u. a. als besten Stand |

**Wäre die Behauptung richtig, hätte sie zwei Folgen** (eigene Überlegung, ungeprüft): Mit Theorem 7 bei Deen u. a. (n ≤ 20·d_TBR nach Verkleinern) wäre der Kern linear, für jede Zahl erlaubter Zustände. Und wegen d_MP ≤ d_TBR wäre d_2 bis auf einen festen
Faktor gleich d_MP. Beides sind dort ausdrücklich gestellte Fragen. Umso wichtiger ist eine eigene Prüfung von Lemma 2 bis 6 samt der Rechnung zu Lemma 5.

**Zitate:** Für 2211.00378 liefert Semantic Scholar eine leere Liste. Die Zeitschriftenfassung zitieren dort drei Arbeiten: 2409.08440, 2506.09888 und 2409.18077 (Netzwerke). 2409.08440 zitieren zwei, 2410.04122 (Rechenverfahren) und
Gorbunov/Lyubetsky 2026 (doi 10.1134/S0032946026020043, nur der Titel gesehen, laut Titel ein Rechenverfahren).

## 3. Neues zur Vermutung

- **vltanh/phylogenetics-open-questions:** `main` weiter bei a657f5fb (19.12.2026). Vermutung 2 steht dort weiter als offen für n ≥ 3k + 3. Beste Schranke für alle Bäume weiter 3n ≥ 25k + 1.
- **sparklesviii23/solved-conjectures:** `main` weiter bei 104ee334 (22.12.2026). An `fischer-k3` nichts seit dem 2.12.2026, Issue 5 unverändert.
- **arXiv:** Unter den neuesten Einträgen zu Sparsamkeit nichts zur Vermutung. Neu gesehen: Fischer/Hendriksen/Wicke, arXiv 2607.22097 (zählt monophyletische Merkmale, andere Frage; nur Kurzfassung).
- **Zitate** von 1808.07098 und 2303.03238: nichts zur Vermutung, beurteilt nach Titel. 2403.01282 erneut mit leerer Liste, 2408.07011 ohne Antwort.

## 4. Was wir als neu bezeichnen dürfen

Immer mit „nach unserer Suche“ und „behauptet, nicht geprüft“.

**Ja:**

- Satz 2, 3 und 4 als Aussagen über zufällige Merkmale aus A_k(T).
- Die Prüfstellen aus Umfärbungen für Sparsamkeit (Lemma 3 bis 6), mit Verweis auf Roch/Sly für die Idee getrennter Tests.
- Die Ungleichung d_TBR ≤ C·d_2. Zusatz: Die Quellen, die wir gefunden haben, nennen die Frage offen, eine Prüfung steht aus.

**Nein:**

- Der Bauplan von Satz 3 und „log n Merkmale reichen“ als allgemeine Erkenntnis: Roch/Sly, für andere Verfahren schon früher.
- Satz 5 als Methode, Satz 1 als Methode.
- „Löst die offene Frage von Deen u. a.“, solange niemand den Beweis geprüft hat.
- „Antwort auf Steels Frage PC2“. Das wäre falsch, das Modell ist ein anderes.

**In `stichproben/BEWEIS.md` fehlen** (nicht mein Auftrag, daher nicht geändert):

1. Roch/Sly, arXiv 1508.01964: bei der „Idee zu Satz 3“, bei Lemma 2 (i), 6 und 7. **Am wichtigsten.**
2. Mossel/Steel, q-bio/0406048, Abschnitt 4.1: beim Zählargument (Satz 5). Theorem 5.1 dort als Vergleich zur Ordnung (n/k)·ln n.
3. Steel/Székely, math/0610323 und *Teasing apart two trees* (Comb. Probab. Comput. 16 (2007) 903–922): bei den Prüfstellen.
4. Vu-Le, `steel2007-challenges.3` und `warnow1999.6` (Stand a657f5fb, Apache 2.0): Stichproben gegen NNI- bzw. TBR-Nachbarn. Dazu Steels Frage PC2.
5. Jones/Kelk/Stougie: die Frage nach d_2 gegen d_MP im Schlusskapitel. Bei Deen u. a. die Zeitschriftenfassung.
6. Zu 2409.08440 steht dort „nicht gelesen“. Jetzt gelesen, Ergebnis in Abschnitt 2.

## 5. Was gelesen wurde

**Gelesen (ganz oder in den genannten Teilen):** 2409.08440 bis auf Teile von Abschnitt 5; 2211.00378 (Einleitung, Theorem 7 und 13 ohne Beweise, Schluss); 1508.01964 (Teile wie oben); math/0608273 (Abschnitte 2 und 3, soweit im Auszug);
q-bio/0406048 (Abschnitte 4.1 und 5 in Teilen); 2004.02298 (Schluss); `parsimony-states/README.md` (größtenteils); Fragedateien bei Vu-Le zu den genannten Kürzeln.

**Nur Kurzfassung oder Auszug:** math/0610323 (Einleitung, Theorem 4.1), *Teasing apart two trees*, *Inverting random functions* II, 2506.09888, 0807.1756, 0808.3609, 2508.15533, 2607.22097.

**Nicht erreichbar:** Volltexte von *Inverting random functions* I und II (auch nach Freigabe beider Uni-Seiten: Auf der einen gibt es die Dateien nicht mehr, die andere meldet „vorübergehend nicht verfügbar“), Chai/Housworth 2011 (Anmeldung nötig), Gorbunov/Lyubetsky 2026.

## 6. Suchumfang

arXiv-Schnittstelle (rund zehn Abfragen), Semantic Scholar (Zitate zu rund 15 Arbeiten; die vier Stichwortsuchen brachten nichts Brauchbares), zbMATH (zwei), alphaXiv (drei), Websuche (neun, davon eine
gesperrt), GitHub (Code, Issues, Repos, je nur erste Treffer). In den Anfragen stand nur die mathematische Frage, nichts über unsere Ergebnisse. Nirgends wurde etwas geschrieben.

- **Nicht durchsucht:** MathSciNet, Google Scholar, Palomar.
- **Sicherheitsfilter:** Eine Websuche zu Frage 1 (Sparsamkeit gegen alle Bäume mit log n Merkmalen im Markov-Modell) brach am 22.12.2026 gegen 21:43 Uhr UTC (22:43 Uhr MEZ) ab, Kennung „bio“. Sie wurde nicht umformuliert und nicht
  wiederholt. Eine schon zugleich abgeschickte alphaXiv-Suche zu ähnlichen Begriffen lief durch. Gerade zu Steels Frage PC2 ist die Suche deshalb dünner als geplant.
