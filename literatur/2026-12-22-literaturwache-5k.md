# Literaturwache vor dem Hauptergebnis n ≥ 5k + 3, 22.12.2026 abends

Ergänzt `2026-12-22-literaturwache.md`, wiederholt sie nicht. Geschrieben von Claude Opus 5.6, kein Mathematiker hat die Notiz geprüft.
„Nicht gefunden“ heißt: im Suchumfang unten nicht gefunden.

## Kurzfassung

1. **Schranke für alle Bäume:** Nichts gefunden, das n ≥ 5k + 3 erreicht oder schlägt, auch kein Beweis und kein Gegenbeispiel zur ganzen
   Vermutung. Beste fremde Behauptung für alle k bleibt 3n ≥ 25k + 1 (Vu-Le), für k = 3 bleibt es n ≥ 12 (Pomirleanu).
2. **Umfärbungslemma:** Wörtlich nicht gefunden. **Es ist aber eine kurze Folgerung aus fremden Lemmata**, und die Argumente stehen für k = 3
   schon bei Pomirleanu. Als eigenständig neu sollte es nicht bezeichnet werden. Für das Flusslemma und den Satz selbst fand sich kein Vorläufer.
3. **Quellenangabe in `schranke-5k/BEWEIS.md` ist unvollständig:** Die Schranke u − d ≥ n − 4v stand schon am 26.11.2026 bei
   Pomirleanu, 18 Tage vor dem Commit von Vu-Le.
4. **Zufällig gezogene Merkmale aus A_k(T):** Keine Antwort gefunden, weder Satz noch Vermutung. Nahe Ergebnisse betreffen andere Zufallsmodelle.

## 1. Schranke für alle Bäume

**vltanh/phylogenetics-open-questions**, `main` weiter bei a657f5fb (19.12.2026), also unverändert seit heute Nachmittag.

- Alle Zweige und die Köpfe von 1.986 Pull Requests per git geholt und nach Commits an Dateien zu `fischer2025-correctness`, „global flips“ und „exact
  score“ durchsucht. Außerhalb von `main` liegen dazu nur Stände vom 1.12.2026. Seit dem 12.12. gibt es dort keinen Commit außerhalb von `main`, der
  „parsimon“ oder „fischer“ in der Nachricht nennt.
- Pull Requests 184, 807 (beide gemergt) und 808 (geschlossen) sind die einzigen mit dieser Frage im Titel. 808 nennt k ≥ 3 für alle Bäume offen. Die Fragedateien 1
  und 3 nennen die Vermutungen 1 und 2 weiter offen.

**sparklesviii23/solved-conjectures**, `main` jetzt bei 1834b3e0 (22.12.2026). Neu gegenüber cdf0899d sind nur drei Commits zu einem anderen Thema
(elastische Tarnung).

- Issue 5 vom 2.12.2026 gehört zu Fischers Vermutung: „concerns k=3 only; the general conjecture remains open“. Ein Kommentar, keine Zweige oder Pull Requests dazu.
- Kein Zweigname betrifft Sparsamkeit, die zwei Pull Requests (51, 52) auch nicht.
- Für jedes k ≥ 2 steht dort weiter nur n ≥ max(48(k−1)², 2^k·(k−1)). Das ist für jedes k ≥ 2 schwächer als 5k + 3:
  schon k = 2 verlangt dort n ≥ 48 statt 13, und der Abstand wächst mit k.

**Neu gefunden:** `Okidoki9903/unsolved-science`, Issue 4082 (3.12.2026), führt genau Vermutung 2 als offenes Problem. Keine Lösung, kein verknüpfter
Pull Request. Die Frage wird also an einer weiteren Stelle zur Bearbeitung angeboten.

**Zitate und neue Arbeiten:** Unter den Arbeiten, die Fischer 2019, Wilde/Fischer (2303.03238, 2408.07011) oder Goloboff/Wilkinson zitieren, und unter den
neuesten arXiv-Einträgen von Fischer und Wu ist keine zu dieser Frage. Beurteilt nach Titel. Für 2403.01282 liefert Semantic Scholar erneut eine leere Liste.

## 2. Umfärbungslemma

Aussage bei uns: Ist y = x^i und v(y) = v(x) + 1, dann (n − u(x)) + d(y) ≤ 4v(x) + 2.

**Was fremd schon da ist:**

| Baustein | Pomirleanu, `notes/Counting_Proof.md`, erster Commit 67f56a74 (26.11.2026) | Vu-Le, Lemma 1, Commit 0d660d23e (14.12.2026) |
|---|---|---|
| (a) z + 2d ≤ 4v für nicht konstantes x | ja | ja, sogar je Farbe z_a + 2d_a ≤ 2v |
| (b) gibt es eine erhöhende Umfärbung, dann z + 2d ≤ 4v − 1 | ja | ja |
| (c) d ≤ 2v | ja | ja |
| (d) erhöht i, dann bleiben alle nicht erhöhenden Blätter von x auch in y nicht erhöhend | ja, benutzt für k = 3 | nein |
| (b) auf y und (d) zusammen, um x und y gemeinsam zu beschränken | ja, für den Schritt von 2 auf 3 | nein |

**Herleitung daraus (eigene Rechnung):** (d) gilt, weil v(x^{ij}) ≤ v(x^j) + 1 ≤ v(x) + 1 = v(y). Blatt i selbst erhöht in x und senkt in y. Also ist
n − u(x) ≤ z(y) + d(y) − 1 und damit

    (n − u(x)) + d(y) ≤ z(y) + 2d(y) − 1 ≤ 4(v(x) + 1) − 1 − 1 = 4v(x) + 2,   falls u(y) > 0.

Für n ≥ 4v(x) + 5 ist u(y) > 0 nach (a) immer erfüllt. Ist u(y) = 0, gibt dieser Weg nur 4v(x) + 3. Um dieses eine geht der Tabellenbeweis in
`BEWEIS.md` darüber hinaus, und er braucht keine Fallunterscheidung. Im Flusslemma (n ≥ 4v + 2) betrifft das nur n = 4v + 2 bis 4v + 4.

Rechenprobe (Hinweis, kein Beleg; Programm nicht im Repo): (a), (b), (d) und beide Schranken an 82 zufälligen Bäumen mit n = 4 bis 11, alle Merkmale,
86.080 Paare (x, y), davon 30.882 mit u(y) = 0. Keine Abweichung.

**Nicht gefunden:** das Lemma für allgemeines v als eigene Aussage, das Flusslemma, das Aufteilen an c_{k−1} oder die Bilanz mit Flüssen.
Veröffentlicht ist in den gelesenen Arbeiten nur die einfache Tatsache, dass eine Umfärbung die Änderungszahl um höchstens 1 ändert (Fischer/Kelk,
arXiv 1402.1553, Observation 4.2).

**Vorschlag für `BEWEIS.md`** (nicht mein Auftrag, daher nicht geändert):

- Bei (D) zusätzlich Pomirleanu nennen, mit Datum. Beide Beweise wirken unabhängig, das ist aber nur mein Eindruck.
- Das Umfärbungslemma nicht unter „Neu sind hier“ führen, sondern als Verschärfung der genannten Schranken, mit Hinweis auf die k = 3-Rechnung.
- Neu bleiben nach dieser Suche: Flusslemma, Aufteilen an c, Bilanz, Tabellen und die Schranke selbst.
- Die kurze Herleitung könnte auch in Lean einfacher sein als die Tabelle mit 54 Fällen, wenn (a) und (b) dort ohnehin gebraucht werden.

## 3. Wie viele zufällig gezogene Merkmale aus A_k(T) reichen?

**Keine Antwort gefunden.** Das Paket `fischer2018.4` bei vltanh nennt beliebiges Ziehen von Merkmalen (dort mehrere Zustände) ausdrücklich offen.
Am nächsten bleibt Goloboff/Wilkinson 2018: Beobachtung am Computer, mindestens 3t Merkmale für s = t/4 (siehe erste Notiz).

**Knapp daneben:**

| Arbeit | Was sie zeigt | Warum es nicht unsere Frage ist |
|---|---|---|
| Vu-Le, `steel2007-challenges.3` und `warnow1999.6` (Dez. 2026, nicht begutachtet) | Bei kleinen Änderungswahrscheinlichkeiten je Kante reichen in der Größenordnung log n Merkmale, damit T alle Nachbarn (NNI) bzw. alle TBR-Nachbarn schlägt | Merkmale aus einem Markov-Modell, nur Nachbarn. Für alle Bäume dort offen |
| Steel, PC2 in seiner Fragenliste (über Vu-Le gelesen) | Fragt, ob C·log(n)/a² Merkmale für Sparsamkeit gegen alle Bäume reichen | Offene Frage, Markov-Modell |
| Chai/Housworth 2011, doi 10.1007/s11538-010-9579-3 | Größenordnung log n **gebaute** Merkmale legen T als einzigen sparsamsten Baum fest | Gezielt gebaut, nicht gezogen |
| Radel/Sand/Steel 2013, arXiv 1306.1339 | Bei m Merkmalen mit eindeutigem sparsamstem Baum ist die Summe der Änderungen mindestens 2n − 3 | **Liefert uns eine untere Schranke:** m·k ≥ 2n − 3, also m ≥ (2n − 3)/k |
| Scotland/Steel 2015, arXiv 1409.3274 | Viele völlig zufällige Merkmale können das Signal der passenden überdecken | Merkmale ohne Bezug zu T |
| Arvanitakis u. a. 2026, arXiv 2604.17461 | Größenordnung n zufällige Vierergruppen genügen für einen fast richtigen Baum | Vierergruppen statt Merkmale, kein Sparsamkeitsverfahren |
| Capobianco 2025, bioRxiv 2025.09.26.678777 | Simulation: meist 100 bis 500 Merkmale | Bayes-Verfahren, kein Satz |

Zur Zeile Radel/Sand/Steel: Sie beweisen, dass jede Kante in mindestens einem Merkmal eine Änderung tragen muss. Haben alle m Merkmale Änderungszahl k, folgt
m·k ≥ 2n − 3. Die Folgerung für A_k(T) ist meine, die Ungleichung steht dort als Theorem 1.

**Einschätzung:** Die Frage ist nach dieser Suche frei. Eine grobe obere Schranke dürfte mit Standardmitteln gehen (Hoeffding und Summe über alle Bäume),
sobald der mittlere Abstand je Merkmal nach unten abgeschätzt ist. Das ist eine Vermutung, nicht ausgeführt.

## 4. Was gelesen wurde

**Gelesen**

- Vu-Le, `fischer2025-correctness.2-global-flips/docs/paper.tex`, ganz; die Fragedateien `fischer2025-correctness.1` bis `.5`.
- Fischer/Kelk 1402.1553, die von der Suche ausgewählten Seiten; Radel/Sand/Steel 1306.1339, ganz; Scotland/Steel 1409.3274, große Teile;
  Capobianco 2025, ganz ohne Zusatzmaterial.
- Pomirleanu, `Counting_Proof.md`, bis auf die letzten Zeilen. Nichts übernommen, nur zitiert (alle Rechte vorbehalten).

**Nur Kurzfassung, README oder Auszug**

- Vu-Le, `steel2007-challenges.3`, `warnow1999.6`, `fischer2018.4`, `steel2006.2` und `.3`. Arvanitakis u. a. 2604.17461 (Einleitung und Auszüge).
- Pomirleanu, `Spine_Asymptotic.md` und README. Issue 5, Issue 4082 und die Pull Requests 807 und 808 nur als maschinelle Zusammenfassung der Webseite.
- Chai/Housworth 2011: nur über Suchtreffer und die Beschreibung bei Radel/Sand/Steel und Vu-Le.
- `gameruchral71-ctrl/parsimony-inadmissibility`: nur README. Andere Frage (Zulässigkeit von Sparsamkeit bei 4 und 5 Arten).

**Nicht erreichbar oder nicht durchsucht**

- Volltext Chai/Housworth (Springer verlangt Anmeldung). Zenodo 24766906 (Fehler 410; laut Titel fünf Arten, andere Frage).
- Goloboff/Wilkinson nicht erneut gelesen, die Angaben stammen aus der ersten Notiz.
- Palomar: Die Suchseite ließ sich diesmal nicht abfragen. Es gilt der Stand der ersten Notiz.
- MathSciNet und Google Scholar nicht durchsucht. Zenodo-Suche unbrauchbar (nur themenfremde Treffer).
- Zu Frage 2 brach **eine Websuche durch einen Sicherheitsfilter** ab (22.12.2026, zwischen 18:33 und 18:42 Uhr UTC, Kennung „bio“). Sie wurde nicht umformuliert und
  nicht wiederholt. Die Suche nach dem Lemma ist deshalb dünner als geplant, besonders bei Begriffen aus der Graphentheorie (Schnitte, Steinerbäume).

## 5. Suchumfang

arXiv-Schnittstelle (sieben Abfragen, neueste zuerst; Suche nach Wilde brachte nichts), Semantic Scholar (Zitate zu sechs Arbeiten), zbMATH (fünf Abfragen), alphaXiv (vier Suchen), Websuche (sieben
Anfragen, davon eine gesperrt), GitHub-Suche nach Repos, Code, Issues und Pull Requests, je nur die ersten Treffer. In allen Anfragen stand nur die mathematische
Frage, nichts über unser Ergebnis. Nirgends wurde etwas geschrieben.
