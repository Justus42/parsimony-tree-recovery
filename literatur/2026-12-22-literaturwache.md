# Literaturwache Stufe 0, 22.12.2026

Geschrieben von Claude Opus 5.6. Kein Mathematiker hat diese Notiz geprüft. „Behauptet“ heißt: Die Quelle sagt es, dieses Projekt
hat es nicht nach Abschnitt 4 des Protokolls geprüft.

## Kurzfassung

1. **Ganze Vermutung (n ≥ 3k + 3, alle Bäume): keine Lösung und kein Gegenbeispiel gefunden.**
2. **Stufe 1 ist anderswo behauptet**, samt Lean-Beweis: Nachbarbäume im ganzen Bereich n ≥ 3k + 3.
3. **Beide Varianten von Stufe 2 sind anderswo behauptet:** k = 3 ab n = 12, und alle Bäume für 3n ≥ 25k + 1 (C = 25/3 plus Rest).
4. Offen bleibt danach für alle Bäume der Bereich 3k + 3 ≤ n < (25k + 1)/3 ab k = 4.
5. `ZIEL.md` stimmt mit Fischers Original überein, mit den Anmerkungen unten.
6. Goloboff und Wilkinson 2018 ist reine Computersuche. Ihre Tabelle passt genau zur Grenze n = 3k + 3.

Die Funde 2 und 3 liegen nur auf GitHub, sind nicht begutachtet und zum Teil ausdrücklich mit KI entstanden.

## 1. Fremde Teillösungen

### vltanh/phylogenetics-open-questions (The-Anh Vu-Le), Stand a657f5fb, Lizenz Apache 2.0

**a) Nachbarbäume.** `answers/packages/fischer2025-correctness.4-nni-parsimony-bound`, Manuskript vom 29.11.2026, dort „Claimed“.
„Draft prepared with AI assistance“; laut README ohne menschliche Zeile-für-Zeile-Prüfung.

- Für k ≥ 2 und n ≥ 3k + 3 gewinnt T gegen jeden NNI-Nachbarn. Für jedes k ≥ 2 gibt es bei n = 3k + 2 einen besseren Nachbarn
  (Teilbaumgrößen 2, 2, 2, 3k − 4). Für k = 1 ist der Abstand immer 2.
- Beweis: dieselbe Polynomformel wie in `ZIEL.md`. Schlüssel ist P_a·P_b = P_(a+b) + 4x²·P_(a−2)·P_(b−2) in der dortigen Zählung
  (P_m für einen Weg mit m Knoten). Unter allen Wegwäldern mit N ≥ 3j + 1 Knoten hat der einzelne Weg den kleinsten Abstand
  benachbarter Koeffizienten, und der ist positiv. Induktion über (N, Zahl der Wege). Reelle Nullstellen werden nicht gebraucht.
- Zusatz: Für **höchstens** k Änderungen ist T gegen alle Bäume nie schlechter, für jedes n. Gleichstand nur bei gleichem A_≤k. Mit
  Qian/Wu/Xie, Satz 1.2, folgt Eindeutigkeit ab n ≥ 2k + 5.
- Lean: laut README 48 Aussagen gebaut, nur die drei Standardaxiome. **Hier nicht nachgebaut.** `sorry` steht nur in der
  Aufgabendatei `Challenge.lean`. Die Änderungszahl ist dort über Fitchs Rekursion definiert; dass sie gleich dem Minimum über alle
  Fortsetzungen ist, steht nicht in Lean. Unser Protokoll (Abschnitt 4, Punkt 3) verlangt hier mehr.

**b) Alle Bäume.** `answers/packages/fischer2025-correctness.2-global-flips`, erster Commit 14.12.2026, vier Seiten.

- T gewinnt gegen jeden anderen Baum, wenn k = 1; k = 2 und n ≥ 9; k = 3 und n ≥ 21; oder **3n ≥ 25k + 1**. Das enthält Fischers
  Bereich aus Satz 3, jetzt für alle Bäume, und einen Beweis für k = 2 ohne Computersuche.
- Idee: Sei P_j die Summe der Verschlechterungen (s − t)⁺ über A_j(T). Beide Bäume haben gleich viele Merkmale je Änderungszahl.
  Daraus folgt Abstand_k ≥ P_k − Σ_(j<k) P_j. Umfärben einzelner Blätter gibt
  3(n − 4j − 4)·P_j ≤ 6(j + 1)·P_(j+1) + 2(j + 2)·P_(j−1). Für 3n ≥ 25k + 1 wächst P_j damit mindestens um den Faktor 2.
- Lean prüft die Rechenschritte. Die Eigenschaften der Bäume gehen als Voraussetzungen ein (`TreeData`, `Input` in `Model.lean`).
  Ein vollständiger Lean-Beweis ist das also nicht.
- Dasselbe Repo führt Vermutung 2 im Übrigen als offen (`questions/fischer2025-correctness.3.json`).

### sparklesviii23/solved-conjectures (Vlad-Andrei Pomirleanu), Stand cdf0899d, alle Rechte vorbehalten

`results/phylogenetics/fischer-k3`, seit 27.11.2026, dort „Proved“ und „Not yet independently refereed“.

- **k = 3 für alle Bäume ab n = 12**, also die genaue Grenze der Vermutung.
- Schritt 1: Haben T und U eine gemeinsame Kirsche {x, y}, gilt
  Abstand_3(T, U) = Abstand_3(T−y, U−y) + 2·Abstand_2(T−xy, U−xy). Es genügen also Paare ohne gemeinsame Kirsche.
- Schritt 2: 12 ≤ n ≤ 21 per Computer, 44.561 Baumformen. Schritt 3: n ≥ 22 als Zählbeweis mit vielen Fällen.
- Lean prüft nur Hilfssätze, nicht den Satz.
- Die Notizen dort geben auch eine Schranke für jedes k ≥ 2 an: n ≥ max(48(k−1)², 2^k·(k−1)). Für alle k ist b) stärker.
- Kein Code von dort übernehmen (Rechte).

### Eigene schnelle Gegenprobe (Hinweis, kein Beleg)

Eigenes Fitch-Programm, nicht im Repo abgelegt:

- NNI-Formel in 56 Fällen direkt ausgezählt, alle stimmen. Alle Größenmuster bis n = 40 im Bereich n ≥ 3k + 3 positiv (43.001 Fälle).
  Gegenbeispiel bei n = 3k + 2 für 2 ≤ k < 30 bestätigt.
- Die Schranken aus b) hielten an 60 zufälligen Baumpaaren mit n = 9 bis 13 (312 Fälle der zweiten Ungleichung).

Beim Lesen von b) habe ich in Abschnitt 4 (Rekursion und Schlussrechnung) keinen Fehler gefunden. Lemma 1 und Abschnitt 3 habe ich gelesen, aber nicht
Schritt für Schritt nachvollzogen. Beim k = 3-Beweis habe ich nur die Notizen gelesen, die Programme und Zertifikate nicht.

## 2. Fischer 2019 (arXiv 1808.07098v2), ganz gelesen

**Satz 3:** Für n ≥ 9 ist T der einzige sparsamste Baum für A_2(T). Folgerung 1 gibt k = 1 für alle n, Folgerung 2 die Kombinationen
mit höchstens zwei Änderungen. Merkmal und Gegenstück (a und b vertauscht) zählen dort **einmal** (Blatt 1 trägt a).

**Beweis:** Induktion über n. Der Anfang n = 9 ist eine **Computersuche** (Goloboff/Wilkinson, von Fischer wiederholt).
Im Schritt hat T eine Kirsche [1, n+1]. A_2(T) zerfällt in Teil A (beide Blätter gleich) und Teil B (verschieden).

| Schritt | Trägt für allgemeines k? |
|---|---|
| Zerlegung: A entspricht A_k(T−y), B sind zwei Kopien von A_(k−1)(T−xy) | Ja (Wilde/Fischer, Lemma 2 in 2408.07011) |
| Teil A: T ist nach Induktion der beste Baum | Ja, wenn der Satz für (n−1, k) gilt. **Am Rand n = 3k + 3 fehlt er** |
| U hat dieselbe Kirsche: beide Teile per Induktion | Ja; (n−2, k−1) bleibt im Bereich |
| U ohne diese Kirsche: Teil A kostet U mindestens 4 mehr, über vier eigens gebaute Merkmale mit drei a | Idee ja, Zahl 4 nur k = 2 |
| U ohne diese Kirsche: Teil B bringt U höchstens 2 Gewinn | **Nein.** Nutzt, dass B aus Kanten besteht und eine Änderungszahl nur von 2 auf 1 sinken kann |
| Anfang per Suche | Nur für ein festes k; für alle k bräuchte man unendlich viele Anfänge |

Kern für allgemeines k ist also: U ohne gemeinsame Kirsche, und der Verlust in Teil A muss den Gewinn in Teil B schlagen. Genau diesen
Fall behandelt der k = 3-Beweis oben mit Zählung und Computer. Beweis b) geht einen anderen Weg und braucht keine Kirschen.

Fischer zeigt außerdem: Für n = 2k, k ≥ 3 gibt es verschiedene Bäume mit gleichem A_k. Für n = 8, k = 2 gewinnt ein Nachbar 99 zu 100.

## 3. Goloboff und Wilkinson 2018 (doi 10.1016/j.ympev.2018.01.020), ganz gelesen

Volltext frei im CONICET-Archiv (hdl 11336/86348). Die Zusatzdateien mit den Skripten habe ich nicht gesehen. t ist dort n, s ist k.

**Behauptung:** Für s ≤ 0,25·t ist T der einzige sparsamste Baum für A_s(T), einzige Ausnahme t = 8. Dasselbe soll für Likelihood gelten.

**Alles davon ist Computersuche, kein Beweis:**

- Alle Baumformen bis t = 20, für t = 20 und s ≥ 7 nur 200 zufällige Formen. Bis t = 28 nur Stichproben.
- Den besten Baum sucht das Programm TNT. Ob diese Suche exakt oder heuristisch war, steht nicht im Text. Ein „+“ in Tabelle 1 hängt daran.
- Für die Zahl 1/4 gibt es eine anschauliche Begründung (Änderungen müssen mindestens 3 Knoten auseinanderliegen). Die Autoren nennen sie
  selbst „informal“ bzw. „general argumentation“ und wünschen sich am Ende eine formale Analyse.

**Tabelle 1 passt genau zu Vermutung 2, nicht zu 1/4.** Zahlen: Formen mit T als einzigem besten Baum / T gleichauf / T nicht bester.

| k | alle Formen gelingen ab | bei n = 3k + 2 | bei n = 3k + 1 |
|---|---|---|---|
| 2 | 9 | 10 / 0 / 1 | 0 / 3 / 3 |
| 3 | 12 | 80 / 3 / 15 | keine gelingt |
| 4 | 15 | 813 / 0 / 170 | keine gelingt |
| 5 | 18 | 8911 / 0 / 1994 | keine gelingt |
| 6 | (n = 21 nicht gerechnet) | 102676 / 0 / 25236 | keine gelingt |

Die Schwelle liegt in jedem gerechneten Fall bei n = 3k + 3. Schon bei n = 3k + 1 gelingt dort **kein** Baum als einziger bester, für
s ≥ 0,3·t ist T laut Text nie auch nur gleichauf. Das ist für Ausbauziel 3 nützlich.

**Weitere Aussagen, ebenfalls ohne Beweis:**

- **Stichproben:** Ein Teil der Merkmale aus A_k(T) genügt meist. Für ihr eigenes Bauverfahren mit s = t/4 nennen sie mindestens 3t Merkmale für
  „hohe Wahrscheinlichkeit“. Das betrifft Ausbauziel 2.
- **Vier Zustände:** Alle Formen bis t = 12. Maßgeblich sind die **zusätzlichen** Schritte e ≤ 0,25·t, also s ≤ 0,25·t + 3. Bei zwei Zuständen
  ist e = s − 1. Die Kurzfassung sagt durchgehend „extra steps“, der Text rechnet bei zwei Zuständen mit s.

## 4. Abgleich von ZIEL.md mit Fischer 2025 (arXiv 2403.01282v5, ganz gelesen)

**Stimmt:** Baum, Merkmal, Änderungszahl, A_k, „gewinnt“ (einziger sparsamster Baum), Vermutung 2 mit 1 ≤ k ≤ (n − 3)/3,
Vermutung 1 schwächer für k ≥ 2, k = 1 und k = 2, die Schranke aus Satz 3, n ≥ 12k.

**Anmerkungen:**

1. **Gleichung (4) bei Fischer zählt doppelt.** Beim Erhöhen je eines k_i kommt dasselbe Tupel mehrfach vor. Beispiel: Größen (1, 1, 3, 3),
   k = 3: richtig 8, Gleichung (4) gibt 16. Satz 3 bleibt richtig, weil der Beweis nur den ersten Summanden nutzt, und der ist
   eindeutig. Auch Satz 4 bleibt richtig. Die Formel in `ZIEL.md` ist die richtige, folgt aber nicht wörtlich aus (4), sondern aus der einfachen
   Zählung. vltanh weist auf dieselbe Stelle hin.
2. **Zählweise:** 2019 zählt Merkmal und Gegenstück einmal, 2025 und `ZIEL.md` beide. Das ändert nur den Faktor 2.
3. **Satz 4** gibt für jedes n ≥ 8 genau ein passendes k zwischen (n − 4)/2 und n/2 (Tabelle 1 dort) und mindestens einen Baum T, nicht alle.
4. **„Bekannt“ ist überholt**, falls die Funde aus Abschnitt 1 stimmen. Das betrifft auch die Stufen 1 und 2 im Protokoll.

Zu `START.md`: Qian/Wu/Xie, Satz 1.2 mit |X| ≥ 2l + 5 gilt für A_≤l und für A_(l+1). Für genau k Änderungen heißt das n ≥ 2k + 3 (k ≥ 2).

## 5. Weitere Quellen

| Quelle | Gelesen | Ergebnis |
|---|---|---|
| Qian, Wu, Xie, Manuskript (Datei split202507.pdf von Justus) | S. 1–4 und 24–27 | Nur Eindeutigkeit, nichts zu Sparsamkeit |
| Wilde, Fischer, arXiv 2408.07011v2 | S. 1–5 und Ausblick | Eindeutig ab n ≥ 2k + 3. Rekonstruktion durch Sparsamkeit nur für k ≤ 2 und Nachbarbäume bekannt |
| Wilde, Fischer, arXiv 2303.03238 | nur Ausblick | nennt Vermutung 1 als offen |
| Wilde, Fischer, arXiv 2610.41725 | nur Ausblick | Netzwerke, nicht unsere Frage |
| Steel, Charleston 1995; Qian, Wu, Xie, Proc. Edinb. Math. Soc. | nein | nur als Zitat gesehen |

## 6. Suchumfang

- **arXiv** (Schnittstelle, neueste zuerst): „maximum parsimony“ mit „phylogenetic“, „parsimony score“, Autoren Fischer, Wilde, Wu.
  Qian und Xie nur über Wu.
- **Zitate** (Semantic Scholar) von 1808.07098, 2408.07011, 2303.03238, 2111.04385 und Goloboff/Wilkinson. Für 2403.01282 kam eine leere
  Liste, das kann eine Lücke der Datenbank sein.
- **zbMATH**, **Palomar** („parsimony“, „phylogenetic“, beide fremden Repos: kein Eintrag), **alphaXiv**, **Websuche**.
- **GitHub-Codesuche** mit elf Suchbegriffen, je nur die ersten Treffer. Nur dort lagen die Teillösungen.
- **Nicht durchsucht:** MathSciNet, Google Scholar, GitHub-Issues der beiden fremden Repos.

## 7. Folgen für den nächsten Schritt (Vorschlag)

- Über das Ziel entscheidet Justus (Protokoll, Abschnitt 7, Fall 1). Stufe 1 und 2 wären nur noch Nachprüfung oder eigene
  Formalisierung, kein neues Ergebnis.
- Vor jedem Aufbau darauf sollte ein Prüfer Beweis b) lesen. Er ist kurz und trägt am meisten.
- Neu wäre: C unter 25/3 drücken, k = 4 ab n = 15, oder die ganze Vermutung. Ebenso ein vollständiger Lean-Beweis von b) mit echten Bäumen.
