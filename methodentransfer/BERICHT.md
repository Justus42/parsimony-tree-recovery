# Methodentransfer aus anderen Gebieten: begründete Absage

Stand 23.12.2026, Claude Opus 5.6, zweiter Auftrag der Runde 10. **Weder die Vermutung noch J★ ist bewiesen, auch für kein neues Paar.**
Kein Mathematiker hat geprüft, niemand hat gegengelesen, nichts steht in Lean. Die Gegenbeispiele unten sind exakt gerechnet (`check.py`).

Frage: Gibt es in einem anderen Gebiet einen bewiesenen Satz mit derselben Bauart, dessen Beweis sich übertragen lässt?

## 0. Kurz

**Antwort: Ich habe keinen gefunden.** Drei Kandidaten passen gut, jeder bricht an einer benennbaren Stelle.

| Kandidat | Was er gäbe | Wo er bricht | Art des Befunds |
|---|---|---|---|
| 1. Newton-Ungleichungen, Lorentz-Polynome (Mason-Vermutung) | Je n genügt das größte k | Die starke Form ist **widerlegt ab n = 14**. Die schwache (log-konkav) hält überall, sagt aber nichts über die Lage des Gipfels | exakt, dazu Suche |
| 2. Schichtweises Paaren (LYM, Heiratssatz) | Direkter Austauschbeweis | Einzelne Blätter umfärben reicht nur bis n > 4v. Bei n = 24, k = 7 fehlt der Partner | exakt |
| 3. Rückkehr zur Mitte (Samuels, Das und Mulder, Karlin) | Dieselbe Aussage in der Statistik | „Höchstens k“ gilt immer. „Genau k“ braucht eine Ordnung (TP2), die **schon bei n = 6 falsch** ist | exakt |

**Brauchbar bleiben** vier schnelle Siebe (Abschnitt 1), an denen man künftige Ideen in Minuten prüfen kann.

**Bezeichnungen.** t = l(x,T), s = l(x,S), D_k = Σ_{t=k}(s − t), r_j = ½·Σ_{t ≤ j+1}(s − t). Es ist D_k = 2(r_{k−1} − r_{k−2}). Die Vermutung heißt
r_0 < r_1 < … < r_J mit J = ⌊(n − 6)/3⌋, der Gipfel von r liegt also frühestens bei J (`../ideen-andere-gebiete/BERICHT.md`).

## 1. Vier Siebe

Ein übertragbarer Satz muss alle vier überstehen.

- **A, Umrechnung.** Die Merkmale bilden eine Gruppe, t(x) ist dort die kleinste Zahl von Kantenaufteilungen, deren Summe x ist. In der Codierung heißt das Gewicht des Nebenklassenführers.
  Ersetzt man s durch t∘g mit einer umkehrbaren linearen Umrechnung g, bleiben Gruppe, Wortlänge und Verteilung erhalten. Trotzdem ist D_2 = −6 bei n = 9 möglich (Zeuge aus `../neuer-zugang/`, hier neu nachgerechnet).
  *Es fällt jeder Satz, der nur diese Struktur benutzt:* Decodierung nach kleinstem Abstand, Cayley-Graphen, Normen mit gleichem Kugelvolumen.
- **B, Grenze.** Bei n = 8, k = 2 verliert T gegen einen Nachbarbaum. *Es fällt jeder Satz, der n ≥ 3k + 3 nicht bemerkt.*
- **C, genau k.** Für „höchstens k“ und für jede Gewichtung, die mit t fällt, ist die Aussage trivial (`../neuer-zugang/`, Abschnitt 1). *Es fällt jeder Satz, der nur gemittelte Stufen sieht*, etwa die Gibbs-Ungleichung Σ z^t(s − t) ≥ 0 für 0 < z < 1.
- **D, ein Viertel.** Siehe Kandidat 2: *Es fällt jeder Austausch, der jedem Merkmal der Stufe k − 1 durch Umfärben eines Blatts eines der Stufe k zuordnet.*

## 2. Kandidat 1: Newton-Ungleichungen und Lorentz-Polynome

**Der fremde Satz.** Brändén und Huh, *Lorentzian polynomials*, Annals of Math. 192 (2020), arXiv 1902.03719. Für ein Matroid mit m Elementen sei I_j die Zahl der unabhängigen Mengen mit j Elementen. Dann ist I_j / C(m,j) log-konkav (starke Mason-Vermutung).
Ein Polynom in zwei Variablen mit Koeffizienten ≥ 0 ohne innere Nullen ist genau dann Lorentz, wenn seine Koeffizienten diese Ungleichung erfüllen (Beispiel 2.26 dort).

**Entsprechung.** I_j wird r_j, die Größe m wird eine Ordnung, die von n abhängt. Der Kirschenschritt passt formal: Die Klasse ist unter Produkten abgeschlossen (Folgerung 2.32 dort), also auch unter Multiplikation mit 1 + 2z.
In den vollständigen Läufen bis n = 8 und in Stichproben bei n = 9 und 10 hielt die Ordnung n − 5 ohne Ausnahme.

**Wo es bricht.** T sei eine Raupe, S entsteht, indem ein Endblatt ans andere Ende wandert. Für alle n von 9 bis 80 und für n = 120 und 240 gerechnet (`family.py`) ist

    r_0 = n − 3,   r_1 = (n − 3)(n − 5),   r_2 = (2n³ − 33n² + 178n − 315)/3.

- n = 14: r = 11, 99, 399, …, die Ordnung n − 5 = 9 ist verletzt.
- n = 18: r = 15, 195, 1287, …, und 2·15·1287 = 38610 > 38025 = 195². Damit scheitert **jede** Ordnung m. Wegen 2r_0r_2/r_1² → 4/3 bleibt das bei allen großen n so, sofern die drei Formeln allgemein gelten (abgelesen, nicht bewiesen).

**Was hält.** Die einfache Log-Konkavität r_j² ≥ r_{j−1}r_{j+1}, schon früher im Repo vermutet. Neu gesucht: gezielt bei n = 12, 14, 15 (größter Quotient 0,404, 0,467, 0,489, erlaubt ist 1) und 831 große Zufallspaare bis n = 119, kein Verstoß.
In der Raupenfamilie steigt der Quotient bis 0,958 bei n = 240. Ein Beweis hat also für große n immer weniger Spielraum.

**Warum das nicht reicht.** Log-Konkavität sagt, dass r nur einen Gipfel hat. Dann genügt je n das größte erlaubte k. Wo der Gipfel liegt, sagt sie nicht, und genau das ist die Vermutung.

**Mehr Variablen.** Der Beweis bei Brändén und Huh läuft über ein Polynom in vielen Variablen und Ableitungen. Die naheliegende Übersetzung ist „Ableiten = Blatt weglassen“. Übrig bleiben dann die Vierergruppen von Blättern, die T und S verschieden aufteilen. Sie müssten die Basen eines Matroids sein.
**Das ist schon bei sechs Blättern falsch** (`check.py`, Punkt 6). Eine andere Übersetzung habe ich nicht gefunden.

## 3. Kandidat 2: Stufen paaren

**Der fremde Satz.** In vielen geordneten Mengen lässt sich jede Stufe unterhalb der größten umkehrbar in die nächste abbilden (Satz von Sperner und LYM-Ungleichung, *normalized matching*, aus dem Gedächtnis: Kleitman, Graham und Harper).
Neu gefunden: Y. Chen, *A local Hall transfer and the sharp size of top-heavy downsets* (alphaXiv, 16.12.2026, laut Autor mit KI erstellt und nicht begutachtet, dort in Lean). Dort vererbt sich eine Heiratsbedingung von einer Stufe auf die darunter.

**Entsprechung.** Stufe v sind die Merkmale mit t = v, Nachbarn entstehen durch Umfärben eines Blatts. Das passt gut, weil sich dabei l in **jedem** Baum um höchstens 1 ändert, also auch in S. Das Flusslemma in `../schranke-5k/` ist eine schwache Form davon.
Die Stufen wachsen bis etwa n/3, das ist die richtige Grenze.

**Wo es bricht.** Klebe v Viererblöcke ((a,b),(c,d)) mit Farben 0,0,1,1 an einen beliebigen Baum. Dann ist n = 4v, t = v, und **kein einziges** Umfärben erhöht t (Merkmal bekannt aus `../versuche/neuer-zugang.md`). Dieses Merkmal hat keinen Partner in Stufe v + 1.
Für den Schritt nach k = v + 1 liegt das im Bereich n ≥ 3k + 3, sobald k ≥ 7 ist (n = 24, k = 7).

**Lesart.** Das erklärt, warum im Repo Wege über einzelne Blätter bei etwa 4k hängen bleiben (`../versuche/2026-12-22-4k-fuer-alle-k.md`). Man müsste mehrere Blätter zugleich umfärben. Dann kann sich l in S um mehr als 1 ändern, und die Entsprechung verliert ihren Vorteil.
Nicht ausgeschlossen ist ein Paaren, das die wenigen Merkmale ohne Partner gesondert zählt. So arbeitet `../schranke-3k-eps/`, und das gibt nur Aussagen für große k.

## 4. Kandidat 3: Rückkehr zur Mitte

**Die fremden Sätze.** Dieselbe Bauart: zwei Größen t und s mit gleicher Verteilung, gefragt ist der Mittelwert von s bei gegebenem t.
- Samuels, *Statistical reversion toward the mean: more universal than regression toward the mean*, American Statistician 45 (1991) 344–346. Für „höchstens k“ statt „genau k“ gilt die Rückkehr immer. Das ist genau unsere triviale Zeile.
- Das und Mulder, *Regression to the mode*, Statistica Neerlandica 37 (1983) 15–20: Bei „genau k“ geht es zum **Gipfel**, nicht zum Mittelwert.
- Karlin (*Total Positivity*, aus dem Gedächtnis), für die Fassung mit bedingten Verteilungen Dümbgen und Mösching, arXiv 2209.07868: Ist die gemeinsame Verteilung TP2 (größeres t macht größeres s in einem starken Sinn wahrscheinlicher), dann steigt der bedingte Mittelwert von s mit t.

Von Samuels, Das und Mulder kenne ich nur Kurzfassungen, die Volltexte waren nicht erreichbar.

**Entsprechung zu Das und Mulder (kurzer Handbeweis).** Ist |s − t| ≤ 1 für alle x, etwa bei Nachbarbäumen, sei a_k = #{t = k, s = k + 1}. Dann ist D_k = a_k − a_{k−1}.
*Beweis.* D_k = #{t = k, s = k + 1} − #{t = k, s = k − 1}. Weil t und s gleich verteilt sind, ist #{t ≤ k − 1 < s} = #{s ≤ k − 1 < t}, also a_{k−1} = #{t = k, s = k − 1}. ∎
T gewinnt also genau so lange, wie a_k wächst. Für allgemeine Paare tritt r an die Stelle von a. Das ist die schon bekannte Umformung „Vermutung = Lage eines Gipfels“, nur mit Namen aus der Statistik.

**Wo es bricht.**
- TP2 ist falsch für 98 von 210 Paaren bei n = 6 und für 86.055 von 88.000 bei n = 10 (Paar = jede Form von T mal S, bei n = 9 und 10 zufällige S).
- Schon „der bedingte Mittelwert von s steigt mit t“ ist falsch (36 von 210 bei n = 6).
- „E[s | t = k]/k fällt mit k“ ist falsch (12 von 210 bei n = 6).
- Auch wo TP2 gilt, folgt nur Monotonie, nicht die Lage des Gipfels.

## 5. Weitere geprüfte Gebiete

| Gebiet und Satz | Entsprechung | Woran es scheitert |
|---|---|---|
| Bewertungsregeln (Gneiting und Raftery 2007), quadrierte Abstände (Schoenberg) | Der Vorsprung wäre ein quadrierter Abstand zwischen Bäumen, dann nie negativ | Vier Bäume mit sechs Blättern, k = 1, Gewichte (−2, 3, −3, 2): Summe +4 statt ≤ 0 (`check.py`, Punkt 2) |
| Optimale Punktmengen (Cohn und Kumar, arXiv math/0607446), LP-Schranken nach Delsarte | T minimiert viele Kosten zugleich, Beweis über ein duales Programm | Braucht feste Vorzeichen der Fourier-Koeffizienten von l. Schon bei vier Blättern ist einer positiv. Die Fassung ohne Vorzeichen ist `../neuer-zugang/`, dort fehlt eine Formel für alle n |
| Kanalcodierung (Helleseth, Kløve, Levenshtein 2005; Yasunaga und Fujiwara, arXiv 0804.4042) | t ist das Gewicht des Nebenklassenführers im Schnittcode von T, die Führer bilden ein nach unten abgeschlossenes System | Sieb A |
| Konvexe Geometrie, duale gemischte Volumina (Lutwak) | Unter Körpern gleichen Volumens ist die mittlere Norm auf dem Rand von K für K selbst am kleinsten. Beweis durch Strecken | Sieb A. Strecken einer Stufe gibt es bei Merkmalen nicht |
| Statistische Physik: Gibbs-Ungleichung, Nishimori-Linie, Spingläser | t ist die Grundzustandsenergie, T das wahre Modell | Sieb C. Von „im Mittel k“ zu „genau k“ kommt man nur für große k (`../ohne-glattheit/`) |
| Viele Kopien zusammenkleben (*tensor power trick*) | Verluste mitteln sich weg | Führt von „genau k“ zurück zu „im Mittel k“, Sieb C |
| Steins Methode mit gleichen Randverteilungen (Röllin, arXiv math/0611050) | E[s − t \| t] ungefähr linear in t | Der Satz schließt von der Linearität auf die Normalverteilung, wir bräuchten die Umkehrung samt genauem Fehler |
| Harte Lefschetz-Sätze, sl₂-Darstellungen (Stanley) | Koeffizienten wachsen bis zur Mitte | Braucht Symmetrie um die Mitte. r ist nicht symmetrisch, etwa (1, 8, 12) |
| Satz von Pólya über positive Polynome | Faktor (1 + 2z)^a macht Koeffizienten positiv | Ohne scharfe Grenze, Sieb B. Der Faktor steckt schon in P\* |
| Darstellungen der symmetrischen Gruppe | Merkmale zerfallen in Teile mit zwei Zeilen, T und S durch Umbenennen verbunden | Führt auf die quadratische Form der ersten Zeile. Sie hat bei n = 6 bis 9 beide Vorzeichen (Gleitkomma, nicht abgelegt) |

Rauschen, reelle Nullstellen, Konkavität in k und Entropie waren schon vorher gefallen (`../versuche/`).

## 6. Eigener Versuch: Gegenrichtung der Newton-Ungleichung

Idee: r mit der Folge b_j = 2^j·C(N − j, j) vergleichen (Paarungen auf einem Weg, der knappe Nachbarbaum (2,2,2,n−6) hat genau N = n − 7). Fiele r_{j+1}/r_j **höchstens** so schnell wie bei b mit N ≥ n − 7⅔ und wäre r_1/r_0 ≥ 2(N − 1), dann folgte die Vermutung für alle k aus den ersten beiden Zahlen (überschlagen, nicht ausgeführt).
- Der Anfang ist falsch: In der Raupenfamilie ist r_1/r_0 = n − 5, nötig wäre knapp 2n.
- Der Vergleich danach auch: Der nötige Wert N − n sinkt in der Suche auf −8,44 bei n = 18 (Gleitkomma).

Beide Fehler treten bei verschiedenen Paaren auf und könnten sich ausgleichen. Eine gemeinsame Fassung habe ich nicht.

## 7. Empfehlung

1. **Keinen dieser Wege weiterverfolgen.** Alle liefern höchstens die Form von r, keiner die Lage des Gipfels bei n/3.
2. Neue Ideen zuerst durch die vier Siebe schicken.
3. Falls jemand die Log-Konkavität von r beweisen will: Das wäre ein echter Baustein (je n nur ein k), aber nicht der schwere Teil. Ein Beweis darf keine binomiale Verstärkung benutzen.

## 8. Umfang, Grenzen, Wiederholen

Gesucht mit Websuche und alphaXiv, etwa 20 Anfragen, auf Englisch. Nicht durchsucht: MathSciNet, zbMATH, Google Scholar. Mit „aus dem Gedächtnis“ oder ohne Fundstelle genannte Sätze (Karlin, Kleitman, Graham und Harper, Lutwak, Schoenberg, Stanley, Pólya, Nishimori) wurden nicht nachgeschlagen.
Dass es keinen passenden Satz gibt, ist damit nicht gezeigt.

```
cd methodentransfer                      # Python 3 mit numpy, g++
python3 check.py                         # 1 s, exakt, alle Gegenbeispiele (Sankoff)
python3 family.py                        # Raupenfamilie bis n = 240
python3 screen.py 8 0 ; python3 screen.py 10 8000        # Abschnitt 4 (Fitch)
g++ -O3 -march=native -std=c++17 -o /tmp/search search.cpp && /tmp/search 14 200 40 12   # Suchen, Arten stehen im Kopf
python3 large.py 77 25                   # große Paare, benutzt ../ideen-andere-gebiete/large_pairs.py
```
Ausgaben in `ergebnisse/`. Suchen mit Zeitgrenze liefern je nach Rechner andere Umfänge. Alle Programme stammen aus derselben Sitzung, `check.py` benutzt ein anderes Verfahren als die übrigen.

**KI-Nutzung:** Text, Rechnungen und Programme stammen von Claude Opus 5.6. Aus dem Repo von Pomirleanu wurde nichts benutzt.
