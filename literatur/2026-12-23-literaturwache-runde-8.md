# Literaturwache zu Runde 8

Stand: 23.12.2026, etwa 14 Uhr. Nur Neues seit den Notizen vom 22.12.2026. Erstellt mit KI (Claude), kein Mathematiker hat die Notiz geprüft.
Fremde Beweise wurden nicht nachgeprüft.

## Ergebnis

1. **Keine neue fremde Lösung gefunden**, auch keine teilweise.
2. **Frage 1:** Ein Schritt wie J∃ oder J_Σ wurde **nicht gefunden**. Das ist kein Beweis, dass es ihn nicht gibt (Suchumfang in Abschnitt 5).
3. **Frage 2:** Ein fertiger Satz, der auf F passt, wurde nicht gefunden. **Ein Werkzeug passt genau auf unser u:** Die Koeffizienten von u, u² und
   u³ sind Momente bekannter Dichten auf einem festen Intervall, mit geschlossener Formel. Ob das bei P⁺ hilft, ist offen (Abschnitt 3).
4. **Quelle für die Submodularität:** Steel und Faller haben sie 2008 bewiesen (Abschnitt 4).

## 1. Neues seit dem 22.12.2026

| Wo | Befund |
|---|---|
| arXiv 2403.01282, 1808.07098, 2408.07011 | keine neue Fassung (v5, v2, v2) |
| Neue Arbeiten zu Parsimonie bei Stammbäumen | keine nach 2610.41725 (30.10.2026, schon notiert) |
| `vltanh/phylogenetics-open-questions` | unverändert, `a657f5fb` (19.12.2026) |
| `sparklesviii23/solved-conjectures` | `13083952` (23.12.2026), neue Commits nur zu anderen Themen |
| Palomar | „maximum parsimony“, „parsimony“, „fitch“, „buneman“: kein Eintrag. Beide fremden Repos: kein Eintrag |
| GitHub | die Codesuche findet zur Vermutung weiter nur die beiden bekannten Repos |
| GitHub, neu gesehen | `formal-phylogenetics`: 40 Repos mit Lean-Formalisierungen. In zwei Listen geplanter Arbeiten (Kombinatorik, Statistik) steht keine der drei Arbeiten oben |

## 2. Frage 1: Kirsche aus beiden Bäumen entfernen

Gesucht war: {i,j} ist Kirsche in T, in S beliebig. Beide Bäume werden verkleinert, und der Vergleich läuft über alle Merkmale mit k Änderungen.

| Arbeit | Was dort steht | Unterschied zu J∃ / J_Σ |
|---|---|---|
| Fischer 2019, 1808.07098, Beweis von Satz 3 | **Am nächsten.** Nimmt aus T und S dasselbe Blatt einer Kirsche von T weg, die S nicht haben muss. Teil A (gleiche Zustände) gewinnt mindestens 4, Teil B (verschiedene) verliert höchstens 2 | nur k = 2. Der Vorsprung des kleineren Paars geht nur als „≥ 0“ ein. Teil B wird direkt abgezählt, nicht mit S ohne beide Blätter verglichen |
| Kelk, Fischer, Moulton, Wu, 1512.07459, Satz 4.1; Jones, Kelk, Stougie, 2004.02298, Regel 1 | gemeinsame Kirschen und Teilbäume verkleinern, die größte Differenz d_MP bleibt gleich | Kirsche muss in **beiden** Bäumen liegen. Maximum über ein Merkmal, beliebig viele Zustände, keine Summe |
| Fischer, Galla, Herbst, Steel, 1406.0217 | vergleicht die Längen zufälliger Merkmale auf zwei Bäumen. Bei einem TBR-Schritt ist die Differenz symmetrisch verteilt, sonst nicht immer (Gegenbeispiel n = 6) | keine Rekursion, keine Aussage bei festem k |
| Boes, Fischer, Kelk, 1506.06404 | Zahl der Zustände für d_MP | keine Kirschen, keine Summe |
| vltanh, `RESEARCH_CHECKPOINT.md` im Paket `fischer2025-correctness.4…` | gemeinsame Kirsche mit verschiedenen Zuständen entfernen: A_≤k geht in A_≤(k−1) über | Kirsche in beiden Bäumen, nur Eindeutigkeit. Dort selbst als bekannt eingestuft (Qian/Wu/Xie) |
| sparklesviii23, `No_Common_Cherries.md` (nur zitiert) | k = 3 ohne gemeinsame Kirsche, durch Verrechnen fehlender Kanten | keine Verkleinerung beider Bäume |

Eine Formel für die **gemeinsame** Verteilung der Änderungszahlen auf zwei festen Bäumen wurde nicht gefunden.

**Folge:** J∃ und J_Σ sind nach dieser Suche nicht als bekannt zu behandeln. Eine Verallgemeinerung von Fischers Schritt sollte Fischer 2019 nennen.

## 3. Frage 2: Lauter positive Koeffizienten

### 3a. Passt genau auf u: Raney-Zahlen als Momente

**Quelle:** Młotkowski, Penson, Życzkowski, „Densities of the Raney distributions“, arXiv 1211.7259, Sätze 2.3, 2.4 und 4.2.

- u² = 1 + 2wu³ heißt: u² = B(2w), wobei B = 1 + x·B^{3/2}. Das ist die dort behandelte Reihe mit p = 3/2.
- Für 0 < r ≤ p sind die Koeffizienten von B^r **Momente** eines Wahrscheinlichkeitsmaßes auf [0, 3√3/2], also Integrale von x^m gegen eine
  nichtnegative Dichte. Für uns heißt das: [w^m]u^e = 2^m ∫ x^m W_e(x) dx für e = 1, 2, 3.
- Für p = 3/2 stehen die Dichten zu e = 1, 2, 3 dort als elementare Formeln.

**Eigene Bemerkung, nicht geprüft:** Aus u² = 1 + 2wu³ folgt 1/u = u − 2wu². Damit lässt sich für jedes feste Paar (T, S) schreiben
F = a(w) + b(w)·u + c(w)·u² mit Polynomen a, b, c. Oberhalb der Grade von a, b, c gilt dann

    [w^m]F = 2^m ∫ x^m · ( b(1/(2x))·W_1(x) + c(1/(2x))·W_2(x) ) dx.

Ist die Klammer auf dem ganzen Intervall ≥ 0, sind alle diese Koeffizienten ≥ 0. Aus unendlich vielen Ungleichungen würde **eine** Ungleichung
in x plus endlich viele Anfangswerte. **Grenzen:** Die Bedingung ist hinreichend, nicht nötig. Die Grade wachsen mit n, und eine Aussage für alle
Bäume folgt daraus nicht. Für J∃ und J_Σ ginge dasselbe mit der Differenz.

**Probe** (kurzes Programm, nicht abgelegt): Koeffizienten von u^e für e = 1, 2, 3, 7, −4 und 1/u = u − 2wu² exakt bis Ordnung 29. Die Momente von W_1
und W_2 numerisch für m = 0, 1, 2, 5, 10, Abweichung unter 10⁻⁶ relativ. Die Formel für F wurde nicht an Baumpaaren erprobt.

### 3b. Andere Methoden

| Methode | Quelle | Gelesen | Passt sie? (Einschätzung) |
|---|---|---|---|
| Bekannte positive Bausteine: Summen und Produkte, Mischen von Randfällen, Nullstellen reeller Polynome | Yu, 1910.05880 (Vermutung von Gillis, Reznick, Zeilberger) | ganz | Nur als Muster. Dort eine symmetrische Familie, bei uns hängt R vom Baumpaar ab. Bausteine nutzt das Projekt schon |
| Potenzen von Polynomen zu Graphen, etwa aufspannende Bäume; Integraldarstellungen | Scott, Sokal, Acta Math. 213 (2014); Salazar, 2606.26275 | nur Kurzfassung von Salazar, Scott/Sokal nur als Zitat | Unklar. Sterne und Blätter lassen sich dort schrittweise entfernen. F ist aber keine Potenz eines solchen Polynoms |
| Rationale Funktionen und ihre Diagonalen | Straub, Zudilin, 1312.3732 | nur Kurzfassung | Eher nicht, F ist nicht als solche Diagonale bekannt |
| Schranken für Folgen mit linearer Rekursion | Mezzarobba, Salvy, 0904.2452; Hagihara, 2611.10920 | nur Kurzfassung | Für ein festes Paar denkbar (ab welcher Ordnung gilt es sicher), nicht für alle Bäume zugleich |

## 4. Quelle für die Submodularität

Steel, Faller, „Markovian log-supermodularity, and its applications in phylogenetics“, arXiv 0805.2936 (2008), **Satz 3.2**: Für jeden Baum T und
Blattmengen Y, Z gilt l(Y) + l(Z) ≥ l(Y ∪ Z) + l(Y ∩ Z), wobei l(Y) die Änderungszahl der Färbung mit Zustand 0 genau auf Y ist. Der Beweis geht über
ein Markov-Modell und den Vier-Funktionen-Satz von Ahlswede und Daykin. Aussage (b) in `neuer-zugang/BERICHT.md` ist davon ein Spezialfall. Die Arbeit
ist dort nicht genannt.

Derselbe Satz 2.1 gibt für **einen** Baum Ungleichungen zwischen Wahrscheinlichkeiten von Blattmustern. Für zwei Bäume steht dort nichts.

## 5. Suchumfang und Lücken

- **Durchsucht:** arXiv (neueste zuerst), alphaXiv, Websuche, Palomar, GitHub (Code und Repos), zbMATH (nur Autoren Fischer und Wu, Jahrgang 2026).
- **zbMATH:** Themensuchen brachen mit Serverfehler ab. Bei Wu, Qian und Xie nur der bekannte Aufsatz „Can you tell a tree from its branches?“.
- **Zitate** (Semantic Scholar): 2408.07011 nur die beiden schon bekannten Arbeiten. Für 2403.01282 kam eine leere Liste, das kann eine Lücke
  der Datenbank sein. 1808.07098 war gesperrt (zu viele Anfragen).
- **Nicht erreichbar:** Wus Seite an der Shanghai Jiao Tong University (Netzwerkregel), Kauers/Zeilberger zu einem positivitätserhaltenden Operator
  (Project Euclid, Zugriffsschutz), Issues der beiden fremden Repos.
- **Nicht durchsucht:** MathSciNet, Google Scholar. Von Goloboff und Wilkinson wurde nichts Neues geprüft.
- **Gelesen** wurden in Abschnitt 2 die Teile zu Beweis oder Regel, nicht jede Arbeit ganz. Moulton/Wu 2015 (Grundlage der Teilbaumregel) nur als Zitat.
