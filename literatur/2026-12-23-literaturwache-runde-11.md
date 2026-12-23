# Literaturwache zu Runde 11

Stand: 23.12.2026, später Abend. Nur Neues seit der Notiz zu Runde 8 (`2026-12-23-literaturwache-runde-8.md`). Erstellt mit KI (Claude), kein Mathematiker hat die Notiz geprüft.
Fremde Beweise wurden nicht nachgeprüft.

## Ergebnis

1. **Keine neue fremde Lösung gefunden**, auch keine teilweise.
2. **Frage 1:** Der Satz aus Pull Request 170 (gleicher Restbaum) wurde **nicht gefunden**. Im selben Bereich n ≥ 3k + 3 ist fremd nur der Fall der
   Nachbarbäume (NNI) bekannt. Das ist kein Beweis der Neuheit (Suchumfang in Abschnitt 4).
3. **Frage 2:** Eine Ungleichung wie JQ, also Vorsprung über alle Merkmale mit k Änderungen gegen einen gewichteten Quartett-Abstand, wurde
   **nicht gefunden**, auch keine Kirschen-Induktion damit.
4. **Die Gewichte von Q haben einen Vorläufer:** In niedrigster Ordnung (z = 0) sind sie bis auf den Faktor 4 die Gewichte w_ext aus Waddell, 2609.00614
   (September 2026). Wer Q beschreibt, sollte die Arbeit nennen.

## 1. Neues seit Runde 8

| Wo | Befund |
|---|---|
| arXiv 2403.01282, 1808.07098, 2408.07011 | keine neue Fassung (v5, v2, v2) |
| Zitate (Semantic Scholar) | 2408.07011: nur die beiden bekannten. 2403.01282: wieder leere Liste, vielleicht eine Lücke der Datenbank. 1808.07098: 9 Einträge, davon einer bei uns noch nicht genannt (nächste Zeile) |
| Long, Wang, 2508.15533 (2025) | Wie viele Merkmale mit r Zuständen einen Baum **festlegen** (alle ohne Mehrfachänderung). Kein Vergleich von Baumlängen, für uns ohne Folgen |
| Neue Arbeiten der Autoren | Fischer und Wilde: nichts nach 2610.41725. Wu: 2612.09676 (Intervallgraphen, anderes Thema). Qian: nichts gefunden |
| `vltanh/phylogenetics-open-questions` | unverändert, `a657f5fb` (19.12.2026) |
| `sparklesviii23/solved-conjectures` | `0438e72a` (23.12.2026), den Commit-Titeln nach nur andere Themen |
| Palomar, GitHub | nichts Neues zum Thema, die Codesuche findet zur Vermutung weiter nur die beiden bekannten Repos |

## 2. Frage 1: Zwei Blätter einer Kirsche einzeln umsetzen

Gesucht war: T gewinnt über alle Merkmale mit genau k Änderungen gegen Bäume, die durch Umhängen (SPR, TBR) oder durch Versetzen einzelner Blätter entstehen.

| Quelle | Was dort steht | Verhältnis zu 170 |
|---|---|---|
| Fischer, 2403.01282 | Nachbarbäume (NNI), Bereich n ≥ 12k | anderer Vergleich, engerer Bereich |
| `vltanh/phylogenetics-open-questions` | NNI für n ≥ 3k + 3. Alle Bäume für 3n ≥ 25k + 1, dazu k = 2 (n ≥ 9) und k = 3 (n ≥ 21). Suche nach SPR, TBR, regraft in den Beweispaketen dazu: kein Treffer | deckt die Bäume aus 170 nur im engeren Bereich ab |
| Pomirleanu, `sparklesviii23/solved-conjectures` (nur zitiert) | k = 3 | nur dieses k |
| Fischer, 1808.07098 | k ≤ 2, n ≥ 9 | nur diese k |

**Folge:** 170 geht für k ≥ 4 im Bereich zwischen 3k + 3 und etwa 25k/3 über das hinaus, was wir gefunden haben.
Bei der Darstellung sollte der NNI-Satz von vltanh als nächster bekannter Fall genannt werden.

## 3. Frage 2: Vorsprung gegen gewichteten Quartett-Abstand

| Arbeit | Was dort steht | Unterschied zu JQ und Q | Gelesen |
|---|---|---|---|
| Deen, van Iersel, Janssen, Jones, Murakami, Zeh, 2211.00378, **Proposition 15** | Gibt es m Quartette, die beide Bäume verschieden gruppieren und deren „Beine“ (die Wege a–b und c–d) in T₁ disjunkt sind, dann gibt es ein Merkmal mit zwei Zuständen und Längenunterschied ≥ m/27. Im anderen Baum ist nichts verlangt | **ein** bestes Merkmal, nicht die Summe über alle mit k Änderungen. Zählt disjunkte Quartette, ohne Gewichte. Beweis durch Färben, ohne Kirschen-Induktion | Aussage, Beweis in Auszügen |
| Jones, Kelk, Stougie, 2004.02298, Lemma 3 | dasselbe mit Schranke m, wenn die Quartette in beiden Bäumen ganz disjunkt sind | wie oben | Runde 8 |
| Waddell, 2609.00614 | Gewichte für Quartette, je 1/2 pro innerem Knoten. Summenformeln und ein Beweis durch Zusammenziehen einer Kirsche | keine Parsimonie, kein Vergleich zweier Bäume | Auszüge, der Kirschenbeweis (Anhang A4) nicht |
| Bordewich, Gascuel, Huber, Moulton, IEEE/ACM TCBB 6 (2009) 110–117 | Suche mit SPR-Schritten nach der gewichteten Baumlänge aus Abständen (BME) findet bei exakten Abständen den richtigen Baum. Laut Suchergebnis war dasselbe für NNI damals offen | anderes Kriterium. Als Muster denkbar: Vergleich falscher Baum gegen richtigen mit Gewichten 2^(−Knotenzahl) | nur Kurzfassung laut Websuche, Volltext gesperrt |
| Pachter, 2608.03542 | größter Quartett-Abstand zweier Bäume ist (2/3 + o(1))·C(n,4) | ungewichtet, keine Parsimonie | nur Kurzfassung |

### Waddells Gewichte und Q

**Eigene Bemerkung, von Hand, nicht geprüft.** Waddell setzt w_ext(q) = 2^(−i), wobei i die Verzweigungsknoten auf den vier Wegen zu den Blättern von q zählt,
die beiden Treffpunkte mitgerechnet. Hängen an den vier Wegen b Teilbäume, ist i = b + 2.
In `frage-neu/BERICHT.md`, Abschnitt 2, hat q das Gewicht Π_B H_{|B|}(z). Für z = 0 ist H_d = 1/2 für alle d und u = 1, das Gewicht also 2^(−b) = 4·w_ext(q). Somit gilt

    Q(T,S) bei z = 0  =  4 · Σ w_ext(q),

summiert über die Quartette, die T durch genau eine Kante trennt und S anders gruppiert.

- **Gegenprobe:** Waddell zeigt, dass alle Quartette mit denselben zwei Treffpunkten zusammen w_ext = 1/4 haben. Für Nachbarbäume folgt Q = 1 bei z = 0.
  Das passt zu Q = ΠX_{d_i} mit X_d = 1.
- **Grenze:** Das betrifft nur die niedrigste Ordnung. Für z ≠ 0 hängen unsere Gewichte von den Größen der Teilbäume ab, das kommt bei Waddell in den gelesenen
  Teilen nicht vor. Reine Münzwurf-Gewichte, der „Vorläufer, der nicht trägt“ in `frage-neu`, scheitern dort am Kirschenschritt schon bei n = 7.
  Waddells Formeln helfen also höchstens am Rand.

## 4. Suchumfang und Lücken

- **Durchsucht:** arXiv, alphaXiv, Websuche, Semantic Scholar, zbMATH (zwei Themensuchen und Parsimonie-Arbeiten von 2026), Palomar, GitHub (Code und Repos), beide fremden Repos als Klon.
- **Nicht erreichbar:** Volltext von Bordewich u. a. (HAL, Netzwerkregel), Wus Seite an der Shanghai Jiao Tong University (Netzwerkregel).
- **Nicht durchsucht:** MathSciNet, Google Scholar, die Issues der beiden fremden Repos.
- Die Aussagen über die fremden Repos stützen sich auf ihre Beschreibungen und Textsuche, nicht auf nachgeprüfte Beweise.
