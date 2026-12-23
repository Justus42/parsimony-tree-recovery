# Die Ungleichung aus Lemma 3 für große k, mit und ohne Submodularität

Stand 23.12.2026, **Claude Opus 5.5**, Beweiser in Runde 7. Übernommen von einem Thread mit Opus 5.6, den ein Sicherheitsfilter zweimal
abgebrochen hatte (Zwischenstand in den Projektdateien, `runde7-ungleichung/STAND.md`). Bei dieser Arbeit hat kein Filter eingegriffen.
Baut auf `../BERICHT.md` (Lemma 3, Satz 1, Satz 2) und `../../kleine-k/BEWEIS.md` (Bezeichnungen) auf.

**Status: alles hier ist behauptet, nichts ist geprüft.** Die linearen Programme sind in **Gleitkomma** gerechnet. Das ist ein Hinweis, kein
Beleg. Exakt (ganze Zahlen) ist nur die Suche nach zwei Merkmalen in Abschnitt 2. Kein Mathematiker und keine zweite Sitzung hat etwas davon
gelesen, nichts steht in Lean. Für kein neues Paar (n, k) ist die Vermutung damit bewiesen.

## 0. Kurz

1. **Der Angriff auf die Ungleichung mit Blattpaaren ist gescheitert.** Gesucht war für große k eine Mischung mit gleichen Paarzahlen und E ≤ 0.
   Keine gefunden: weder exakt mit zwei Merkmalen (alle Formen bei n = 15 und 18, Stichproben bei 21 und 24) noch mit linearen Programmen an
   gleichmäßigen Formen bis n = 24, k = 7 (ab n = 21 nur in der engen Fassung |σ − t| ≤ 1). Ab n = 18 bleibt (k − 1)·E/c dort zwischen 0,95 und 1,65. Der knappste Nachbarbaum hat 1. Ein Einbruch mit
   wachsendem k ist nicht zu sehen. **Die Ungleichung mit Blattpaaren ist damit weder bewiesen noch widerlegt.**
2. **Submodularität beseitigt die bekannten Hindernisse, schon ohne Blattpaare.** An den neun Formen aus Satz 1 (n = 15, k = 4) steigt der
   kleinste Wert von E/c von −1 auf 1/3 = 1/(k − 1) (acht Formen) bzw. 0,52, nur mit Nachbarn. Das ist der Wert des knappsten Nachbarbaums, also
   bestmöglich. Ebenso bei den Formen aus Satz 2 (n = 18: von −1 auf 1/4, n = 21: von −0,17 auf 0,20). Bei (12, 3) sind alle 37 Formen positiv,
   und an gleichmäßigen Formen bis n = 24 bleibt der Wert mit Submodularität und nur Nachbarn positiv. Bei den Formen aus Satz 2 und den
   gleichmäßigen Formen ist das nur in der engen Fassung gerechnet, also eine obere Schranke. Ein kleinerer Wert ist dort nicht ausgeschlossen.
3. **Ganz ohne w geht es auch mit Submodularität nicht.** Bei (24, 7), drei Äste mit je 8 Blättern, fällt der Wert auf −0,054, wenn die Paarzahlen
   nicht nach w getrennt werden. Mit der **Änderung** von w allein bleibt er positiv (0,176).
4. **Einen Beweis der Ungleichung für alle k habe ich nicht.** Abschnitt 6 nennt die einfachste Fassung, die alle Rechnungen überstanden hat, und
   was ein Beweis bräuchte.

Die Werte stehen in `ergebnisse/`, die Programme daneben (Abschnitt 7).

## 1. Was gerechnet wird

Bezeichnungen wie in `../BERICHT.md`: t = l(·, T), Merkmale bis auf Farbtausch, w die Zahl der Blätter der selteneren Farbe, *zulässig* heißt
Werte 1 bis w und Schrittweite höchstens 1 beim Umfärben eines Blatts. σ ist eine Mischung zulässiger Funktionen neben t, τ ebenso.
E = Σ_{t = k} (σ − k) und c = #{t < k ≤ σ}, beide gemittelt. Lemma 3 dort: Gilt E ≥ q·c für alle (σ, τ) mit gleichen Paarzahlen, dann gibt es für T
gegen dieselbe Form eine Tabelle mit ε = q. Umgekehrt gibt es keine Tabelle, sobald ein Paar E ≤ 0 bei c > 0 hat.

Gerechnet wird immer **T gegen dieselbe Form**, der schwierigste Fall in `../BERICHT.md`. „rad“ sagt, welche Paarzahlen gleich sein müssen:
0 = nur am selben Merkmal (φ), 1 = auch an Nachbarn (θ), 2 = auch an Blattpaaren (η). Standard ist die Trennung nach (w(x), w(y) − w(x)) wie in
`../../kleine-k/BEWEIS.md`.

**Neu gegenüber dem Zwischenstand von Runde 7:**

- `lemma3_cone.py` rechnet über **alle** Mischungen, nicht nur über σ mit |σ − t| ≤ 1. Mischungen werden durch q_x(L) = P(σ(x) ≥ L) beschrieben.
  Die Bedingungen 0 ≤ q ≤ 1, q_x(L + 1) ≤ q_x(L) und q_x(L) ≤ q_y(L − 1) für Nachbarn bilden eine Netzwerkmatrix, ihre Ecken sind also genau die
  zulässigen Funktionen. E und c verschwinden bei σ = τ = t und sind linear. Das kleinste E/c ist deshalb das Minimum über den Kegel der
  zulässigen Richtungen bei t (Charnes und Cooper), normiert durch c = 1. Nur Bedingungen, die bei t mit Gleichheit gelten, gehen ein.
- Die Fassung in `../suche/tan.py` (|σ − t| ≤ 1) lässt die Bedingungen u_x + d_y ≤ 1 für Nachbarn mit gleichem t und u_x + d_x ≤ 1 weg, die zur
  Hülle gehören. Hier sind sie dabei. Mit `tangent=True` rechnet `lemma3_cone_sym.py` diese engere Fassung. Sie schränkt den Gegner ein, ihr Wert
  ist also eine **obere** Schranke für den vollen Wert. Ein negativer Wert widerlegt trotzdem. Bei (18, 5) war der Unterschied 0,2500 gegen 0,2489.
- `lemma3_cone_sym.py` fasst Merkmale nach Symmetrien von T zusammen (Bahnen aus `../suche/sym.py`). Das ändert den Wert nicht.
- **Submodularität** (`sub`): Für σ und τ wird zusätzlich im Mittel σ(x_aa) + σ(x_bb) ≤ σ(x_ab) + σ(x_ba) verlangt, für je zwei Blätter und feste
  übrige Farben. Echte l(·, S) erfüllen das (`../../neuer-zugang/BERICHT.md`, (b)). In der Bilanz entspricht das zusätzlichen Gewichten λ ≥ 0 auf
  solchen Vierecken, je Form getrennt. Diese Gewichte sind linear in σ, also bleibt auch die Rechnung mit Minimalschnitten (Lemma 2 in
  `../../kleine-k/BEWEIS.md`) möglich. Lemma 3 gilt mit derselben Begründung weiter.

**Proben** (`ergebnisse/kontrollen.txt`): Bei (8, 2) und (11, 3) gibt das Programm genau bei den Formen einen Wert ≤ 0, an denen die Vermutung
falsch ist (Form 3 bzw. 4, 13, 14, wie in `../../kleine-k/ergebnisse/gegenprobe.txt`), mit und ohne Blattpaare. Die Fassung mit Symmetrien stimmt bei
(12, 3) mit der ohne überein, in allen vier Varianten. Für die Form aus zwei Ästen mit je drei Kirschen kommt ohne Blattpaare 0,417 heraus wie in
`../BERICHT.md`.

## 2. Zwei Merkmale mit Blattpaaren (exakt)

Satz 1 in `../BERICHT.md` hebt ein Merkmal x₀ von k − 1 auf k und senkt ein Merkmal x₁ von k auf k − 1, mit σ = τ. Mit Blattpaaren ändern sich auch
die Paarzahlen an allen Merkmalen im Abstand 2. Rechnet man das wie dort durch, müssen für jede Änderung δ ≠ 0 von w die Werte von t im Abstand 1 und 2
bei x₀ und x₁ gleich oft vorkommen. Bei δ = 0 dürfen k − 1 und k gegeneinander getauscht sein, alle anderen Werte müssen gleich oft vorkommen.
Dazu: x₀ hat keinen Nachbarn mit t = k − 2, x₁ keinen mit t = k + 1, w(x₀) = w(x₁), und x₀ und x₁ liegen mindestens 3 auseinander.
Dann ist E = −1 und c = 1, es gibt also keine Tabelle.

`two_char_eta.py` sucht solche Paare über alle Merkmale und rechnet jeden Treffer mit einem eigenen, rekursiven Fitch-Programm und der Definition der
Paarzahlen nach (`ergebnisse/zwei_merkmale.txt`):

| n, k | Bäume | ohne Blattpaare | mit Blattpaaren |
|---|---|---|---|
| 15, 4 | alle 265 Formen | 9 (genau die aus Satz 1, Probe) | 0 |
| 18, 5 | alle 2.410 Formen | nicht gerechnet | 0 |
| 21, 6 | 2 gleichmäßige und 40 zufällige Bäume | 2 | 0 |
| 24, 7 | 3 gleichmäßige und 40 zufällige Bäume | 0 | 0 |

Ein zufällig gewähltes Paar besteht die Nachrechnung nicht (0 von 40), die Nachrechnung lehnt also falsche Paare ab.

## 3. Mit Blattpaaren, große k

Kleinster Wert von (k − 1)·E/c, T gegen dieselbe Form, rad 2, ohne Submodularität (`ergebnisse/gross_k_mit_blattpaaren.txt`). „voll“ = alle
Mischungen, „eng“ = |σ − t| ≤ 1.

| n, k | Form | Bahnen | (k − 1)·E/c |
|---|---|---|---|
| 12, 3 | zwei Äste ((c, c), c) | 90 | 0,858 (voll) |
| 15, 4 | drei Äste mit je 5 Blättern | 181 | 2,975 (voll) |
| 18, 5 | drei Äste ((c, c), c) | 579 | 0,996 (voll), 1,000 (eng) |
| 21, 6 | drei Äste mit je 7 Blättern | 4.217 | 0,993 (eng) |
| 24, 7 | vier Äste ((c, c), c) | 7.425 | 0,949 (eng) |
| 24, 7 | drei Äste mit je 8 Blättern | 922 | 1,650 (eng) |
| 27, 8 | drei Äste mit je 9 Blättern | 6.621 | nicht gelöst |

Bei (21, 6) stand im Zwischenstand nur „mindestens 0,075“. Die Werte bei (24, 7) stimmen mit `../BERICHT.md` überein (0,158 und 0,275 vor dem Faktor 6).
Bei (27, 8) brach das Innere-Punkte-Verfahren zweimal mit einem numerischen Fehler ab, das Simplexverfahren erreichte die Zeitgrenze von 27 Minuten.
Sein letzter Zwischenwert (−0,39) ist nur eine untere Schranke für das Minimum und sagt über das Vorzeichen nichts. Drei Äste aus je drei (c, Blatt) bei
(27, 8) haben 170.687 Bahnen, dafür reichte der Speicher nicht.

**Einordnung.** Die Werte liegen bei den kirschenreichen Formen nahe 1, also nahe beim knappsten Nachbarbaum, und fallen mit k nicht erkennbar.
Das spricht dafür, dass die Ungleichung mit Blattpaaren für diese Formen mit q ≈ 1/(k − 1) gilt. Es sind aber nur sieben Formen, alle sehr
gleichmäßig, und die Zahl der Bahnen begrenzt die Rechnung auf n ≤ 27. Eine Mischung, die nur von t und wenigen örtlichen Größen abhängt, ist in
diesen Programmen enthalten, denn sie rechnen über **alle** Mischungen (die enge Fassung über alle mit |σ − t| ≤ 1).

## 4. Submodularität

**Die neun Formen aus Satz 1** (`ergebnisse/neun_formen_15_4.txt`, volle Mischungen):

| (15, 4), Form | nur φ | nur φ, mit Submodularität | mit Nachbarn | mit Nachbarn und Submodularität |
|---|---|---|---|---|
| 188, 189, 191, 241, 247, 251, 252, 254 | | | −1 | 1/3 |
| 239 | −1 | 0,258 | −1 | 0,518 |
| 252 | −1 | 0,246 | −1 | 1/3 |

1/3 = 1/(k − 1) ist der Wert des knappsten Nachbarbaums. Mehr kann keine Tabelle für diese Formen leisten. Das σ aus Satz 1 verletzt die
Submodularität: Bei allen neun Formen sind 52 bis 68 der 420 Vierecke an x₀ und x₁ verletzt. Submodularität verbietet also gerade, ein örtliches
Minimum von t allein anzuheben.

**Formen aus Satz 2** (`ergebnisse/satz2_formen_submodular.txt`, nur Nachbarn): Die Form aus `../pseudo/n18.txt` bei (18, 5) hat ohne Submodularität
−1 (voll und eng), mit Submodularität 1/4 = 1/(k − 1) (eng). Drei Äste mit je 7 Blättern bei (21, 6), wie `../pseudo/n21.txt`: ohne Submodularität
E/c = −0,1725 (eng, wie −0,172 in `../BERICHT.md`), mit Submodularität 0,1993, also (k − 1)·E/c = 0,996.

**Alle Formen bei kleinen n** (`ergebnisse/alle_formen_submodular.txt`, volle Mischungen, mit Submodularität):

- (8, 2) und (11, 3), wo die Vermutung teils falsch ist: Mit Nachbarn scheitern genau die Formen, an denen sie falsch ist. Nur mit φ scheitert
  bei (11, 3) zusätzlich Form 17 (−0,18). n = 11 liegt außerhalb des Bereichs der Vermutung.
- (12, 3), alle 37 Formen: mit Nachbarn und Submodularität alle positiv, kleinster Wert 0,450, oft genau 1/2 = 1/(k − 1). Nur mit φ und
  Submodularität ebenfalls alle positiv, aber knapp (kleinster Wert 0,053).

**Gleichmäßige Formen bis n = 24** (`ergebnisse/gross_k_submodular.txt`, eng), (k − 1)·E/c:

| n, k | Form | nur φ | mit Nachbarn |
|---|---|---|---|
| 12, 3 | zwei Äste ((c, c), c) | 0,186 | 0,916 |
| 15, 4 | drei Äste mit je 5 Blättern | 2,701 | 3,828 |
| 18, 5 | drei Äste ((c, c), c) | 0,774 | 0,929 |
| 21, 6 | drei Äste mit je 7 Blättern | nicht gerechnet | 0,996 |
| 24, 7 | drei Äste mit je 8 Blättern | 1,108 | 1,576 |

Vier Äste ((c, c), c) bei (24, 7) mit Submodularität brauchten mehr Speicher als vorhanden.

**Braucht man w?** (`ergebnisse/tabellen_ohne_w.txt`, mit Nachbarn und Submodularität, eng), (k − 1)·E/c:

| n, k | Form | nach (w, Änderung von w) | nur nach Änderung von w | gar nicht nach w |
|---|---|---|---|---|
| 12, 3 | zwei Äste ((c, c), c) | 0,916 | 0,916 | 0,641 |
| 15, 4 | Form 252 | 1,000 | 1,000 | 0,921 |
| 15, 4 | drei Äste mit je 5 Blättern | 3,828 | 2,924 | 2,168 |
| 18, 5 | drei Äste ((c, c), c) | 0,929 | 0,929 | 0,567 |
| 21, 6 | drei Äste mit je 7 Blättern | 0,996 | Zeitgrenze | nicht gerechnet |
| 24, 7 | drei Äste mit je 8 Blättern | 1,576 | 1,056 | **−0,326** |

Ohne jede Trennung nach w scheitert die Bilanz also bei (24, 7) auch mit Submodularität. Nur mit φ und ohne w schon früher (−0,875 bei derselben Form).
Die Änderung von w genügt bisher. Zur Probe ohne Submodularität und ohne w bei (9, 2): alle sechs Formen positiv. Die Bemerkung in
`../../kleine-k/BEWEIS.md`, ohne w gebe es schon bei (9, 2) keine Tabelle, betrifft also eine andere Fassung, das habe ich nicht weiter verfolgt.

## 5. Was daraus folgt

- **Schritt 1 des Vorschlags (angreifen) ist gescheitert**, im Sinn von: kein Gegenbeleg gefunden. Die Bilanz mit Blattpaaren ist für große k nicht
  erledigt, aber auch nicht widerlegt.
- **Schritt 2 (Submodularität) hat gewirkt.** Alle bekannten Hindernisse für die Bilanz ohne Blattpaare (Satz 1, Satz 2) verschwinden, die aus Satz 2 nur in der engen Fassung gerechnet. An den neun Formen
  wird der bestmögliche Wert 1/(k − 1) erreicht. Damit lohnt es sich, die Bilanz **mit Submodularität und nur Nachbarn** weiterzuverfolgen. Sie ist
  kleiner als die mit Blattpaaren: Die Tabelle hat nur φ und θ, dazu Gewichte auf Vierecken, die sich mit Minimalschnitten verrechnen lassen.
- Ganz ohne w geht es nicht. Eine Formel für alle k müsste also mindestens von der Änderung von w abhängen.

## 6. Ein Beweis für alle k?

Habe ich nicht. Die einfachste Fassung, die alle Rechnungen hier überstanden hat:

> **Vermutung U.** Sei n ≥ 3k + 3 und T ein Baum. σ und τ seien Mischungen zulässiger, submodularer Funktionen. Für jedes Paar von Werten (a, b) und
> jede Änderung δ ∈ {−1, 0, 1} von w kommen (t(x), σ(y)) und (τ(x), t(y)) über Nachbarn x, y = x^i mit w(y) − w(x) = δ gleich oft vor, ebenso
> (t(x), σ(x)) und (τ(x), t(x)) am selben Merkmal. Dann ist Σ_{t = k} (σ − k) ≥ q_k · #{t < k ≤ σ} mit einem q_k > 0.

Aus Vermutung U mit c ≥ 1 (Fall k − 1) folgt die Vermutung für (n, k), wie in `../BERICHT.md`, Abschnitt 5. Sie ist stärker als die Vermutung und
kann für große k falsch sein. Gerechnet, nur T gegen dieselbe Form und in Gleitkomma: genau diese Fassung (nur nach der Änderung von w getrennt) an fünf
Formen bis (24, 7), die etwas stärkere Fassung „nach w und Änderung von w getrennt“ zusätzlich an allen Formen bei (12, 3), den neun Formen aus Satz 1,
der Form aus Satz 2 bei (18, 5) und drei Ästen mit je 7 Blättern bei (21, 6). T gegen eine **andere** Form ist nicht gerechnet. Ein Beweis müsste erklären, warum Submodularität zusammen mit gleichen Nachbarzahlen das Anheben unter k bestraft. Einen
Ansatz dafür sehe ich nicht. Der nächste sinnvolle Schritt wäre, für (15, 4) **eine** gemeinsame Tabelle mit Submodularität und nur Nachbarn für alle
265 Formen zu suchen und exakt zu prüfen, und ihre Einträge auf eine Formel in a − k, b − k und δ zu untersuchen. Das ist aber wieder ein einzelnes
(n, k) und nur sinnvoll, wenn dabei eine Formel für alle k herauskommt.

## 7. Nachrechnen

    python3 two_char_eta.py 4 '<Baum>'                     # exakt, je Form unter 1 s bei n = 15
    python3 lemma3_cone.py 3 1 0 '<Baum>'                  # alle Merkmale, nur für kleine n
    python3 lemma3_cone_sym.py c8x3 7 2 0 tangent          # Symmetrien, Namen in SHAPES oder ein Baum
    python3 lemma3_cone_sym.py '<Baum>' 4 1 1              # mit Submodularität

Braucht numpy, scipy und highspy (Gleitkomma). Formenlisten aus `../../kleine-k/formen/shapes_15.txt` und `../../nachrechnung/trees.py`.
Rechenzeiten: Mit Submodularität bei n = 15 einige Minuten je Form, Fassungen mit vielen Bahnen (über 7.000) brauchen mehr als 16 GB Speicher.

## 8. Quellen und Einordnung

- Vermutung: M. Fischer, arXiv 2403.01282. Bilanz, Lemma 1 bis 3 und Satz 1, 2: `../../kleine-k/BEWEIS.md`, `../BERICHT.md` (Opus 5.6, behauptet).
- Submodularität von l(·, S): `../../neuer-zugang/BERICHT.md`, (b), Handbeweis dort.
- Charnes und Cooper, lineare Quotientenprogramme (1962), aus dem Gedächtnis zitiert, der Schluss in Abschnitt 1 braucht nur die Homogenität.
- Alles hier hat eine KI (Claude Opus 5.5) geschrieben und gerechnet. **Kein Mathematiker hat es geprüft.**
