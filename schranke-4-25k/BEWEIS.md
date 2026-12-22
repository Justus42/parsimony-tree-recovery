# Sparsamkeit findet jeden Baum ab n ≥ 4,25k + 12

**Status: geprüft** (Satz und Folgerung in Abschnitt 1). Lean-Sätze `isUniqueMPTree_of_seventeen_mul_add_le`, `isUniqueMPTree_of_leafBound_le` und `isUniqueMPTree_of_nine_mul_add_le` in `../lean/Parsimony/SeventeenQuarters.lean`, Commit `29725c3`, Urteil in `../pruefungen/pr-052.md`. Der Lean-Beweis weicht an zwei Stellen ab: Die Tabelle ab k = 122 ist dort eine andere als `tabellen/ab122.json`, und statt Bernstein-Koeffizienten prüft er lineare Schranken. Den Papierbeweis unten mit `ab122.json` hat eine frische Sitzung auf Papier und Rechnung geprüft und keine Lücke gefunden (`../pruefungen/pr-043.md`). Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 5. Rechnergestützt, alle Tabellen mit Brüchen exakt nachgerechnet.

## 1. Aussage

Bezeichnungen wie in `../schranke-5k/BEWEIS.md`: T ≠ S sind ungewurzelte binäre Bäume mit denselben n benannten Blättern, t(x) = l(x, T), s(x) = l(x, S), A_k(T) = {x : t(x) = k}.

> **Satz.** Für k ≥ 1 und n ≥ (17k + 48)/4 ist Σ_{x ∈ A_k(T)} t(x) < Σ_{x ∈ A_k(T)} s(x). Für k = 2 bis 27 genügt schon n ≥ n_k:

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n_k | 11 | 16 | 21 | 26 | 31 | 35 | 40 | 45 | 50 | 54 | 58 | 63 | 68 |
| zum Vergleich 5k + 3 | 13 | 18 | 23 | 28 | 33 | 38 | 43 | 48 | 53 | 58 | 63 | 68 | 73 |

| k | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| n_k | 73 | 77 | 82 | 86 | 90 | 94 | 99 | 103 | 107 | 112 | 116 | 121 | 125 |
| zum Vergleich 5k + 3 | 78 | 83 | 88 | 93 | 98 | 103 | 108 | 113 | 118 | 123 | 128 | 133 | 138 |

Für k = 1 gilt er sogar für jedes n (Abschnitt 4, „Warum das genügt“).

Folgerung in einer Formel: Der Satz gilt auch für alle k ≥ 1 mit n ≥ 4,5k + 5.

**Was offen bleibt.** Der Bereich 3k + 3 ≤ n unter diesen Schranken, für k = 4 also n = 15 bis 20 (vorher bis 22). Die Vermutung ist nicht bewiesen.

**Einordnung.** Der Beweis verfeinert den von n ≥ 5k + 3. Übernommen sind Umfärben einzelner Blätter, die gleiche Verteilung und Schranke (D) (Vu-Le, Pomirleanu, Quellen in
`../schranke-5k/BEWEIS.md`), das Flusslemma und die Bilanz (dort, Abschnitte 3 und 5). Die Fassung von (D) mit −1 (Lemma 1 unten) haben Vu-Le und Pomirleanu schon, hier steht ein eigener Beweis.
Neu gegenüber dem Repo sind: eine einzige Bilanz für die ganze Summe statt der zwei Ungleichungen (U) und (L), beide Flüsse zugleich, und Tabellen, die nach unten linear weiterlaufen. Ob es dazu
Vorläufer gibt, ist nicht gesucht worden.

Für große k ist der Satz schwächer als Satz A in `../schranke-3k-eps/` (n ≥ (3 + ε)k). Dort ist aber nicht beziffert, ab welchem k er gilt. Hier gilt alles **für jedes k**.

## 2. Bekannte Hilfsmittel

u_T(x), d_T(x), z_T(x) zählen die Blätter, deren Umfärben t um 1 erhöht, senkt, nicht ändert, ebenso für S. Für jedes m ist #{t = m} = #{s = m}, also

    c_{k−1} := #{t ≤ k−1, s ≥ k} = #{t ≥ k, s ≤ k−1}.                                              (1)

> **Flusslemma** (`../schranke-5k/BEWEIS.md`, Abschnitt 3). Sei v ≥ 1 und n ≥ 4v + 2. Schickt jedes x mit Änderungszahl v eine Menge f(x) ≥ 0 zu gleichen Teilen an seine Nachbarn x^i mit Änderungszahl v + 1,
> dann bekommt jedes y höchstens (max f)/ρ_v, ρ_v = (n − 2v)/(2v + 2), Maximum über die Absender von y.

## 3. Die Driftschranke, um 1 schärfer

> **Lemma 1.** Sei v(x) ≥ 1. Dann ist u − d ≥ n − 4v, und ist n > 4v, sogar **u − d ≥ n − 4v + 1**.

*Beweis.* Der erste Teil ist (D). Ist n > 4v, so folgt u ≥ 1. Wurzle an einem Blatt i mit Status u. Es hat Farbe a, empfängt a, und v = Kosten(τ) für den Rest τ. Für einen Teilbaum τ, der von außen m empfängt und r
hinaufschickt, sei N(τ) die Zahl der Blätter, die ∗ empfangen, plus zweimal die Zahl der Blätter, die ihre Gegenfarbe empfangen. Behauptung: N(τ) ≤ 4·Kosten(τ) + K(m; r) mit

| | Kosten 0: r = m | r ≠ m, Farben | m = ∗ | Kosten ≥ 1: r = m Farbe | r ≠ m, Farben | m Farbe, r = ∗ | m = ∗ |
|---|---|---|---|---|---|---|---|
| K | 0 | 2 | 1 | −1 | 2 | −1 | 0 |

(Kosten 0 und r = ∗ gibt es nicht.) Für ein einzelnes Blatt stimmt das. Aus τ_1, τ_2 mit Nachrichten r_1, r_2 zusammengesetzt, empfängt τ_1 join(m, r_2) und τ_2 join(m, r_1), und zu prüfen ist
K(join(m, r_2); r_1) + K(join(m, r_1); r_2) ≤ 4·[r_1, r_2 Gegenfarben] + K(m; join(r_1, r_2)), jeweils mit der passenden Hälfte der Tabelle. Das sind 75 Fälle (`check_drift.py`).
Mit m = r = a und Kosten ≥ 1 ist z + 2d = N(τ) ≤ 4v − 1, denn i selbst zählt 0. Also u − d = n − z − 2d ≥ n − 4v + 1. ∎

Setze δ_v = 1 für n > 4v und δ_v = 0 sonst. Dann gilt immer u − d ≥ n − 4v + δ_v.

## 4. Eine Bilanz für die ganze Summe

Eine *Klasse* ist ein Paar (t, s) mit t, s ≥ 1. Jedes nicht konstante Merkmal gehört zu genau einer. Gegeben seien für jede Klasse Zahlen λ ≤ 0, α, β ≥ 0 (Ladungen), f, h ≥ 0 (Flüsse), für jede Zahl j ≥ 1 eine
Zahl g(j), und ein ε > 0. Es gelte:

- **(P)** Sind c und c' = c + (Δt, Δs) mit Δt, Δs ∈ {−1, 0, 1} Klassen, dann ist (λ_c + α_cΔt + β_cΔs) + (λ_{c'} − α_{c'}Δt − β_{c'}Δs) ≤ 0.
- **(F)** Aus f_c > 0 folgt n ≥ 4t + 2, aus h_c > 0 folgt n ≥ 4s + 2.
- **(B)** Für jede Klasse c = (t, s) ist

      [t = k](s − k) + g(t) − g(s) − ε·[t < k ≤ s] + f_c + h_c
        + nλ_c + α_c(n − 4t + δ_t) + β_c(n − 4s + δ_s) − (max f)/ρ_{t−1} − (max h)/ρ_{s−1}  ≥  0,

  mit max f über die Klassen (t − 1, s + e) und max h über die Klassen (t + e, s − 1), e ∈ {−1, 0, 1}. Ein leeres Maximum ist 0.

> **Bilanzlemma.** Dann ist Σ_{x ∈ A_k(T)} (s(x) − k) ≥ ε·c_{k−1}.

*Beweis.* Summiere über alle nicht konstanten x. (i) Jedes x legt auf die Umfärbung x → x^i die Ladung λ + αΔ_i t + βΔ_i s. Ist x^i nicht konstant, geben Hin- und Rückweg nach (P) zusammen höchstens 0. Ist x^i konstant, dann ist
t = s = 1, und die Ladung λ − α − β ist ≤ 0. Alle Ladungen zusammen sind also ≤ 0. Nach Lemma 1 legt jedes x mindestens nλ + α(n − 4t + δ_t) + β(n − 4s + δ_s). (ii) x schickt f_c an seine Nachbarn mit t + 1 und h_c an die mit
s + 1. Das geht wegen (F). Die andere Änderungszahl ändert sich dabei um höchstens 1, und nach dem Flusslemma erhält jedes y höchstens die beiden abgezogenen Terme. Alles Verschickte kommt an, also ist
Σ(f + h) ≤ Σ(Abzüge). (iii) Σ(g(t(x)) − g(s(x))) = 0, weil t und s gleich verteilt sind und auf den Konstanten beide 0 sind. Summiert man (B), bleibt die Behauptung. ∎

**Warum das genügt.** Für k = 1 ist s ≥ 1 auf A_1(T), und wegen eines fehlenden Splits gilt einmal s ≥ 2. Sei k ≥ 2, und für jedes j = 2, …, k gebe es eine Tabelle für das Paar (j, n). Es ist c_1 > 0
(`../schranke-5k/BEWEIS.md`, Abschnitt 2). Ist c_{j−1} > 0, so ist nach dem Lemma Σ_{t=j}(s − j) > 0. Also gibt es x mit t = j, s ≥ j + 1, das heißt c_j > 0. So kommt man bis c_{k−1} > 0, und das Lemma für k gibt den Satz.
Die Tabellen für j < k gelten bei demselben n, weil die Schranken mit k wachsen.

**Wachsendes n.** Ist zusätzlich **(M)** λ + α + β ≥ 0 in jeder Klasse, bleibt eine Tabelle für alle größeren n gültig: Die Ladung in (B) wächst je Blatt um mindestens λ + α + β, δ und ρ fallen nicht, (F) bleibt richtig, (P) enthält n nicht.

## 5. Die Tabellen

Schreibe i = t − k, j = s − k. Gespeichert sind ganze Zahlen über einem gemeinsamen Nenner Q: kλ, kα, kβ, f, h je Klasse, g je Stufe. Klassen, die fehlen, haben überall 0. Das sind alle mit i = j oder i·j > 0.
Ein Eintrag hat fünf Zahlen in der Reihenfolge kλ, kα, kβ, f, h. Am unteren Ende bei s < k hat er zehn: erst die fünf Grundwerte, dann die fünf Steigungen.

- **Oberes Ende.** Der letzte Index R steht für alle größeren i bzw. j. In dieser Zeile ist α = 0 und f = 0 (bzw. β = 0 und h = 0), darum hängt (B) dort nicht weiter von t (bzw. s) ab.
- **Unteres Ende bei t < k.** Der erste Index −L steht für alle kleineren i. (B) wird dabei nur leichter: n − 4t wächst, 1/ρ_{t−1} fällt.
- **Unteres Ende bei s < k.** Hier ist s − k für t = k nach unten unbeschränkt. Deshalb laufen die Werte linear weiter: Wert(i, −L − m) = Grundwert + m·Steigung für m ≥ 0.
- **k = 2 bis 27:** je eine Tabelle für n = n_k (`tabellen/k02.json` bis `k27.json`), mit (M) für alle n ≥ n_k. Bis k = 12 ist kein unteres Ende nötig.
- **k = 28 bis 121:** vier Tabellen (`ab028`, `ab045`, `ab056`, `ab081`), jede für einen Bereich. Geprüft wird jedes k einzeln bei n = ⌈(17k + 48)/4⌉.
- **k ≥ 122:** eine Tabelle für alle k (`ab122.json`). Mit u = 1/k und n = 17k/4 + 12 ist

      nλ = kλ·(17/4 + 12u),   α(n − 4t + δ_t) = kα·(1/4 + (12 − 4i + δ_t)u),   1/ρ_{k+i−1} = (2 + 2iu)/(9/4 + (14 − 2i)u),

  ebenso für s. Dabei ist δ_t = 1, wenn n > 4t schon für k = 122 gilt (dann für alle k ≥ 122), sonst wird 0 eingesetzt. Dieses δ wird gebraucht, ohne das +1 aus Lemma 1 reichen die Tabellen nicht. Nach Multiplikation mit den zwei positiven Nennern ist (B) ein Polynom vom Grad ≤ 3 in u. Es ist ≥ 0 auf [0, 1/122], wenn seine Bernstein-Koeffizienten es sind, notfalls nach Halbieren. Am unteren Ende
  j = −L − m wird 1/ρ_{s−1} durch den größeren Wert bei m = 0 ersetzt. Dann ist die linke Seite ein quadratisches Polynom in m. Der Koeffizient von m² ist 4u·(Steigung von kβ) ≥ 0, die beiden anderen werden wie oben geprüft.

`check_tables.py` prüft das alles exakt. Es ist aus dem Bilanzlemma geschrieben und benutzt keinen Code des Suchprogramms. Damit ist der Satz bewiesen, soweit die Prüfung stimmt. ∎

## 6. Rechenproben

```
python3 -I check_tables.py       # exakt, nur Standardbibliothek, etwa 20 s. Das ist der Beweisteil.
python3 check_drift.py           # Tabelle zu Lemma 1, dazu alle Baumformen und Merkmale bis n = 11
python3 check_balance.py         # Bilanz an echten Baumpaaren, etwa 10 s
python3 make_tables.py           # Suche der Tabellen (scipy), dem muss man nicht trauen
```

`check_drift.py` und `check_balance.py` brauchen zusätzlich `../nachbarweg/blocklib.py` und numpy, `check_tables.py` nicht.

`check_balance.py` geht für zufällige Baumpaare bei k = 2, 3, 4 am Rand (n = 11, 12, 16, 17, 21) jedes Merkmal einzeln durch: Ladungen zusammen ≤ 0, alles Verschickte kommt an, (B) stimmt mit den wirklichen statt den
geschätzten Werten. 101 Paare, keine Abweichung. Das ist ein Hinweis, kein Beleg.

**Ein eigener Fehler unterwegs:** In der ersten Fassung war s − k am unteren Ende abgeschnitten. Die Tabellen dazu hätten für k > R nichts bewiesen. Deshalb gibt es jetzt die linear weiterlaufenden Werte.

## 7. Grenzen

- **Unter 4k geht es so nicht.** Das Flusslemma mit einzelnen Blättern endet bei n = 4v + 2, siehe `../schranke-5k/BEWEIS.md`, Abschnitt 9.
- **Zwischen 4k und 4,25k** gibt dasselbe Programm für einzelne große k noch etwas her (Fließkomma, nicht exakt geprüft): n ≥ 435 für k = 100, 1262 für k = 300, 2082 für k = 500. Der Abstand zu 4k wächst etwa wie k^(2/3).
- **Bessere Flüsse** würden für kleine k helfen. Nimmt man probeweise an, der Fluss verliere nur 10 % gegen das bestmögliche Verhältnis |A_{v+1}|/|A_v|, käme das Programm auf 19 statt 21 für k = 4 und 28 statt 31 für k = 6. In kleinen
  Bäumen gibt es viel bessere Aufteilungen als „zu gleichen Teilen“ (n = 12, v = 2: höchstens 0,36 je Empfänger statt 0,61). Eine Regel, die das für alle Bäume beweist, fehlt.

## 8. Was ein Prüfer besonders ansehen sollte

1. Bilanzlemma, Teil (i): konstante Nachbarn, und dass jedes nicht konstante x eine Klasse mit t, s ≥ 1 hat.
2. Lemma 1: die Tabelle, und dass v ≥ 1 wirklich gebraucht wird.
3. Abschnitt 5: Decken die geprüften Klassen alle t, s ab, vor allem am unteren Ende bei s < k?
4. `check_tables.py`: Entspricht (B) dort genau (B) hier? Stimmt die Bernstein-Prüfung?
