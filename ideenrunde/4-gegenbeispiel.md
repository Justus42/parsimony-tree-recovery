# Ideenrunde, Thema 4: Gegenbeispiel zur Vermutung selbst suchen

Rolle: Gegenspieler, Claude Opus 5.6, 23. und 24.12.2026. Alles hier ist Rechnung. Nicht gegengelesen, kein Mathematiker hat
geprüft, nichts steht in Lean.

## Ergebnis

**Kein Gegenbeispiel gefunden. Das ist kein Beleg für die Vermutung.** Keiner der vier Suchwege lohnt aus meiner Sicht eine Fortsetzung in
dieser Größe (Abschnitt 4).

| | n = 18, k = 5 | n = 21, k = 6 | n = 24, k = 7 |
|---|---|---|---|
| kleinster gefundener Vorsprung E | 224 | 1.344 | 8.448 |
| E je Merkmal, E/N_k | 0,34 % | 0,26 % | 0,21 % |
| E je Betrag, r = E/Σ\|W\| | 1/9 | 1/11 | 1/13 |
| Abstand e in Blättern (Abschnitt 1) | 0,866 | 0,835 | 0,813 |
| derselbe Tausch, ein Blatt weniger (n = 3k+2) | r = −1/13 | r = −1/17 | r = −1/21 |
| kleinstes r und e an einem **anderen** Paar | 0,1121 und 0,8649 | 0,0918 und 0,8342 | **0,0761 und 0,8055** |

Die ersten fünf Zeilen gehören jedes Mal zum bekannten Nachbartausch mit Größen (2, 2, 2, n−6). Dass E dort 2^{k−1}·Cat(k−1) ist, steht schon in
`../rand-ab-k5/BERICHT.md`. Für ein einzelnes Umhängen ist die Vermutung in Lean geprüft, hier kann also kein Gegenbeispiel liegen.
Die letzte Zeile gehört zu zwei Nachbartauschen an verschiedenen Enden. Relativ gemessen ist dieses Paar bei e immer, bei r ab k = 7 knapper als der einzelne Tausch.
Bei k = 7 ist es eine Kette aus Kirschen mit je einem Tausch an beiden Enden (E = 16.472, mit beiden Programmen gezählt).

**Der Vorsprung ist im Verhältnis klein, aber an diesen Paaren nicht zufällig klein:** Ein einziges Blatt weniger, und T verliert.

## 0. Suchideen vor dem Lesen von `versuche/`

Geschrieben und committet, als nur `lageanalyse/BERICHT.md`, Abschnitt 5, gelesen war (dazu die automatisch geladene
`CLAUDE.md` und der Auftrag, der die Namen V, N, K mit Blattzahlen nennt).

Bezeichnung: `D_k(T,S) = [zᵏ]Δ(T,S) = Σ_{l(x,T)=k} (l(x,S) − k)`. Die Vermutung sagt `D_k > 0` für n ≥ 3k+3.

**Vorüberlegung, wo es eng wird.** Der Mittelwert von l über alle Färbungen ist etwa (3n−2)/9. Am Rand k = (n−3)/3 liegt k also
nur 7/9 unter dem Mittel. Sind l(x,S) und l(x,T) fast unabhängig, ist l(x,S) − k im Mittel etwa 7/9, das ist bequem.
Eng wird es, wenn S und T stark korrelieren: Dann ist der lineare Anteil (1−ρ)·7/9 klein, und die Schiefe
(Terme dritter Ordnung, E[(l_T−μ)²(l_S−l_T)]) kann ihn auffressen. Beide Anteile wachsen gleich schnell mit der Zahl
unabhängiger Umbaustellen. Entscheidend ist also das *Verhältnis* pro Umbaustelle, nicht die Größe des Baums.

**Maßzahlen.** `D_k` allein ist ein schlechtes Suchziel (klein schon, weil sich S und T kaum unterscheiden). Ich nehme
1. `r = D_k / Σ_{l(x,T)=k} |l(x,S)−k|`, liegt in [−1,1], Verstoß genau bei r ≤ 0;
2. `D_k / N_k` mit N_k = Zahl der Merkmale mit Wert k (für den Bericht);
3. die Nullstelle k* von D_k in k, linear interpoliert. `e = 3k* − n + 3` ist über alle n vergleichbar, Verstoß bei e ≤ 0.

### Idee A: Lokale Suche über alle Baumpaare mit Ziel r
Welche Paare: beliebige, n = 18, 21, 24, Start zufällig und nahe beieinander, Umhängen einzelner Teilbäume in S und T.
Warum: setzt keine Vermutung über die Form voraus. Schnellster Test: alle 2ⁿ⁻¹ Färbungen bitparallel, für festes T nur
die Maske l_T = k zählen. Geschätzt einige zehntausend S je Sekunde bei n = 18.

### Idee B: Gemeinsame Blöcke als Gewichte
Welche Paare: zwei kleine Bäume auf m = 7 bis 9 Stellen ohne gemeinsame Kirsche, an jeder Stelle hängt in beiden derselbe Block
der Größe bᵢ. Warum: Bis sechs Blöcke ist die Vermutung bewiesen, ab sieben nicht. Der Beitrag eines Blocks hängt nur von
seiner Größe ab (zwei Polynome: Fitch-Menge eindeutig oder {0,1}). Damit genügen 3ᵐ Zustände statt 2ⁿ, und alle
Größenverteilungen lassen sich durchgehen, auch für große k. Die Gleichheit bei vier Zweierblöcken deutet auf Größe 2 als
gefährlichste Wahl. Schnellster Test: m = 7 vollständig, alle Paare, Blockgrößen 1 bis 4.

### Idee C: Von den Verstößen bei n = 3k+2 aus
Welche Paare: alle, die bei n = 3k+2 verletzen, nach r sortiert, dann ein Blatt an jeder Stelle einfügen (in T und S an
allen Kantenpaaren) und von dort lokal weitersuchen. Warum: Wer bei 3k+2 am stärksten verletzt, ist bei 3k+3 am knappsten, falls D_k
glatt von n abhängt. Schnellster Test: k = 2, 3 vollständig, dann die besten Formen auf k = 5 bis 7 vergrößern.

### Idee D: Viele Umbaustellen hintereinander
Welche Paare: Raupen oder ausgeglichene Gerüste, an denen g gleiche kleine Umbauten sitzen, die einzeln am knappsten sind,
auch so eng, dass sie sich überlappen. Warum: Die bewiesenen Fälle (ein Umhängen, sechs Blöcke) decken nur einzelne Umbauten ab.
Wechselwirkung benachbarter Umbauten geht in die Schiefe ein, aber kaum in ρ. Schnellster Test: gemeinsames
Durchlaufen beider Bäume (Zustand = Paar von Fitch-Mengen), exakt auch bei k = 50 und mehr.

## 1. Was sich nach dem Lesen von `versuche/` geändert hat

- **Idee B fällt weg.** Bis neun gemeinsame Teilbäume ist die Vermutung behauptet und gegengelesen, bis sechs in Lean geprüft. Sieben bis neun Blöcke zu
  durchsuchen hätte nichts Neues gebracht.
- **Die Familien zu V, N und K können in ihrer ursprünglichen Form kein Gegenbeispiel sein.** V (wandernde Kirsche) und N (Kirschen
  zwischen zwei Hälften) sind je ein einziges Umhängen, K B ebenfalls, K A hat fünf Blöcke. Das alles deckt Lean ab. K C hat sieben
  Blöcke und fällt unter die behauptete Schranke. Ich habe sie deshalb **kombiniert**: mehrere wandernde Teile, Umbau zwischen den Hälften und in den
  Hälften zugleich, zwei bis vier Tausche in einer Kirschenkette.
- **Idee D** (viele Umbaustellen, große n) hat `../rand-ab-k5/BERICHT.md`, Abschnitt 5, schon gerechnet. Bei n ≤ 24 ist sie in der freien Suche enthalten.
- **Neu gegenüber früheren Suchen:** alle S in zwei Umhängungen bei n = 18 vollständig, freie Suche bei n = 24, Starts von Bäumen aus, die bei k + 1
  gewinnen, und e als Suchziel.

**Bezeichnungen.** W = l(x,S) − l(x,T), Summen über A_k(T), E = ΣW, N_k = |A_k(T)|, r = E/Σ|W|, q = E/ΣW².
e = 3k* − n + 3, wobei k* die linear interpolierte Nullstelle des Mittels von W in k ist. e heißt: So viele Blätter ist das Paar noch vom Kippen
entfernt. „Fehlende Kanten“ = innere Kanten von T, deren Aufteilung S nicht hat.

## 2. Positivkontrolle bei n = 3k + 2

Dieselben Programme, nur ein Blatt weniger. T verliert, und die Programme finden es:

| n, k | gefunden | bekannt |
|---|---|---|
| 14, 4 | −16 (ein Umhängen), −30 (zwei) | −16, −30 |
| 17, 5 | −80, −48, −154, **−158** | −80, −48, −154 |
| 20, 6 | −448, −876 | |
| 23, 7 | −2.688 = r −1/21 | aus der Formel für Nachbarn |

*Schwäche bei großen Bäumen.* Die einfache Abkühlung fand bei n = 23 in vier Läufen von 5 Minuten nur einen einzigen Verstoß und verfehlte das bekannte Minimum. Ich habe sie
deshalb durch eine zweistufige ersetzt: steuern mit einem 16tel oder 32tel der Merkmale, am Ende exakt zählen. Damit trafen drei von vier Läufen das
Minimum, einer fand nichts. **Die freie Suche bei n = 24 ist also spürbar schwächer als bei 18 und 21.** Ein Verstoß mit kleinem Einzugsbereich könnte
dort durchrutschen.

## 3. Was wirklich abgesucht ist

Alle Zahlen am Rand n = 3k + 3. Verstöße: überall **0**.

| Suche | n = 18, k = 5 | n = 21, k = 6 | n = 24, k = 7 |
|---|---|---|---|
| **Vollständig:** S in höchstens zwei Umhängungen von T | **alle 2.410 Formen** | 616 zufällige von 23.846 | 88 zufällige von 254.371 |
| danach vom knappsten S aus weiter (je T) | 1.000 Bäume | 300 | – |
| freie Suche, T und S beweglich | 29 Mio. Vergleiche | 8 Mio. | 47 Mio., fast alle nur an 1/16 oder 1/32 der Merkmale; exakt rund 0,85 Mio. |
| Start bei S, das T bei k + 1 schlägt (Idee C′) | 127.533 | 18.504 | 2.340 |
| Verstöße bei 3k+2 plus ein Blatt, alle Kantenpaare (Idee C) | alle 1.263 gefundenen Paare | alle 843 | nur 34 |
| Familien zu V, N, K, kombiniert, beide Richtungen | 48.290 Paare | 88.348 | 138.710 |
| Suche direkt nach kleinstem e | 11 Mio. | 6 Mio., schwach: nur ein Lauf von vier traf den Nachbarn | – |

**Beide Richtungen.** Bei n = 18 läuft T über alle Formen, und Umhängungsabstand ist symmetrisch, also ist jedes Paar in beiden Richtungen dabei. In der
freien Suche ist Rollentausch ein eigener Zug, bei den Familien ist jedes Paar doppelt gerechnet.

**Zu Idee C′.** Bei k + 1 liegt man außerhalb des Bereichs, und dort fand der Abstieg für jeden Start einen Baum, der T schlägt. Von
diesen Bäumen aus führte der Abstieg bei k in allen 148.377 Fällen bis neben T. Bei der Kontrolle (17, 5) blieben 37 von 3.208 an einem falschen
Baum hängen. Das passt zu Behauptung D.

**Wie nah kommt es, je nach Entfernung von T?** Kleinstes gefundenes r (nur Suche, also obere Schranken für das wahre Minimum):

| fehlende Kanten | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 12 | alle (15, 18, 21) |
|---|---|---|---|---|---|---|---|---|---|
| n = 18 | 0,111 | 0,112 | 0,131 | 0,152 | 0,156 | 0,222 | 0,222 | 0,239 | 0,335 |
| n = 21 | 0,091 | 0,092 | 0,115 | 0,134 | 0,150 | 0,168 | 0,193 | 0,191 | 0,287 |
| n = 24 | 0,077 | 0,076 | 0,097 | 0,107 | 0,145 | 0,149 | | | |

Je mehr S sich von T unterscheidet, desto bequemer gewinnt T. Weit entfernte Bäume sind nach diesen Suchen nicht die Gefahr. Relativ am knappsten sind zwei Tausche
an verschiedenen Enden. Das bestätigt den Befund aus `../rand-ab-k5/BERICHT.md`, dort mit einem anderen relativen Maß.

**Die freie Suche hat ihre Grenzen gezeigt.** Den knappsten Doppeltausch bei n = 24 (0,0761) fand nicht sie, sondern die Familie K. Sie selbst kam mit zwei
fehlenden Kanten nur auf 0,104. Bei n = 21 ist für ein solches Paar E = 2.672 bekannt, ich kam auf 2.678.

**Nachzählung.** `4-programme/menger.cpp` zählt alle 2ⁿ Färbungen und bestimmt l als größte Zahl kantendisjunkter Wege (Fluss mit verbessernden Wegen). Es teilt keinen Code
mit dem Suchprogramm (Fitch, Bitebene). Bei 85 der knappsten Paare (42, 36 und 7 bei n = 18, 21, 24) stimmen N_k, E und Σ|W| überein, ebenso bei
−30 für (14, 4). Beide Programme stammen aus dieser Sitzung.

## 4. Einschätzung

1. **Bei k = 5 bis 7 weiterzusuchen lohnt sich aus meiner Sicht kaum.** Alle Wege enden bei einem oder zwei Nachbartauschen zwischen Kirschen. Der einzelne ist in Lean erledigt, der doppelte
   verhält sich fast wie zwei getrennte.
2. **Ein Gegenbeispiel müsste ungewöhnlich gebaut sein:** mindestens zwei Umhängungen, mehr als neun gemeinsame Teilbäume (soweit die Behauptung stimmt),
   bei n = 18 mindestens drei Umhängungen, und ohne ein Gefälle, das die Suche dorthin führt.
3. **Nicht abgesucht:** bei n = 18 ab drei Umhängungen, bei n = 21 und 24 fast alles ab zwei Umhängungen. n = 19, 20, 22, 23 mit kleinerem k, also im Inneren des Bereichs, habe ich nicht gerechnet.
4. **Brauchbar für andere Wege:** e misst den Abstand in Blättern und bleibt an allen Paaren hier über 0,8, fällt mit k aber langsam. Ein Beweis darf am Rand also weniger als ein
   Blatt verschenken.

## 5. Wiederholen

In `4-programme/` (AVX-512 nötig): `g++ -O3 -march=native -std=c++17 X.cpp -o /tmp/X`. Alle Aufrufe mit Startwerten stehen in `queue.sh`, `queue2.sh`, `queue3.sh`
und für die erste Zeile der Tabelle `flood 18 5 1000 i 4`, i = 0 bis 3. `anneal2`, `anneal3` und `flood2` sind spätere Stände von `anneal.cpp` und `flood.cpp`.
Die Familien bei n = 24 brauchten 36 Minuten, 6 mehr als für einen Rechenblock erlaubt.
Ausgaben in `4-programme/ergebnisse/`, Zusammenfassung mit `collect.py`.
