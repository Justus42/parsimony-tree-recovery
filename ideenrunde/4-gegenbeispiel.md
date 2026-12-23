# Ideenrunde, Thema 4: Gegenbeispiel zur Vermutung selbst suchen

Rolle: Gegenspieler. Zeitraum: 23.12.2026, ab 21:48 UTC.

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
