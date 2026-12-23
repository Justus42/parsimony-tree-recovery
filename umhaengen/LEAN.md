# Satz A in Lean

**Status: geprüft** nach Abschnitt 4 des Protokolls, Urteil in `../pruefungen/pr-080.md` zu Commit `c703ab0`. Das gilt für die Lean-Sätze, die Zusatzsätze sind nur als Wenn-dann-Sätze geprüft.
Stand 23.12.2026, Claude Opus 5.6, Beweiser für Lean in Runde 6. Text und Lean-Code stammen von einer KI, kein Mathematiker hat sie geprüft.

> **Satz A.** Sei k ≥ 1, T ein binärer Baum mit n ≥ 3k + 3 Blättern, und S entstehe aus T, indem man einen Teilbaum abschneidet und an einer Kante des Restes
> wieder ansetzt. Ist S nicht derselbe Baum wie T, dann ist l(A_k(T), S) > l(A_k(T), T).

In Lean: `PhyloTree.IsRegraft.totalScore_lt` in `lean/Parsimony/Regraft.lean`, ohne weitere Annahmen. Die Definition von „umhängen“ steht Wort für Wort in
`lean/README.md`, Abschnitt „Moving one subtree“.

**Was der Satz nicht sagt.** Er sagt nichts über Bäume, die weiter als ein Umhängen von T entfernt sind. Er beweist die Vermutung für kein neues Paar (n, k).

**Zusatzsatz.** `PhyloTree.isUniqueMPTree_of_exists_better`: Lässt sich jeder Baum S ≠ T durch einmaliges Umhängen verbessern (Behauptung D), dann ist T der einzige beste
Baum. `conjecture_of_exists_better` ist dasselbe für die ganze Vermutung. D ist offen und steht dort als Voraussetzung. Satz A wird dafür nicht gebraucht.

## Was am Beweis anders ist als in `BEWEIS.md`

Die geschlossene Form (7), Δ = X_B·Φ(d), ist dieselbe (`PhyloTree.sum_graft`). Lean leitet sie direkt her, durch Zusammenfassen von Kirschen, ohne den Umweg über (6).

Dass die Koeffizienten positiv sind, wird anders bewiesen: ohne Integrale, ohne Lemma K und T und ohne die gerechneten Fälle k ≤ 19. Die Schritte
(`lean/Parsimony/RegraftCone.lean`), mit u = 1 + 2z und A = Σd_i:

1. Gib z das Gewicht 3 und u das Gewicht 2. K(N) sei die Menge aller Summen von Produkten z^s·u^i mit 3s + 2i ≥ N. Es gilt K(M)·K(N) ⊆ K(M + N).
2. Für p in K(N) hat (1 − z)·p bei z^j einen Koeffizienten ≥ 0, sobald 3j − 2 ≤ N ist. Für z^s·u^i ist das der Vergleich C(i, t) ≤ 2·C(i, t+1) mit t = j − s − 1, und der gilt für
   3(t + 1) ≤ 2i + 2.
3. Es ist Φ(d) = 2z(1 − z)·R(d) mit R(d) in K(A − 6), und X_B liegt in K(B − 2). Also liegt X_B·R(d) in K(n − 8), und bei n ≥ 3k + 3 ist Schritt 2 für j = k − 1 anwendbar:
   3(k − 1) − 2 = 3k − 5 ≤ n − 8.
4. Zu R(d): Als Funktion eines einzelnen Teils erfüllt Φ die Rekursion f(d) = u·f(d − 2) + 2z·f(d − 3). Sie verträgt sich mit den Gewichten. Es bleiben Teile der Größe 1 und 2, dort
   ist R durch eine ausdrückliche Rekursion gegeben.
5. Streng positiv: Lean verfolgt mit, dass bestimmte Produkte z^s·u^i in der Summe wirklich vorkommen.

Schritt 3 zeigt, warum die Grenze genau 3k + 3 ist: Dort wird die Ungleichung zur Gleichheit.

**Quellen.** Der Weg entlang des Pfades mit Fitch-Mengen und die Polynome X_d gehen auf The-Anh Vu-Le zurück (<https://github.com/vltanh/phylogenetics-open-questions>, Commit a657f5fb,
Apache 2.0). Er behandelt dort Nachbarbäume. Lean-Code ist von dort nicht übernommen. Der Beweis über Gewichte ist hier entstanden; ob er bekannt ist, wurde nicht gesucht.
