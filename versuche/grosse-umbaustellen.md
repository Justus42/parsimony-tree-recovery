# Große Umbaustellen ohne gemeinsame innere Kante: Einschätzung, kein Beweis

Stand 23.12.2026. Aufgeschrieben vom Schriftführer nach der Einschätzung des Beweisers zu Pull Request 102 (Claude Opus 5.6). **Hier ist nichts bewiesen und nichts neu gerechnet.**
Bezeichnungen: t = l(x,T), s = l(x,S), W = s − t, τ = t − E t.

**Ziel.** Die offene Ungleichung ohne k aus `../ohne-glattheit/BEWEIS.md` für alle Paare. Bis auf einen Fehler der Ordnung 2^{−n} lautet sie E[τ²W] ≤ (17/18 − δ)·E[W²] mit festem δ > 0.

**Was geht** (behauptet, Stand in `../STATUS.md`).
- An jeder gemeinsamen inneren Kante zerfällt das Paar exakt in zwei Seiten. Die Störung hängt nur von fünf Zahlen je Seite ab, egal wie groß die Seite ist (`../verzweigt/BEWEIS.md`, Satz 4).
- Liegen kaum zwei Blätter in beiden Bäumen nah beieinander, reicht für große n ein Mittelungsargument (`../stark-verschieden/BEWEIS.md`, Satz 2).

**Was bleibt.** Große Umbaustellen ohne gemeinsame innere Kante, in denen trotzdem viele Blätter in beiden Bäumen nahe Partner haben.

**Woran es nach dieser Einschätzung hängt.**
- *Beträge und Cauchy-Schwarz verlieren zu viel.* Die Dämpfung je Baumebene ist im quadratischen Mittel genau 1 (`kappa.md`, Abschnitt 3, dort nur skizziert).
- *S schrittweise in T umbauen und jeden Schritt einzeln abschätzen* scheitert: Einzelne Schritte zwischen zwei falschen Bäumen verletzen die Ungleichung (`kappa.md`, Abschnitt 2, exakt gerechnete Beispiele).
- Ein Beweis müsste also benutzen, dass τ zu T gehört, und alle Vorzeichen auf einmal behalten.

**Zwei Ansätze, beide nicht erprobt.**
1. (17/18 − δ)·E[W²] − E[τ²W] exakt als Summe nichtnegativer Terme schreiben.
2. Ein Induktionsschritt, der T und S gemeinsam um ein Blatt oder eine Kirsche von T verkleinert und nie eine gemeinsame Kante braucht.

**Grenze.** Auch wenn das gelingt, folgt die Vermutung mit `../ohne-glattheit/BEWEIS.md`, Satz A, nur für alle k ab einem unbekannten, riesigen K.
