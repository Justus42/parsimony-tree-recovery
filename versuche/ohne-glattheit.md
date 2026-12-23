# Umbaustellen einzeln abschätzen, wenn keine Ketten dazwischen liegen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Gehört zu `../ohne-glattheit/BEWEIS.md`.

**Ziel.** Satz C dort (der Überschuss e von vielen getrennten Umbaustellen ist fast das Mittel der einzelnen) ohne die Voraussetzung, dass zwischen den Stellen gemeinsame Ketten liegen. Nur Abstand ≥ D sollte genügen.

**Woran es scheitert.** Der Einfluss eines Blatts auf eine Stelle im Abstand h fällt mindestens wie (3/4)^h, in balancierten Teilen etwa wie (2/3)^h. In einer Kette gibt es im Abstand h nur beschränkt viele Blätter, die Summe konvergiert. In einem balancierten Teil gibt es etwa 2^h, und die Summe der Einflüsse (4/3)^h wächst.
Die Schranke |E fg| ≤ Σ_i min(E|D_if|, E|D_ig|) gibt dann nichts Kleines mehr, weder für die Kreuzterme E V_jV_l noch für E[τ²g_j].

**Was nicht hilft.** Größeres D. Der Verlust wächst mit D, weil die Zahl der Blätter schneller wächst als der Einfluss fällt.

**Was helfen könnte.** Quadrate statt Beträge: Σ_i (Einfluss)² ist etwa 2^h·(4/9)^h und fällt. Für die Kreuzterme E V_jV_l sieht das machbar aus (Cauchy-Schwarz Blatt für Blatt). Für E[τ²g_j] fehlt mir eine passende Formel, weil dort zwei Blätter zugleich vorkommen. Nicht ausgeführt.

**Zweiter verworfener Weg.** Die Glattheit (Λ) direkt bis Abstand n^{−1/6+ε} von der reellen Achse zu zeigen, wie in `../grosse-k-aus-m/BEWEIS.md` verlangt. Mit Beträgen Typ für Typ kommt man für b Stellen nur bis etwa 1/√b. Das reicht für b ≤ n^{0,6}, darüber braucht man den Operator U aus Pull Request 91.
