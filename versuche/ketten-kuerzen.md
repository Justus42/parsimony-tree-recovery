# Lange gemeinsame Ketten kürzen, so wie große gemeinsame Teilbäume

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Gescheitert, kurze Überlegung mit Beispielrechnung, nicht gegengelesen. Hintergrund: `kleine-bloecke/BEWEIS.md`, Satz 1 und 2.

- **Idee:** Gemeinsame Teilbäume lassen sich auf höchstens drei Blätter kürzen, weil Δ(d) = (1+2z)Δ(d−2) + 2zΔ(d−3) nur nichtnegative Gewichte hat, die genau zum Rand passen. Ginge das auch für Ketten (ℓ Blätter hängen in T und S in derselben Reihenfolge an einem Weg), blieben bei festem Umbau-Abstand von T und S nur endlich viele Paare.
- **Woran es scheitert:** Bei einem Teilbaum wachsen die Beiträge bei z = 1 nur wie 2^d und (−1)^d. Bei einer Kette kommt ein Anteil dazu, der gar nicht wächst oder nur linear (die Information, die noch durch die Kette hindurchläuft). Wäre „Länge ℓ“ in jeder Umgebung dieselbe Mischung kürzerer Längen j < ℓ mit
  Gewichten c_j ≥ 0, müsste zugleich Σc_j·2^j = 2^ℓ und Σc_j = 1 gelten. Das geht nicht.
- **Beispiel:** T = Raupe mit einem Block A am linken Ende, S dieselbe Raupe mit A am rechten Ende, dazwischen ℓ einzelne Blätter, an den Enden Blöcke B, C, alle einblättrig. H(1) = 2, 4, 12, 24, 54, 108, 224, 448, 906 für ℓ = 1 bis 9. Zieht man die Anteile 2^ℓ und (−1)^ℓ ab (H(ℓ+2) − H(ℓ+1) − 2H(ℓ)), bleibt
  4, 4, 6, 6, 8, 8, 10, also ein linear wachsender Rest. Mit A, B, C aus je zwei Blättern fällt der Überschuss ab ℓ = 5 langsam gegen 2/3 (0,707, 0,686, 0,687, 0,676, …), der Grenzwert gehört also als eigener Fall dazu.
- **Was brauchbar bleiben könnte** (nicht ausgeführt): eine Mischung aus kurzen Ketten **und** der unendlich langen Kette. Bei unendlicher Länge zerfällt das Paar in zwei unabhängige Teile. Das könnte für den Schwerpunkt (Satz 2) reichen, nicht für einzelne k.
