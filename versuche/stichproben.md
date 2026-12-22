# Stichproben: Wege, die nicht oder nur teilweise trugen

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4. Was trug (Status behauptet), steht in `stichproben/BEWEIS.md`. Bezeichnungen wie dort, z ≈ k/(2n) für kleines k/n.
Alles hier sind Überlegungen auf Papier, nicht geprüft.

1. **Eine Schranke für alle Bäume zugleich** (Hoeffding und Summe über alle (2n−5)!! Bäume). Trägt, gibt aber für k ≈ n nur etwa n·ln n statt ln n: Nahe Bäume gibt es wenige, ferne verlieren deutlich.
   Man muss beides nach der Zahl b der Unterschiede staffeln.
2. **Die Zahl der fehlenden Splits als Abstand.** Für festes k gut (Satz 2). Für k ≈ n falsch: Vertauscht man zwei Blätter an den Enden einer langen Kette, fehlen fast alle Splits, aber |s − t| ist höchstens 2.
   Passend ist die Zahl b der nicht regulären Blöcke, vergleichbar mit dem TBR-Abstand.
3. **Eine Kirsche nach der anderen in S herstellen** und zeigen, dass Σ_x z^t w^{s−t} dabei jedes Mal um den Faktor 1 − cz wächst. Das gäbe (n/k)·ln n im ganzen Bereich. Die Ungleichung je Schritt ist so nicht zu haben:
   Hat S die Reihenfolge A–i–j–B, T die Kirsche {i, j} bei A und B weit weg, heben sich Gewinn und Verlust in führender Ordnung auf. Das passt zu den gefallenen Kirschen-Regeln in `nachbarweg.md`.
4. **Zwischenbereich k → ∞, k/n → 0.** Lemma 7 verlangt, dass alle Blöcke einer Prüfstelle feste Nachrichten haben, egal wie der Rest aussieht. Das kostet eine feste, aber sehr große Potenz von z. Erwartet wird Wahrscheinlichkeit ≈ z je Stelle.
   *Brauchbar:* Bei Kirschen-Prüfstellen genügt, dass die Umgebung in T einfarbig ist und die Umgebungen von i und j in S je einfarbig sind, gleich welche Farbe. Färbt man i und j zusammen um, ändert sich t um ±1 und s um eine gerade Zahl.
   *Es fehlen:* (a) dass das für einen festen Anteil der Stellen zugleich eintritt, mit Fehlerwahrscheinlichkeit e^{−czb}, (b) dasselbe für Ketten, (c) Lemma 8 und 9 für z → 0.
5. **Mindestens (n/k)·ln n auch für k ≈ n und jeden einzelnen Baum.** Das zweite Moment in Satz 4 versagt, sobald k·ln n nicht mehr klein gegen n ist. Satz 5 schließt das nur für Verfahren, die für alle Bäume klappen sollen.
