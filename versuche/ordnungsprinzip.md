# V beweisen und daraus mit M die Vermutung folgern

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. Status: aufgegeben. Nicht gegengelesen, kein Mathematiker hat geprüft. Beweise und Programm in `../ordnungsprinzip/`.

**Idee.** V aus `../ideen-andere-gebiete/BERICHT.md` (F_K/[w^K]u^e wächst nie mit K, für e = n − 2 oder größer) durch Zählen mit den Kanten von T zeigen, dann bliebe nur M.

**Woran es scheitert.**
0. Nachtrag: V ist falsch, Gegenbeispiel mit n = 20, mit Exponent 2n ab n = 28 (`gegensuche-v-und-m.md`). Die Punkte 1 bis 3 stammen von vorher und gelten weiter.
1. V enthält M fast ganz: Für K → ∞ erzwingt V(e), dass der Schwerpunkt von r mindestens (n−8)/3 − n³/(3e²) ist. V ist also nicht vor M zu haben.
2. Die abgeschwächte Fassung „V(e) für irgendein e“ ist, wenn M gilt, gleichwertig zu P⁺. Durch Vergrößern von e gewinnt man also nichts.
3. Obere Schranken für das Wachstum von r, also (R), geben auch zusammen mit Log-Konkavität V für keinen Exponenten. Beispiel r = (1, 2(n−5)).

**Bleibt brauchbar.** r_1 ≤ (2n − 7)·r_0 mit kurzem Handbeweis. Die scharfe Zahl 2(n − 5) ist offen.
