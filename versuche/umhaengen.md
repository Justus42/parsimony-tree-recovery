# Einmaliges Umhängen: Ansätze, die nicht trugen

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 4. Der Weg, der trug (Status behauptet), steht in `umhaengen/BEWEIS.md`. Bezeichnungen wie dort. Alles hier ist gerechnet, nicht geprüft.

1. **Teile einzeln zusammenlegen.** Φ(a,b,r) − Φ(a+b,r) = 2zX_aX_bV(r) wäre ein direkter Induktionsschritt. Am Rand n = 3k + 3 (B = 2) gibt es aber Familien, bei denen **kein** Paar a, b einen Beitrag ≥ 0 gibt,
   zuerst bei k = 5: (7, 1^9), (5, 3, 1^8), (3, 3, 3, 1^7). Es fällt in den Tabellen bis k = 7 nur bei vielen Teilen der Größe 1.
2. **Vergleichsfolge.** Eine Folge L_A mit derselben Rekursion, L_A ≤ Φ(d) in allen Koeffizienten für d aus Einsen und Zweien und L_A ≥ 0 am Rand, würde reichen. So eine Folge kann es nicht geben, wenn sie nur von A abhängt:
   Die Werte bei z = 1 erzwingen Gleichheit.
3. **Reelle Nullstellen.** Hätte Φ/(2z(1−z)) nur reelle Nullstellen, bliebe eine Aussage über den Mittelwert (Satz von Darroch). Falsch ab A = 9, etwa für (2, 1^7). Außerdem liegt der Mittelwert am Rand bis zu etwa 1/2 zu tief,
   der Satz wäre also auch sonst zu grob.
4. **„Näher an T heißt besser.“** Zu S gibt es nicht immer ein Umhängen, das den Umhänge-Abstand zu T senkt und die Summe senkt. Gegenbeispiel bei n = 12, k = 3 mit 7 Teilbäumen, siehe `umhaengen/BEWEIS.md`, Abschnitt 7.
   Damit fällt nach den Kirschen-Regeln aus `nachbarweg.md` auch diese Regel für Behauptung D. D selbst ist nicht gefallen.

Brauchbar bleibt die Substitution z = −q/(2(1+q)²): Sie macht aus Aussagen über alle k eine einzige Ungleichung auf der Geraden Re q = −1/2.
