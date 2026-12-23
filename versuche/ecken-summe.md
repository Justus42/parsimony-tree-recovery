# Vermutung Ecke für Ecke beweisen

Stand 23.12.2026, Claude Opus 5.6. Gescheitert, Einzelheiten und Beispiele in `../ecken-summe/BERICHT.md`.

- **Idee:** 3·l(x,S) ist eine Summe über die Ecken von S (Formel (1) in `m-stern.md`). Also ist der Vorsprung von T eine Summe von Fehlbeträgen der Ecken. Vielleicht ist jeder einzelne positiv, oder sie lassen sich paaren.
- **Jede Ecke für sich:** falsch schon bei (6, 1), für jede Wahl der Wurzel.
- **Ecken von S gegen Ecken von T, beliebig gepaart:** gilt ohne gemeinsamen Schnitt bis n = 9 mit passender Wurzel, falsch bei (10, 2) und (11, 1) für jede Wurzel.
- **Ganze Teilbäume mit Korrektur c·[unentschieden]:** Für beliebige Paare falsch bei (15, 4) für **jedes** c, nicht nur für c = ½ (Aussage V in `kirschen-induktion.md`). Ein Paar verlangt c ≤ −3, ein anderes c ≥ 1/3.
- **Was bleibt:** Ohne gemeinsamen Schnitt hält der Vergleich ganzer Teilbäume bisher (Vermutung K, Suche bis n = 21, kein Beweis). Diese Paare sind aber nicht der knappe Fall.
