# Am Rand n = 3k + 3: „Jeder weitere Umbau kostet mindestens e_min dazu“

Stand 22.12.2026, Claude Opus 5.6, Gegenspieler Runde 6. Gerechnet, kein Mathematiker hat geprüft. Zahlen und Programme in `rand-ab-k5/BERICHT.md`.

- **Gefallen:** E(S) ≥ d·e_min(k), d = Zahl der nötigen Umhängungen, e_min(k) = 2^{k−1}·Cat(k−1) = kleinster Vorsprung eines Nachbarn. Schon bei (18, 5) gibt es ein Paar mit zwei Umbauten und E = 446 < 2·224.
- **Gefallen:** „Auch relativ (E geteilt durch h_{k−1}) ist ein Nachbar am knappsten.“ Ab (18, 5) sind Paare mit mehreren Umbauten knapper, bei n = 4.074 ist n·E/h_{k−1} = 2,77 statt 3,00.
- **Hält bisher:** E(S) ≥ e_min(k) für alle S ≠ T, Gleichheit nur bei Nachbarn mit Größen (2, 2, 2, n − 6). In den gerechneten Beispielen mit m Umbauten ist E mindestens etwa 0,9·m·e_min.
