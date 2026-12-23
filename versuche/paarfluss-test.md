# Paarfluss (Gewicht mit höchstens zwei Blättern von Stufe k − 1 nach k schieben)

Stand 24.12.2026, Claude Opus 5.6, Runde 12, Gegenspieler. Exakt gerechnet, nicht gegengelesen. Ausführlich in `../ideenrunde/6-paarfluss-test.md`.

- **Gefallen:** Paarfluss aus `ideenrunde-umfaerben.md`. Falsch am Rand bei n = 228, k = 75 (19 Kopien eines 12er-Blocks), Dots Block fällt bei n = 432, k = 143. Zwei Programme.
- **Gefallen:** dasselbe mit drei Blättern, n = 492, k = 163. Mit vier Blättern n = 972, k = 323.
- **Grund:** Merkmale mit t < s verlieren am Rand insgesamt Gewicht, die mit s < t gewinnen. Ausgleichen ginge nur dort, wo t und s beide fast k sind, und das sind bei großem n zu wenige. Das trifft jede feste Zahl von Blättern (Skizze).
- **Eigene Lücke:** Selbst ein vollständiger Fluss gäbe nur „nicht negativ“. „Platz bleibt frei“ ist gleichwertig mit dem strengen Vorsprung.
- **Brauchbar:** der Zellentest auf (t, s) als schneller Prüfstein für jede Idee dieser Art, bis über 1.000 Blätter.
- **Offen, wenig aussichtsreich:** Fassung mit frei wählbarer Nulllinie.
