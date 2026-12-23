# Stark verschiedene Bäume: was auf dem Weg nicht ging

Stand 23.12.2026, Claude Opus 5.6. Was ging (Status behauptet), steht in `../stark-verschieden/BEWEIS.md`.

- **s auf A_k(T) direkt mit Cauchy-Schwarz abschätzen:** verliert einen Faktor √n. Der Vorsprung ist nur eine feste Zahl je Merkmal.
- **Jeden Knoten von S einzeln:** Ein Knoten mit L Blättern darunter trägt höchstens etwa L/n bei. In balancierten Bäumen gibt das zusammen log n statt einer festen Zahl, also knapp zu viel.
- **Nur einmal U anwenden** (Bezeichnung dort): Der Rest ist am Rand gerade so groß wie der Vorsprung, bis auf Logarithmen. Erst U² genügt.
- **Endliches n:** Alle Schranken sind asymptotisch. Für kleine n sagt die Überlappung q nichts, was bewiesen wäre.
- **P⁺ selbst** (Pull Request 88): Der Weg gibt P\*, aber die Koeffizienten von F mit k < (n − 3)/3 und die mit falscher Parität nicht. Dort steht (1+2z) mit negativer oder halbzahliger Potenz, und der Kreis |z| = ρ läuft um die Stelle z = −1/2.
