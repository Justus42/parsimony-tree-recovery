# Paare ohne gemeinsamen Schnitt: direkter Vorsprung aus vielen Unterschieden

Stand 23.12.2026, Claude Opus 5.6. Gescheitert, Einzelheiten und Zahlen in `ohne-gemeinsamen-schnitt/BERICHT.md`.

- **Idee:** Haben T und S keinen gemeinsamen Schnitt, unterscheiden sie sich überall, und T gewinnt am Rand mit großem Abstand.
- **Warum es nicht geht:** Ein einzelnes Blatt, das in einer Raupe von einem Ende ans andere wandert, zerstört schon alle gemeinsamen Schnitte. Der Vorsprung ist dann nur |A_k|/(k + 2). Und auch bei vielen Unterschieden ist er nur eine feste Zahl je Merkmal, bei Kosten von etwa n/3.
  Dafür fehlt dieselbe Abschätzung des quadratischen Anteils wie in `m-stern.md`, Abschnitt 3.
- **Falsches Ziel für den Plan mit W:** W (`kirschen-induktion.md`) führt auf eine größere Klasse, nämlich Paare, bei denen jeder gemeinsame Schnitt auf mindestens einer Seite gleich ist. Dazu gehören die Nachbarbäume.
