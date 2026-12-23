# Ungleichung aus Lemma 3 für große k angreifen

Stand 23.12.2026, Claude Opus 5.5, Runde 7. Gerechnet oder behauptet, nichts geprüft. Ausführlich in `../regel-fuer-alle-k/ungleichung-gross-k/README.md`.

| Versuch | Woran er scheitert | Was bleibt |
|---|---|---|
| Für große k eine Mischung mit gleichen Paarzahlen (mit Blattpaaren) und E ≤ 0 finden | Keine gefunden: zwei Merkmale exakt bei allen Formen n = 15, 18 und Stichproben n = 21, 24; lineares Programm an gleichmäßigen Formen bis (24, 7), ab n = 21 nur in der engen Fassung, Gleitkomma | (k − 1)·E/c bleibt ab n = 18 bei 0,95 bis 1,65. Kein Gegenbeleg, kein Beweis |
| Bilanz mit Submodularität, aber Paarzahlen gar nicht nach w getrennt | Bei (24, 7), drei Äste mit je 8 Blättern, −0,054 (Gleitkomma, enge Fassung, also sicher negativ) | Nach der Änderung von w getrennt bleibt es positiv |
| Bilanz mit Submodularität und nur φ (ohne Nachbarn) | Bei (11, 3) scheitert eine Form mehr als nötig, ohne w bei (24, 7) −0,875 | Mit w bei (12, 3) alle Formen positiv |
| Volles Programm mit Blattpaaren über 7.000 Bahnen, Submodularität über 7.000 Bahnen | Rechenzeit und Speicher (16 GB) | Die enge Fassung |σ − t| ≤ 1 rechnet n = 24 in Minuten |
