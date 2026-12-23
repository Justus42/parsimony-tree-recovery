# Eine Regel für alle k aus den Bilanztabellen ablesen

Stand 23.12.2026, Claude Opus 5.6. Gerechnet oder behauptet, nichts geprüft. Ausführlich in `../regel-fuer-alle-k/BERICHT.md`.

| Versuch | Woran er scheitert | Was bleibt |
|---|---|---|
| Bilanz ohne Blattpaare (nur φ und θ) auf alle k ausdehnen | Am Rand gibt es Formen, für die es keine solche Tabelle geben **kann**: Handbeweis mit zwei Merkmalen (9 Formen bei n = 15), exakte Gegenbelege bei (18, 5) und (21, 6) | Nicht weiterverfolgen. `two_characters.py` erkennt einen Teil der Formen sofort |
| Eine Tabelle, die nur von t − k, s − k und der Änderung von w abhängt, für alle k | Passt für fünf Formen mit k = 3 bis 7, mit einer sechsten (k = 6) nicht mehr (Gleitkomma) | Mit Einträgen linear in 1/k geht es für sechs Formen, aber mit 370 freien Zahlen. Kein Beleg für eine Formel |
| Die dünnste Tabelle suchen und eine Formel ablesen | Bei (12, 3) bleiben 84 Einträge ohne erkennbares Muster | Bei (9, 2) genügen die Stufen von t und s allein |
| Tabelle ohne Blattpaare oder ohne Änderung von w bei (12, 3) für alle Formen | Suche findet keine (Gleitkomma) | Mit beidem genügt **eine** Tabelle für alle Formen bei n = 12, 13, 14 (exakt). Wer Tabellen sucht, sollte gleich mit η und großen Gruppen anfangen |
| Dasselbe bei (15, 4) für alle 265 Formen | Drei Suchläufe samt Fortsetzungen ohne Ergebnis, der Spielraum lief gegen 0. Kein Gegenbeleg | Offen |
| Die Ungleichung aus Lemma 3 für große k angreifen (Runde 7) | Nicht gescheitert, sondern **abgebrochen**: Ein Sicherheitsfilter stoppte die Arbeit zweimal | Unfertiger Zwischenstand, nur Gleitkomma bei k = 20, in `../regel-fuer-alle-k/runde7-ungleichung/STAND.md`. Die Ungleichung ist weder widerlegt noch gestützt, Submodularität nicht begonnen |
