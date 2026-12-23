# Sieben gemeinsame Teilbäume in Lean

- **Versucht:** Den Lean-Satz für höchstens sechs gemeinsame Teilbäume (Pull Request 82, `lean/Parsimony/SmallBlocks.lean`) mit derselben Kernrechnung auf sieben auszudehnen.
  Die Sätze gelten für jede Zahl von Teilbäumen, es fehlt nur ein bestandener `check` für 146 Baumpaare.
- **Abgebrochen wegen der Kosten, nicht widerlegt.** Für sieben ist in Lean nichts bewiesen. Gemessen am 23.12.2026 mit `check 92 n 15 13 2 7 5`, n = 7 bis 21 Blätter,
  Rechner mit 4 Kernen und 15 GB:

  | Baumpaare in einer Rechnung | Zeit | Speicher |
  |---|---|---|
  | 3 | 32 s | 4,2 GB |
  | 8 | 55 s | 6,0 GB |
  | 37 | nach 255 s abgebrochen | über 13 GB, Speicher voll (nebenher lief die Abnahmeprüfung) |

  Zum Vergleich: sechs Teilbäume, alle 18 Paare, 22 s und 3,4 GB.
- **Grund:** Der Kern behält alle Zwischenergebnisse. Bei 8 Paaren braucht schon die Anfangstabelle (`startTable`, 3^7 Belegungen einzeln ausgewertet) 4,7 GB.
- **Verworfene Auswege:** (A) 12 bis 18 Dateien nacheinander, hochgerechnet je 15 Minuten mehr für Bau und zweite Kernprüfung, bei jedem Lauf.
  (B) Die Anfangstabelle für alle Belegungen zugleich mit Bitoperationen berechnen und das beweisen, geschätzt 350 Zeilen, danach etwa 8 Rechnungen mit 3 bis 4 GB. Nicht getestet.
  Der Koordinator hat beides am 23.12.2026 abgelehnt: Sieben Teilbäume bringen die ganze Vermutung nicht näher.
- **Brauchbar bleibt:** `lean/scripts/make_pairs.py 7` druckt die Listen (146 Paare, 2094 Umnummerierungen, in Lean nicht getestet). Acht Teilbäume (2237 Paare) sind auf beiden Wegen wohl nicht tragbar.
