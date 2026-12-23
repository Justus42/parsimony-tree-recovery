# Moonshot „unkonventionell“: was gefallen ist

Stand 23.12.2026, Claude Opus 5.6, Runde 10. Nur gerechnet, nicht gegengelesen, kein Mathematiker hat geprüft. Was offen blieb (Vierer-Schranke, (I′)), steht in `../vierer-schranke/BERICHT.md`.

- **Feste Bausteine („Fenster“).** Idee: R = Δ/(2z(1−z)) ist immer eine Summe mit Gewichten ≥ 0 aus wenigen Bausteinen z^j(1+2z)^i mit n − 8 ≤ 3j + 2i ≤ n − 8 + W. Mit W = 4 falsch bei n = 9 (85 von 2.764 Polynomen). Mit W = 5 richtig für alle Paare bis n = 10 und rund 812.000 Zufallspaare mit 11 bis 14 Blättern, **falsch bei n = 128** (überall derselbe Tausch an den Enden eines gleichmäßig verzweigten Baums), auch mit W = 6 und 8. P⁺ und die Vermutung halten in dieser Familie bis n = 256.
- **Rechner-Beweis für J★ gegen alle S zugleich.** Idee: S durch eine beliebige Funktion mit einfachen Baum-Eigenschaften ersetzen und den Kirschenschritt als lineares Programm lösen. Geht bis 7 Blätter. Ab 8 braucht man die Einschränkungen auf Teilmengen der Blätter, bei 9 und 10 immer mehr davon, bei 12 reichten zwei weggelassene Blätter nicht (−0,019). Kein Muster, das sich für alle n aufschreiben ließe.
- **„Zwei Nachbarblätter von T darf man auch in S zusammensetzen“,** im Mittel oder in der besseren Richtung: richtig für alle Paare bis n = 8, **falsch bei n = 12, k = 3**. Damit fällt die Kirschen-Regel aus `nachbarweg.md` auch für einzelne Blätter, nicht nur für Blöcke.
- **Vierer-Schranke ohne Bruchteil β:** falsch bei n = 9, k = 2.
- **Differenz als quadrierter Abstand der beiden Plätze in S:** richtig in allen Läufen bis n = 11, falsch bei n = 12, k = 3.
- **Warnung:** Meine Matrix-Suche hatte den Fall „i und j hintereinander auf derselben Kante“ ausgelassen und fand deshalb bis n = 18 nichts. Eine schnellere Suche ohne diese Lücke fand das Gegenbeispiel in Sekunden.
