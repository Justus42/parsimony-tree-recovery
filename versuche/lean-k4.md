# k = 4 ganz in Lean: Machbarkeit

Stand 23.12.2026, Claude Opus 5.6. **Ergebnis: auf den bekannten Wegen nicht machbar, nicht begonnen.** In Lean ist für k = 4 nichts Neues bewiesen, geprüft bleibt n ≥ 21.
Am Papierbeweis (`../kleine-k/BEWEIS.md`) ändert das nichts. Gemessen wurde an wenigen Formen, Hochrechnungen sind als solche genannt. Die Messprogramme sind nicht im Repo.

**Warum Lean hier teurer ist.** Ohne `native_decide` rechnet der Lean-Kern alles selbst und behält jedes Zwischenergebnis im Speicher. Was das C++-Programm nebenbei findet (Flüsse, Gewichte), muss entweder
als Zahl im Quelltext stehen oder im Kern neu gefunden werden. Einen Weg für ganz k = 4 gibt es nur, wenn **alle** n von 15 bis 20 gehen.

| Weg | Gemessen | Folge |
|---|---|---|
| Minimalschnitte aus 106, n = 15 | 2.666 Rechnungen (Form und Tabelle), darin 286 Millionen Kanten, 42 Millionen mit Fluss. 17 Millionen davon liegen zwischen Nachbarn und müssten mindestens im Quelltext stehen | Über 100 MB Zahlen allein für n = 15 (geschätzt) |
| dasselbe, n = 17 | An den ersten 684 Rechnungen (nach 100 s abgebrochen, keine Zufallsauswahl): im Mittel 47.000 solche Flusswerte je Rechnung. Insgesamt sind es rund 7.900 Rechnungen | Hochgerechnet 370 Millionen Flusswerte, mehrere GB |
| dasselbe ohne Fluss, nur stellenweise abgeschätzt | Reicht in **keiner** der 2.666 und 684 Rechnungen, in der Hälfte der Fälle fehlt mehr als das 60.000-Fache von ε | Kein Ausweg |
| Rechnung je Form aus 108, n = 15 | Etwa ein Gewicht je Bahn, wenn der Mittelwert genügt (7 Formen gemessen), 4,5 je Bahn bei `levels` (eine Form gemessen, zwei weitere nach 100 s abgebrochen). Alle 265 Formen haben zusammen 688.000 Bahnen | Grob 1 bis 3 Millionen Gewichte. Für n = 15 allein mit großem Aufwand denkbar |
| dasselbe, n = 16, 17, 18 | 2,6, 9,9 und 38 Millionen Bahnen. **Ob es dort überhaupt Belege für alle Formen gibt, ist nicht gerechnet** | Je n rund das Vierfache, ab n = 17 zu groß für ein Repo |
| Flüsse je Form aus 106, n = 18 bis 20 | Der Kern zählt alle Merkmale einer Form gleichzeitig mit Bitoperationen. Nur t und die Zahl der Nachbarn mit t + 1, für Raupen: n = 20 je Form 0,07 s und 54 MB, n = 18 je Form 0,015 s und 12 MB | Für alle 11.020 Formen bei n = 20 schon 12 Minuten und 600 GB, aufgeteilt auf etwa 150 Sätze. Die eigentliche Flussprüfung schätze ich auf das Zehnfache, also Stunden je Lauf, und jeder Lauf rechnet zweimal. Bei n = 18 braucht das C++-Programm außerdem 744-mal einen gesuchten Fluss, für den es keine Formel gibt |

**Größte Hürde:** n = 16 und 17. Für n = 15 und für n = 18 bis 20 gibt es wenigstens einen denkbaren, sehr teuren Weg, dazwischen keinen.

**Was es ändern würde.**
- Gewichte oder Flüsse, die aus wenigen örtlichen Größen folgen (t, w, Zahl der Nachbarn je Stufe) und für viele Formen zugleich gelten. Dann entfällt der Quelltext, und der Kern prüft alle Merkmale einer Form auf einmal.
  Für n = 15 und 16 wäre das nach den Messungen oben tragbar. Das wäre auch der nützlichere Fund für alle k, siehe `../neuer-zugang/BERICHT.md`, Abschnitt 6.
- Ein Beweis, der Baumformen aus Teilbäumen zusammensetzt, statt jede Form einzeln zu rechnen.

**Brauchbar bleibt:** Bitoperationen über alle Merkmale zugleich sind im Lean-Kern schnell. Wer t, u, d für eine einzelne Form mit bis zu 20 Blättern in Lean braucht, bekommt sie in Hundertstelsekunden.
