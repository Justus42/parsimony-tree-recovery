# J★ für S° = T° in Lean: Umwege

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10. Der Lean-Beweis steht in `lean/Parsimony/SameRest.lean` (behauptet, bis ein frischer Prüfer die Aussage verglichen hat). Diese Wege trugen nicht:

- **Der kleine Kegel aus `RegraftCone.lean`** (nichtnegative Summen von z^s(1+2z)^i mit 3s + 2i ≥ Stufe). Für ein Umhängen reicht er, für die 42 Ausdrücke an einem Arm nicht: Mehrere brauchen halbe Stufen und Faktoren wie 1 − z/2. Ersatz: „Stufe“ direkt über die Koeffizienten von (1−z)(1+2z)^r p (`SeriesCone.lean`).
- **Eine eigene, kürzere Induktion für einen Arm.** Mehrere Familien von Ausdrücken gesucht, keine war unter weiteren Blöcken abgeschlossen. Danach das Zertifikat aus `j-stern-gleich/` übernommen und in Lean nachgeprüft.
- **Die Prüfung für alle Ordnungen mit Hornerschema allein** ist im Lean-Kern zu langsam. Ein schneller Vortest (Zerlegung in Potenzen von 1 + 2z und einfache Faktoren) erledigt 3898 der 4233 Fälle.
- **Alle Lagen der zwei Blätter als Liste von Fällen.** Unnötig: Der gemeinsame Baum mit den drei Blättern i, j, p entsteht durch Induktion über Kirschen (`Amalgam.lean`), eine Fallliste gibt es nicht mehr.
