# Neuer Zugang: was dabei verworfen wurde

Stand 23.12.2026, Claude Opus 5.6. Der Zugang selbst steht in `../neuer-zugang/BERICHT.md`. Hier nur die Sackgassen.
Alles gerechnet oder behauptet, nichts geprüft. Programme in `../neuer-zugang/nebenrechnungen/`.

| Idee | Woran sie scheitert | Was bleibt |
|---|---|---|
| Nur die lineare Struktur benutzen: S durch irgendeine umkehrbare Umrechnung x → gx + v der Merkmale ersetzen | **Falsch.** Schon bei n = 9, k = 2 gibt es ein lineares g mit Überschuss −6 (`recoding.cpp`, Zeuge in Python nachgerechnet) | Mit g = 1 und beliebigem v (S gegen ein verschobenes Merkmal) fand die Suche kein Gegenbeispiel im Bereich n ≥ 3k + 3 |
| Nur benutzen, dass sich l(x,S) beim Umfärben eines Blatts um höchstens 1 ändert, dazu gleiche Verteilung | Als lineares Programm am Rand negativ, etwa −15,6 bei der Raupe mit n = 9, k = 2 | Die fehlende Tatsache ist die Submodularität (Bericht, Abschnitt 2) |
| A_(k−1)(T) und A_k(T) durch Umfärben je eines Blatts paaren | Es gibt x mit l(x,T) = n/4, bei denen kein einzelnes Umfärben l erhöht (Viererblöcke 0011) | nichts |
| Über das Weglassen jedes Blatts mitteln und so eine Gleichung für den Überschuss gewinnen | Für n = 6, 7, 8 gibt es keine lineare Gleichung zwischen dem Überschuss und den Überschüssen der verkleinerten Bäume (Rangrechnung) | Als Ungleichung mit ein oder zwei passend gewählten Blättern fand die Suche für n = 9 bis 12 kein Gegenbeispiel (`leaf_deletion.cpp`). Mit nur einem Blatt ist sie falsch (n = 10) |
| Nur den Mittelwert von l(·,S) und die Submodularität benutzen | Reicht bei vielen Kirschen nicht, etwa −46 bei n = 12, k = 3 | Für die meisten Formen von T reicht es |
| Umordnen, Lemma H, Nullstellen | Im Repo schon vorhanden, nur anders geschrieben | nichts Neues |
