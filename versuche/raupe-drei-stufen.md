# Raupe: Kette aus drei benachbarten Stufen

Stand 23.12.2026, Claude Opus 5.6. Gerechnet, nicht geprüft. Ausführlich in `../raupe/BERICHT.md`, Abschnitt 3 und 4.

* **Versuch:** Für die Raupe T und jede zulässige Funktion s die Vermutung aus d_{j+1} − d_j ≤ θ_j (d_j − d_{j−1}) gewinnen, d_j = mittlerer Überschuss auf Stufe j.
* **Woran es hängt:** Keine Formel für die Gewichte gefunden. Bei n = 3k + 2 kann die Kette ab n = 26 nicht mehr funktionieren. Bei n = 3k + 3 schrumpft ihr Spielraum gegen 0 (höchstens 0,037 bei n = 300).
* **Zweiter Versuch:** Submodularität für je zwei abweichende Stellen, gemittelt über die freien Farben. Gilt für die letzten beiden Stellen (Lemma mit Handbeweis), für andere Paare im Allgemeinen nicht.
* **Was bleibt:** Bei der Raupe reichen bis n = 13 Submodularität, Einzelblätter höchstens 1 und der Mittelwert. Kein Hinweis, dass bei größerem k neue Eigenschaften nötig werden.
