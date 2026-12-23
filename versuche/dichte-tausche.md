# Dichte Tausche: was auf dem Weg zu `gruppen/BEWEIS.md` nicht ging, und eine offene Idee

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Bezeichnungen wie in `viele-tausche/BEWEIS.md`. Alles hier ist nur in Gleitkomma gerechnet, nicht gegengelesen.

- **Abstand 1 mit einer Kugel, die jede einzelne Abbildung in sich überführt.** Gescheitert für alle getesteten Schrankensätze (Y bei den Gewichten 1 und 2, 1 und 8): Die Konstanten wachsen pro Durchgang um den Faktor 1,5 bis 2. Der Grund ist die Form der Kugel, nicht die Sache: Zusammen über mehrere Schritte schrumpfen die Störungen. Abhilfe war, zwei bis sieben Schritte gemeinsam zu betrachten.
- **Zu enge Kugel.** Mit den tatsächlich beobachteten größten Werten als Konstanten (plus 15 %) bleiben nach zwei Schritten zwei Drittel aller Fälle offen. Die unteren Schranken müssen deutlich lockerer sein als beobachtet.
- **Abstand 0 mit einzelnen Summanden.** Geht nicht, einzelne P̂(U_j) sind negativ (ab 5 Blättern).

**Offene Idee für Abstand 0.** Bei z = 1 schrumpft der Störungsanteil (q, a, b) auch ohne freie Ecke: Der größte Spektralradius in den getesteten Produkten von bis zu vier Tauschen war 0,63 je Tausch, bei Abstand 1 war es 0,47 (ab vier beziehungsweise drei Faktoren nur eine Auswahl). Eine Kugel sollte es also auch dort geben. Weil einzelne Summanden negativ sind, müsste man den Zustand um die schon aufgelaufene Summe erweitern: R ist linear in der Größe des noch folgenden Arms, R = r_x·X_c + r_y·Y_c, und (x, y, q, a, b, r_x, r_y) wird wieder linear abgebildet. Gesucht ist dann eine Schranke der Form r_x ≥ ρX_n − (Vielfache von q, a, b). Nicht ausprobiert.
