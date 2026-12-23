# Tausche ohne Abstand: Umwege auf dem Weg zu `ohne-abstand/BEWEIS.md`

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Begriffe wie dort. Alles hier sind Rechenerfahrungen, nichts ist gegengelesen.

- **Beiträge über ein Fenster zusammenzählen.** Statt der ganzen Summe nur die letzten Beiträge gemeinsam ≥ 0 zeigen und sonst weiter zurückschauen. Gescheitert: Nach drei Schritten waren noch 6.042 von 6.450 Fällen offen.
- **Summe mitführen, Folgebedingungen einfach sammeln.** Die Liste wächst ohne Ende (nach vier Minuten 435 Bedingungen, 3.740 offene Fälle). Abhilfe: nach jedem Tausch etwas mehr verlangen (Störung mal 5/4).
- **Dieses „etwas mehr“ auch nach gewöhnlichen Blöcken.** Dann wächst die Liste wieder endlos, denn Ketten wie „Block 2, Block 2, Block 2, …“ sammeln den Faktor immer wieder an. Abhilfe: nur nach Tauschen.
- **Störungsschranken mit festen Konstanten, C·Y_n.** Sie lassen sich beweisen, sind aber bei w¹ zu grob (dort ist q = 0, die Schranke erlaubt aber 0,3·Y_n). Die Liste schließt sich damit nicht. Abhilfe: C(u) statt C, mit C(1) fast genau.
- **Sehr enge Schranken in einem Schritt beweisen.** Mit nur 10 % Reserve verdoppelt sich die Zahl der offenen Fälle bei jedem Schritt des Zurückschauens. Abhilfe: drei Sätze von Schranken nacheinander, jeder etwas enger.
- **Faktoren vor Bedingungen mit F(D) als beliebige Reihen in u.** Geht nicht: Bei u = √3 ist dw/du = 0, der F-Teil verträgt dort keinen Spielraum. Es bleiben Zahlen ≥ 0 mal w^s.
- **Zu grobes Raster im linearen Programm.** Prüft man nur einzelne Ordnungen in w, werden Lücken dazwischen negativ, und die exakte Prüfung lehnt richtige Aussagen ab. Das sah lange so aus, als schließe sich die Liste nicht. Abhilfe: zweiter Versuch mit allen Ordnungen bis 32 und dichter darüber.

**Nicht probiert:** Gruppen mit fünf bis acht Armen als weitere Buchstaben, und zwei veränderte Arme, die sich ohne Abstand treffen.
