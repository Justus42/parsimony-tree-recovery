# Regeln, welches Umhängen den Baum verbessert

Zu Behauptung D aus `versuche/nachbarweg.md`. Alles nur gerechnet, am Rand n = 3k + 3, Einzelheiten in `umhaengen-suche/BERICHT.md`, Abschnitt 4.

- **Gefallen:** „Ein Umhängen über höchstens drei Kanten reicht“ bei 8 Blöcken, (12, 3). Beispiel T = (((((((0,1),3),4),5),6),7),2), S = ((0,7),((1,2),(((3,4),5),6))), Größen (2,2,2,1,1,1,1,2).
- **Gefallen:** „Das Umhängen mit den meisten gemeinsamen Quartetten hilft“ schon bei 7 Blöcken, (12, 3).
- **Gefallen:** „Ein Block reicht“, wenn man die gemeinsamen Teilbäume vorher nicht zusammenfasst, bei 8 Blöcken, (12, 3).
- **Hält bisher:** Regel R: gemeinsame Teilbäume ganz zusammenfassen, dann genügt das Umhängen eines einzigen Blocks.
- **Warnung:** Grobe Abschätzungen reichen nicht. Bei der „Leiter“ (Abschnitt 3 dort) liegt S weit weg von T, und das beste Umhängen hilft kaum.
