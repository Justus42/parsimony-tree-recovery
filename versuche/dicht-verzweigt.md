# Dichte Umbauten: Glied für Glied abschätzen geht am Weg, nicht in verzweigten Bauplänen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Gehört zu `../dicht-am-weg/BEWEIS.md`, Bezeichnungen wie dort. Alles hier ist nur in Gleitkomma gerechnet, nicht gegengelesen.

**Ziel.** e ≥ δ für beliebig dichte Nachbartausche auch dann, wenn an einer Ecke drei umgebaute Äste zusammenkommen.

**Woran es scheitert.** Entlang eines Weges ist jeder Beitrag f_j ≥ 0, bis auf den letzten. Am Weg sind die anderen Arme einer Gruppe Blöcke, und ein Arm trägt den Zustand. In verzweigten Bauplänen tragen mehrere Arme einen Zustand, und f_j wird mehrfach linear statt linear. Bei gezielter Suche werden einzelne f_j deutlich negativ: Das bedingte Mittel E[t − Et | u = v = 1] eines Arms fällt bis etwa −0,9, nötig wären mindestens −4/9.
Ein negatives e für das ganze Paar kam dabei nicht vor. Es scheitert die Methode, die Aussage ist weiter offen.

**Was helfen könnte.**
- Den Zustand um die schon aufgelaufene Summe Σ f_i erweitern (dieselbe Idee wie am Ende von `dichte-tausche.md`) und nur die Gesamtsumme abschätzen.
- Einen Bereich R suchen, der auch unter dem Zusammenführen zweier umgebauter Äste abgeschlossen ist. Das ist bilinear, geprüft wird dann an Paaren von Ecken von R.

**Nebenbei.** Eine frühere Fassung verlangte dieselbe Schranke für alle Glieder mit d ≥ 3. Bei Gruppen mit sechs Armen (w = 4) reichte das nicht, um das letzte Glied auszugleichen. Abhilfe: Das erste umgebaute Glied hat links nur einen Block, und dort ist die Schranke viel besser.
