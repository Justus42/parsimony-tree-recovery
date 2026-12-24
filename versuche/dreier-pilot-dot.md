# Dreierumbauten ohne Abstand (Dot): Ungleichung (5) widerlegt

Stand 24.12.2026. Fremder Bericht: `../fremdberichte/2026-12-24-dot-dreier-pilot.md`. Nicht zu verwechseln mit dem Dreierschritt in `dreierschritt.md`.

**Worum es geht.** T und S haben denselben Träger. Sie unterscheiden sich nur in beliebig vielen angehängten Dreiern, ((a,b),c) in T gegen ((a,c),b) in S,
ohne Mindestabstand. Dot betrachtet einen gewurzelten Außenteil mit N Blättern. p_j zählt dessen Färbungen mit j Wechseln in T, bei denen beide Bäume an der
Wurzel eindeutig die Farbe 0 melden. X_{N,r} = 2^r·binom(N−1−r, r) ist dieselbe Zahl für einen Baum allein.

**Nur behauptet (Dot), nicht unabhängig gegengelesen:** die Zerlegung (1) des Vorsprungs in Preis minus Störterm und der Verzweigungsoperator (2) mit fünf Polynomen.

**Widerlegt durch Rechnung: Ungleichung (5),** p_j·X_{N−2,j−1} ≥ p_{j−1}·X_{N−2,j}. Dot hatte sie vermutet und bis 300 Dreier getestet, ohne Verstoß.
Gegenbeispiel: 1.024 geänderte Dreier auf gleichmäßig verzweigtem Träger, N = 3.072. Sie fällt für alle j von 712 bis 825 (114 Verstöße), also innerhalb des
Bereichs j ≤ (N−3)/3. Exakt in ganzen Zahlen, Nachrechnung des Koordinators: `../fremdberichte/nachrechnung_dreier.py`, Ausgabe `nachrechnung_dreier.txt`.
Ein zweites eigenes Programm des Schriftführers (nicht abgelegt) gibt dieselben Werte. Beides ist kein Prüfurteil. Dots Archiv enthält das Gegenbeispiel nicht.

**Offen: p_j ≥ p_{j−1} für j ≤ (N−3)/3.** Das würde nach Dot für alle Dreierumbauten genügen (behauptet, stützt sich auf (1)). Es hält auch im Beispiel oben.
Kein Beweisansatz bekannt.

**Abstände bei gleichmäßiger Verzweigung,** jeweils der kleinste relative Abstand im Bereich j ≤ (N−3)/3 (gerundet):

| Dreier | N | Abstand zu (5) | p_j/p_{j−1} − 1 |
|---:|---:|---:|---:|
| 128 | 384 | 0,0025 | 0,033 |
| 256 | 768 | 0,00075 | 0,016 |
| 512 | 1.536 | 0,00012 | 0,0079 |
| 1.024 | 3.072 | −0,00008 | 0,0040 |

Der Abstand zu (5) schrumpfte zuletzt auf ein Drittel bis ein Sechstel je Verdopplung und wurde dann negativ. Der Abstand der offenen Aussage halbiert sich
etwa, das entspricht rund 12/N. Setzt sich das fort, wird er beliebig klein; bis N = 3.072 blieb er positiv. Gerechnet sind 4, 8, …, 1.024 Dreier, andere Trägerformen nicht.

**Lehre:** Ein Test bis 300 Kopien reicht nicht. Entscheidend ist, wie der Abstand bei jeder Verdopplung schrumpft (Sieb in `ideenrunde-auswahl.md`).
