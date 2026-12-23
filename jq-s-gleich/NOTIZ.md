# JQ im Fall S° = T°: Beweisversuch, nicht gelungen

Stand 23.12.2026, Claude Opus 5.5, Runde 11, zweiter Auftrag (Nachtrag, auf zwei Stunden begrenzt). Nur Rechnung und Überlegung,
nichts gegengelesen, nichts in Lean. Bezeichnungen wie in `../induktionsannahme/BERICHT.md` und `../j-stern-gleich/BERICHT.md` (PR 167).

**Ziel.** T und S unterscheiden sich nur darin, wo die zwei Blätter i, j einer Kirsche von T sitzen (S° = T° = R). Dann ist
Δ(T°,S°) = 0 und Q(T°,S°) = 0, und JQ mit γ = 1/4 heißt F − Q/4 ⪰ 0. Der Fall wird gebraucht, weil JQ ihn für jedes k mitumfasst.

## 1. Kurz

| | Ergebnis |
|---|---|
| Beweis | **nicht gelungen** |
| Woran | Q hängt von der **Reihenfolge** der Blöcke entlang der Arme ab, der Vorsprung nicht. Das Werkzeug aus PR 167 (fünf Größen je Arm, Schritte vertauschbar, Rückführung auf Blöcke der Größe 1 und 2 in beliebiger Reihenfolge) kann Q darum nicht darstellen. Man kann dort nicht einfach das Ziel h durch h − γzP_Q ersetzen und das lineare Programm neu laufen lassen |
| Abkürzung über die Schranke F ⪰ ¼u^{6−N}(XXX+DXX+XDX+XXD) aus PR 167 | trägt nicht, P_Q/Schranke wächst mit der Ordnung (`../induktionsannahme/BERICHT.md`, Abschnitt 4) |
| Reserve (größtes γ) | alle Paare n ≤ 10: mindestens **0,889** (einziger Wert unter 1 bei n = 9). Zufallsstichproben n = 10 bis 18: nie unter **1,000** |
| Aussicht für S° ≠ T° | **keine** über diesen Weg, siehe Abschnitt 4 |

## 2. Q hängt von der Reihenfolge der Blöcke ab (Rechnung)

`reihenfolge.py` nimmt alle Bäume R mit N Blättern (eine Form je Gestalt), alle Lagen p, q₁, q₂, liest die drei Arme als Folgen von
Blockgrößen ab (vom Ende zur Mitte, wie `../j-stern-gleich/check_arms.py`) und fasst Lagen zusammen, deren Arme dieselben Blockgrößen
haben. Gezählt wird, wie oft P_Q (exakt) in einer Gruppe verschiedene Werte hat. Positivkontrolle: Für den Vorsprung Δ(T,S), der laut
PR 167 nur von den Blockgrößen abhängt, darf keine Gruppe zwei Werte haben.

| | N = 4 | N = 5 | N = 6 |
|---|---|---|---|
| Vorsprung, Gruppen mit zwei Werten | 0 von 21 | 0 von 63 | nicht gerechnet |
| P_Q, Gruppen mit zwei Werten | 1 von 21 | 8 von 63 | 40 von 155 |
| P_Q, auch der äußerste Block festgehalten | 0 von 24 | 3 von 84 | 24 von 233 |

Beispiel N = 4: Arm zu p aus den Blöcken (1, 2) oder (2, 1), Arm zu q₁ aus (1), Arm zu q₂ leer, zwei verschiedene P_Q. Ein Grund ist
schon in den Vierergruppen sichtbar, die i und j zusammen enthalten: Sie tragen X_{äußerer Block}·Π H_{übrige Blöcke des Arms zu p}·X_{A₁+A₂}
bei (eigene Herleitung, nicht nachgerechnet), und X₁H₂ = ½ + 2z ist nicht X₂H₁ = ½.

**Folge.** Ein Beweis braucht eine größere Algebra je Arm, die Lagen der Blöcke mitführt (etwa Präfixprodukte von H und Summen von X), dazu
neue Stufen-Lemmas wie in PR 167, Abschnitt 4. Die Rückführung „nur Blöcke der Größe 1 und 2“ gilt weiter, denn Q ist in jedem Block linear
mit derselben Rekursion (PR 165), aber die Reihenfolge der Einer- und Zweierblöcke ist dann nicht mehr gleichgültig. Das ist ein eigener,
großer Auftrag, kein Umbau des vorhandenen Zertifikats.

## 3. Wie viel Luft da ist

Alle Paare n ≤ 10 (aus `../induktionsannahme/`): kleinste Reserve 1,000 (n = 8), 0,889 (n = 9), 1,000 (n = 10). Bei n = 9 liegt der Wert
beim Paar `(0,(((((1,2),(3,7)),4),(5,8)),6))` gegen `(0,((((1,2),((3,7),(5,8))),4),6))`, Kirsche {5,8}, Stelle k = 2, a = 0.
`reserve.py` (Zufallsbäume R, zufällige Lagen, exakt gezählt, Stellen wie im Hauptbericht): n = 10, 12, 14 mit je 3000 Lagen, n = 16, 18
mit je 300 Lagen, kleinste Reserve jedes Mal genau 1. Der Wert 1 wird bei einem einzigen Umhängen erreicht, dort ist F = Q (PR 165).
γ = 1/4 hat also das Vierfache an Luft. Das ist Numerik, kein Beleg.

## 4. Aussicht für S° ≠ T°

Der Weg trägt nicht hinüber. Bei S° = T° fällt der ganze Schritt in eine Rechnung über drei Arme, weil T und S außerhalb von drei
Wegen gleich sind. Bei S° ≠ T° zerfällt der J★-Schritt in E + L (eingeschränkter Vorsprung und Kopplung), und beide hängen vom ganzen Paar
(T°,S°) ab, nicht von wenigen Armen. Nach `../induktionsannahme/BERICHT.md` ist E allein ab n = 9 negativ, L ab n = 8, und JQ lässt sich
nicht auf die beiden aufteilen. **Dieselbe Kopplung bleibt stehen.** Ein Beweis für S° = T° wäre ein weiterer abgeschlossener Teilfall,
kein Baustein für den allgemeinen Schritt.

## 5. Wiederholen

```
cd jq-s-gleich            # braucht /tmp/zust aus ../induktionsannahme/zust.cpp
python3 reihenfolge.py    # Abschnitt 2, etwa 2 Minuten
python3 reserve.py 12 3000 7
```

Ausgaben in `ergebnisse/`. **KI-Nutzung:** Claude Opus 5.5. **Quellen:** nur dieses Repo (PR 165, 167, 175). Aus fremden Repos ist
nichts übernommen.
