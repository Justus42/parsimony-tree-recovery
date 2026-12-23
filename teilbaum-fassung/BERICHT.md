# Teilbaum-Fassung: T gewinnt auch, wenn man nur die Blätter eines Teilbaums von T sieht

Stand 23.12.2026, Claude Opus 5.6, Beweiser in der Ideenrunde (Runde 9). **Weder J★ noch M noch die Vermutung ist bewiesen, auch für kein neues Paar.** Neu ist eine vermutete Aussage K. Alles hier ist Gleitkomma, nichts ist gegengelesen, nichts steht in Lean.
**Die Arbeit ist abgebrochen.** Um etwa 16:55 Uhr deutscher Zeit hat ein Sicherheitsfilter die Weiterarbeit an K gestoppt. Der Schritt wurde nicht wiederholt und nicht umformuliert. Dieser Bericht enthält nur, was vorher gerechnet war.

## Die Aussage K

t = l(x,T), s = l(x,S), W = s − t über alle 2ⁿ Färbungen. w(x) = [z^k](1+2z)^a z^{t(x)}, für a = 0 ist w = 1 genau auf A_k(T). C sei die Blattmenge auf einer Seite einer Kante von T. π_C w ist der Mittelwert von w, wenn nur die Farben auf C fest sind und die übrigen Blätter ausgewürfelt werden.

> **K (vermutet).** Für alle T ≠ S, jede solche Menge C und alle k ≥ 1, a ≥ 0 mit n + 2a ≥ 3k + 3 ist Σ_x π_C w(x)·W(x) ≥ 0.

- **Verhältnis zur Vermutung.** Ist C die Menge aller Blätter und a = 0, steht links der Vorsprung aus der Vermutung. K gibt dort nur „≥ 0“. Für den strengen Sieg müsste man für C = alle Blätter „> 0“ verlangen, so wie es in den Rechnungen auch herauskam. K verlangt also mehr als die Vermutung.
- **Warum das interessant ist.** Der Rauschweg aus Pull Request 148 würfelt alle Blätter gleich stark aus und ist bei wenigen Änderungen falsch. Hier werden nur ganze Teilbäume von T ausgewürfelt. Man kann C deshalb Kirsche für Kirsche bis zu allen Blättern wachsen lassen.
- **Dieselbe Aussage für M:** Statt w das Gewicht −3t² + (2n − 7)t aus `../versuche/m-allgemein.md`.

## Rechnung

| Prüfung | Umfang | Verstöße im Bereich |
|---|---|---|
| `exhaustive.py`, n = 7, 8, 9 | jede Form von T, alle S, alle C, kleinstes a, k bis 4, 5, 5, dazu das Gewicht aus M | 0 |
| `search.py`, n = 10, 11, 12, 13 | 468.000, 513.000, 231.000, 188.000 Auswertungen, absteigende Suche | 0. Kleinste Werte um −10⁻⁶, das ist Rundung |

- **Gegenprobe:** Außerhalb des Bereichs (Zeilen mit „!“) findet `exhaustive.py` Verstöße, bei n = 7, 8 und 9.
- **Zusammensetzen:** Entsteht C aus C₁ und C₂ an einer Ecke von T, war der Wert für C bei n = 7 bis 9 nie negativ und fast immer mindestens 0,18 mal die Summe der Werte für C₁ und C₂. Ausnahme ist die Form aus vier Kirschen bei n = 8: Dort ist das Verhältnis für M, (k, a) = (3, 2) und (5, 5) gleich 0.
- **Grenzen:** `exhaustive.py` meldet erst Werte unter −0,01, die Summe läuft dabei über 2^(n−1) Färbungen. Sehr kleine Verstöße könnten fehlen. `search.py` landet oft bei Bäumen, für die der Wert genau 0 ist, und sucht dann nicht weiter. Beides sind Hinweise, keine Belege.

## Gefallen

- **K für mehrere getrennte Teilbäume zugleich** (gegenseitige Lage der Farben unbekannt): negativ schon bei sechs Blättern in der Grenzform von M mit sehr großem Rest. Einmal in Gleitkomma gerechnet, Programm nicht im Repo.
- **Vorsprung Ecke für Ecke von T:** Einzelne Ecken sind auch in der einfachsten Form (Gewicht −t) negativ, etwa T = ((a₁,a₂),(b₁,b₂)) gegen S = ((a₁,b₁),(a₂,b₂)). Bekannt aus `../versuche/rauschweg.md` (Pull Request 148) für genau k.

## Offen

Ein Beweis von K fehlt, auch ein Ansatz, der alle S erfasst. Ob K für größere n hält, ist nicht geklärt. Sinnvoll wäre zuerst ein Gegenspieler mit exakter Rechnung.

## Wiederholen

    cd teilbaum-fassung                 # Python 3 mit numpy
    python3 exhaustive.py 9             # 30 s; auch 7 und 8
    python3 search.py 12 3 50           # n, Startwert, Sekunden

In `search.txt` steht je Gewicht: kleinster Wert, Größe von C, T, S, C.

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6, kein Mathematiker hat geprüft. **Quellen:** nur die genannten Ordner dieses Repos und Pull Request 148. Ob K anderswo steht, wurde nicht gesucht. Aus dem Repo von Pomirleanu wurde nichts benutzt.
