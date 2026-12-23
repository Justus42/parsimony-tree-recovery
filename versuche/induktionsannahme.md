# Endliches System von Ungleichungen für den Kirschenschritt: gescheitert

Stand 23.12.2026, Claude Opus 5.5, Runde 11, zweiter Auftrag. Ausführlich in `../induktionsannahme/BERICHT.md`. Nur Rechnung, nicht geprüft.

**Versucht:** Für alle Paare bis n = 10 die Größen der Lageanalyse (Gesamtvorsprung, eingeschränkter Vorsprung E, Kopplung L, Vorsprung
des kleinen Paares) und Q mit seinen Teilen berechnet und die schärfsten gültigen Ungleichungen zwischen ihnen bestimmt (Kegel, qhull).

**Gescheitert, weil:** Bei n = 8, 9 und 10 fallen jedes Mal Ungleichungen, die vorher scharf und gültig waren (bei n = 10 drei von fünf, mit
Q drei von acht). Die neuen scharfen Paare wechseln mit n. Aus den schärfsten Ungleichungen bis n = 10 lässt sich also kein stabiles System ablesen; dass es kein
schwächeres endliches System gibt, ist damit nicht gezeigt, und über n > 10 sagt die Rechnung nichts. Auch der Kandidat „E ⪰ 0“ ist falsch (n = 9, exakt), ebenso „Kopplung ⪰ 0“ (n = 8).
JQ lässt sich nicht auf E und Kopplung aufteilen.

**Brauchbar:** `zust.cpp` (alle Paare bis n = 10 mit allen Teilgrößen, unabhängig nachgezählt), die Randaussage „nur a = a(k) prüfen“, JQ für
n = 10 vollständig ohne Verstoß (Reserve 0,2875, beste Kirsche 0,538).
