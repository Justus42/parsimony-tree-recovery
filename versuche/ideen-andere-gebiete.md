# Ideen aus anderen Gebieten: alle sechs gefallen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. Beweise im Bericht gegengelesen (`../pruefungen/pr-138.md`), kein Mathematiker hat geprüft. Einzelheiten, Programme und Bezeichnungen in `../ideen-andere-gebiete/BERICHT.md`.

| Ansatz | Woran er scheitert |
|---|---|
| R hat nur reelle Nullstellen (Darroch) | falsch ab n = 9: R = 5 + 23z + 27z². Stimmt für n ≤ 8 |
| Mittlerer Vorsprung E[s − t \| t = k] ist konkav in k (Jensen) | falsch bei n = 9: R = 1 + 6z + 4z² |
| F_K/[w^K]u^e steigt erst und fällt dann | e = 1 falsch bei n = 10, e = 4 falsch bei n = 12 |
| F_K/[w^K]u^{n−2} ist eine Momentenfolge (alle höheren Differenzen mit festem Vorzeichen) | zweite Differenz bei K = 0 falsch, schon bei n = 7 |
| M für jedes Blatt einzeln, mit beliebiger Korrektur φ(T) − φ(S) | bräuchte Konstante 3295/2944 statt 17/18 |
| F als nichtnegative Summe von Produkten über vier Gruppen von Blöcken | ab sechs Blöcken unmöglich (exaktes Zertifikat). Bei fünf ging es im Beispiel |
| (j+1)·r_{j+1} ≥ (n − 8 − 2j)·r_j | für große j schon bei Nachbarbäumen falsch, für kleine j nur eine Verschärfung der Vermutung |

**Zuletzt gefallen:** V, „F_K/[w^K]u^{n−2} wächst nie mit K“. Gegenbeispiel mit n = 20 (`gegensuche-v-und-m.md`). Zusammen mit M folgt aus V die Vermutung weiter für jedes einzelne Paar, für das beide gelten, aber nicht mehr für alle Paare. Gründe gegen V als Beweisweg stehen in `ordnungsprinzip.md`.
