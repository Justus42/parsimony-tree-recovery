# Induktion über Kirschen: welche verschärften Aussagen fallen und welche bisher hält

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **Nur gerechnet, nichts davon ist bewiesen.** Was bewiesen werden konnte (Status behauptet), steht in `verschmelzen/BEWEIS.md`.
Gegenbeispiele nachzählen: `python3 verschmelzen/check_candidates.py` (eigenes Zählprogramm, alle 2^n Merkmale). Suche: `verschmelzen/candidates.cpp`.
G(X) ist Σ l(x, X) über A_k(T), T₁∘T₂ der Baum aus zwei gewurzelten Teilen mit einer Verbindungskante. Ein gewurzelter Teilbaum „sendet ∗“, wenn beide Farben an seiner Wurzel gleich gut sind.

## Warum die einfache Induktion nicht geht

Hat T die Kirsche {i, j}, S aber nicht, bleibt außer den zwei kleineren Fällen ein Rest: Merkmale, bei denen i und j in S an verschiedenen Stellen mit festen Farben hängen. Sein Vorzeichen wechselt. Außerdem liegt der Teil mit n − 1 Blättern
am Rand außerhalb des Bereichs. Gesucht war deshalb eine Aussage, die man Stück für Stück an S aufbauen kann.

## Gefallen

Alle Beispiele liegen im Bereich n ≥ 3k + 3.

1. **Knotenweise Konflikte:** „An jedem inneren Knoten von S gibt es über A_k(T) mindestens so viele Änderungen wie über A_k(S).“ Falsch bei (6, 1): 0 gegen 4.
2. **Knotenweise Übereinstimmungen:** „An jedem Knoten von S senden beide Äste über A_k(T) höchstens so oft dieselbe Farbe wie über A_k(S).“ Falsch bei (7, 1): 16 gegen 14. Auch die Summe über einen ganzen Teilbaum hält nicht, siehe Punkt 7.
3. **Teilbäume ohne Korrektur:** „Die Änderungen innerhalb eines Teilbaums von S sind über A_k(T) am seltensten, wenn der Teilbaum auch in T vorkommt.“ Falsch bei (9, 2): 262 gegen 264.
4. **Quotientenvergleich:** „Die Koeffizienten von H (Lemma H) wachsen in jedem Schritt mindestens um denselben Faktor wie beim knappsten Nachbarn (2, 2, 2, n − 6).“ Hätte sich gut vererbt. Falsch bei n = 12: 8, 46, 80 gegen 1, 8, 12. Es scheitert nicht am Rand, sondern
   bei kleinem k: Sehr verschiedene Bäume haben schon bei k = 1 einen großen Abstand.
5. **T statt S umbauen:** „Macht man eine Kirsche von S auch zu einer Kirsche von T, sinkt der Abstand.“ Falsch bei (12, 3): 328 vorher, 340 nachher in beide Richtungen. Bei (9, 2) fand die Suche nichts. Dasselbe Bild wie beim Umbau von S (`nachbarweg.md`, Punkt 1).
6. **Gemeinsamer Schnitt, eine Seite:** T = T₁∘T₂ und S = S₁∘S₂ haben eine Kante mit derselben Blattaufteilung. „Ersetzt man S₁ durch T₁, sinkt G.“ Falsch bei (12, 3): 280 vorher, 290 nachher. Bei (9, 2) war das Kleinste genau 0.
7. **Teilbäume mit Korrektur (V):** „Σ_{x ∈ A_k(T)} (Änderungen in τ − ½·[τ sendet ∗]) ist über alle gewurzelten Bäume τ auf c Blättern am kleinsten, wenn τ in T steckt.“ Bis auf ½ ist das die mittlere Änderungszahl von τ mit einem zusätzlichen Blatt an der Wurzel, dessen Farbe
   ausgewürfelt wird. Das war der aussichtsreichste Kandidat: Er baut S von den Blättern her auf, ohne T anzufassen, und bei (9, 2) und (12, 3) fanden 16 und 8 Millionen Vergleiche nichts. **Falsch bei (15, 4)** mit c = 14: 62.578 gegen 62.592 (doppelt gezählt). *Lehre:* Suchen bis n = 12 reichen für solche Aussagen nicht.

## Hält bisher

> **W (gemeinsamer Schnitt, Mittel).** Sei n ≥ 3k + 3, T = T₁∘T₂, S = S₁∘S₂ mit demselben Schnitt, T₁ ≠ S₁, T₂ ≠ S₂. Dann ist 2·G(S₁∘S₂) ≥ G(T₁∘S₂) + G(S₁∘T₂).

- *Was W brächte (berichtigt am 22.12.2026):* Hier stand, mit W genüge die Vermutung für Paare ohne gemeinsamen echten Schnitt. **Das war falsch.** In T₁∘S₂ gegen T₁∘T₂ ist die Seite T₁ gleich, dort greift W nicht mehr, der Schnitt bleibt aber gemeinsam. Richtig ist: Fasst man gemeinsame Teilbäume
  zu Blöcken zusammen und wendet W immer wieder an, bleiben genau die Paare übrig, deren **Blockbäume** keinen gemeinsamen echten Schnitt haben, mit Blöcken **beliebiger Größe**. Schon die Nachbarbäume (vier Blöcke) gehören dazu.
- *Was für diese Paare noch fehlt:* Bis acht Blöcke deckt sie Satz D in `verschmelzen/BEWEIS.md` ab (Status behauptet). Ab neun Blöcken ohne gemeinsamen Schnitt der Blockbäume ist nichts bekannt, weder für große Blöcke noch für lauter einzelne Blätter.
- *Exakte Formel für einen Spezialfall:* Unterscheiden sich T₁ = ((a,b),c) und S₁ = ((a,c),b) nur durch einen Nachbarschritt mit Teilbäumen der Größen a, b, c, dann ist Σ_x z^{l(x,T)}·(l(x, S₁∘S₂) − l(x, T₁∘S₂)) = 2z(1 − z)·X_aX_bX_c·P(z).
  P zählt die Färbungen der anderen Seite, bei denen T₂ und S₂ beide Farbe a senden, nach Änderungen in T₂. (Von Hand hergeleitet, an einem Beispiel nachgezählt.)

Suche mit zufälligem Abstieg, `candidates.cpp`, alle Läufe in `verschmelzen/ergebnisse/candidates.txt`:

| n, k | Vergleiche | kleinster Wert von 2G(S₁∘S₂) − G(T₁∘S₂) − G(S₁∘T₂), halbe Zählung |
|---|---|---|
| 9, 2 | 10,6 Mio. | 6 |
| 12, 3 | 10,3 Mio. | 10 |
| 13, 3 | 3,2 Mio. | 30 |
| 15, 4 | 3,8 Mio. | 42 |
| 18, 5 | 0,36 Mio. | 396 |

Bei n = 3k + 2 fällt W für k = 4 (n = 14, Wert −14), für k = 2 und 3 fand die kurze Suche dort nichts. V hielt bis n = 12 und fiel erst bei n = 15, dasselbe kann W bei größerem n passieren. Bei n = 18 ist die Suche dünn. Numerik ist ein Hinweis, kein Beleg.

*Nachtrag:* Für höchstens neun gemeinsame Blöcke ist W inzwischen behauptet (`gemeinsamer-schnitt/BEWEIS.md`, nicht geprüft). Dort stehen auch eine exakte Zerlegung am gemeinsamen Schnitt und eine Suche bis 48 Blätter ohne Gegenbeispiel. Allgemein ist W offen.

## Ein eigener Fehler unterwegs

Die erste Fassung der Suche zu W vergaß die Änderungen auf der zweiten Seite und meldete W als gefallen. Aufgefallen ist das beim Nachzählen mit dem zweiten Programm.
