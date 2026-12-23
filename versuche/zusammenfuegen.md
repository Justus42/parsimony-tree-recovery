# Beweise von P⁺ ohne Zerlegung in Umbaustellen: drei Ideen und was aus der ersten wurde

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Ergebnisse, die halten (Status behauptet), stehen in `../zusammenfuegen/BEWEIS.md`. Hier stehen die Ideen, die Gründe und die Fehlschläge.

## Warum zwei naheliegende Wege nicht genügen

- **Rekursion in den Blockgrößen** (`../viele-tausche/BEWEIS.md`, Satz 2) endet bei Blöcken mit 1 und 2 Blättern. Darunter hieße die Formel „Block mit −1 Blättern“, mit negativen Einträgen. Sie kennt nur Blattzahlen, nicht die Form der Bäume. Die ganze Schwierigkeit steckt im Rest.
- **T und S gemeinsam verkleinern:** Hat T eine Kirsche, die S nicht hat, bleibt ein Rest mit wechselndem Vorzeichen (`kirschen-induktion.md`). S schrittweise zu T umbauen ist Behauptung D, die Fassung D₁ ist widerlegt (`d1-widerlegt.md`).
- **Gemeinsamer Grund:** Lokale Vergleiche geben Beiträge mit beiden Vorzeichen, erst die Summe ist positiv. Am Weg kann man die Summe mitführen, weil alles linear im Zustand ist. Treffen zwei veränderte Arme zusammen, ist es bilinear.

## Die drei Ideen

a) **Schnelltest bei u = √3.** Aus P⁺ folgt dort eine Ungleichung ohne k und ohne Reihen. Scheitert ein Ansatz schon hier, ist er erledigt. *Hat sich bewährt.*
b) **Eine Aussage für beliebige gewurzelte Paare, die beim Zusammenfügen erhalten bleibt.** Dann ginge Induktion über den Baum ohne Umbaustellen. *Bearbeitet, nicht gelungen, siehe unten.*
c) **Abzählen statt abschätzen.** Potenzen von u zählen Wälder, vielleicht zählt F selbst etwas. *Nicht begonnen.* Satz 1 in `../zusammenfuegen/BEWEIS.md` (Änderungszahl als Summe über die Ecken) wäre dafür ein möglicher Anfang.

## Idee b: was gefallen ist

- **Aussagen nur über die Störung, mit festen Grenzen.** Ausgeschlossen: Die Störung ist unbeschränkt (Satz 4 dort).
- **„Zwei veränderte Hälften behalten mindestens die Hälfte der Summe beider Vorsprünge“, für jeden Koeffizienten von F.** Falsch bei 6 + 6 Blättern (23/48). Mit einem anderen festen Bruchteil vermutlich auch falsch, der Quotient fällt bei umgedrehten Raupen immer weiter.
- **Eine einzige lineare Ungleichung „Vorsprung ≥ λ·Störung“ bei u = √3.** Ein lineares Programm findet λ, das für alle gewurzelten Paare bis 8 Blätter stimmt und mit dem jede Verbindung zweier solcher Hälften nichtnegativ ist. Beim Zusammenfügen erhält sich die Ungleichung aber knapp nicht (es fehlt etwa 1 % der Störung). Der Grund ist das Anhängen eines unveränderten Blocks: Es verkleinert die Störung nicht in jeder Richtung. Eine Ungleichung genügt also nicht.
- **Ein System solcher Ungleichungen für dichte, beliebig verzweigte Nachbartausche.** Suche mit Schnittebenen in sechs Dimensionen, je höchstens 25 Minuten. Nach zehn Runden mit 48 Ungleichungen war der Bereich noch nicht abgeschlossen, und die größte Verletzung ging nicht zurück. Alle Ecken je Runde zu berechnen ist schon hier der Engpass. Kein Beleg, dass es kein System gibt.

Die letzten zwei Punkte sind Gleitkomma. Die Suchprogramme liegen nicht im Repo, weil sie nichts beweisen.

## Was offen und brauchbar ist

1. **Der Kandidat bei u = √3 mit der Ableitung** (F₀, Abschnitt 6 dort): Faktor ½ hielt an allen Paaren bis 7 + 7 Blätter. Er würde alle Paare mit gemeinsamer Kante und Umbau auf beiden Seiten erledigen.
2. **Paare ohne gemeinsame innere Kante** erreicht keine Aussage über das Zusammenfügen. Das ist der Teil, für den ein anderer Gedanke fehlt. Von allem hier fassen nur Satz 1, 2 und 5 solche Umbauten überhaupt an.
3. **Bedingte Varianz trägt Satz 2 für beliebig große Umbauten.** Für F₀ müsste man E[(θ + W/3 + 7/6)·W²] ≥ 0 zeigen (gleichwertig zu F₀ ≥ 0). Der Faktor in der Klammer kann negativ sein. Gesucht ist ein Grund, warum große W² nicht mit sehr kleinem θ zusammenfallen.
