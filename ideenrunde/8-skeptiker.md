# Ideenrunde, 8. Auftrag: Auswahl des Skeptikers

Stand 24.12.2026, Claude Opus 5.6, Runde 12. Gelesen sind alle Berichte in `ideenrunde/` (1 bis 7, Thema 4 noch in PR 190), `freie-ideensuche/`, Dots Bericht und die passenden
Einträge in `versuche/`. Kein Mathematiker und keine zweite Sitzung hat das hier gegengelesen. Text und Rechnung: KI. Ein Beweisversuch wurde nicht gemacht.

## 1. Ergebnis

**Ich nenne keinen Weg.** Keine der übrigen Ideen ist widerlegt, aber keine ist einen Beweisversuch wert. Zur Vermutung selbst ist weiter kein Gegenbeispiel bekannt.

| Weg | Folgt die ganze Vermutung? | Umgeht er das Hindernis? | Erster Beweisschritt? | Urteil |
|---|---|---|---|---|
| Paarfluss | ja, mit „≥“ | – | – | widerlegt (PR 188) |
| **C½** | ja, der Schluss ist lückenlos (Abschnitt 2) | nein, die 75 % Luft gibt es nur scheinbar **[neu]** | keiner | nein |
| **Brücke** | ja, für jedes feste β > 0 | nein, nur für viele Farben, nicht für zwei **[neu]** | keiner | nein |
| **Flächen-Systeme F** | ja, über J★ | nein, verlangt mehr als J★ | keiner für alle n | nein |
| **BV** | ja, am Rand aber nur mit „≥“ | nein, am Rand ist BV die Vermutung | keiner | nein |
| Freie Nulllinie (Rest des Paarflusses) | nur mit „≥“ | nein, die Nulllinie hängt vom Paar ab | keiner | nein |

**[neu]** heißt: eigene Rechnung aus diesem Auftrag, Programme in `8-programme/`.

Der gemeinsame Grund: Jeder Weg ersetzt die Vermutung durch eine Aussage, die für jedes Baumpaar mindestens so viel verlangt, und keiner sagt, **warum** sie gelten sollte. Die Tests zeigen nur, dass die neuen Aussagen
vermutlich auch wahr sind. Das ist bei Folgerungen aus einer vermutlich wahren Vermutung zu erwarten.

## 2. C½

**Aussage.** Für jede Kirsche {i,j} von T aus zwei gemeinsamen Blöcken ist D(T,S) ≥ ½·min(D(T,S_i), D(T,S_j)), außer wenn S durch ein Umhängen aus T entsteht. Dabei ist S_i der Baum S, nachdem j neben i gehängt wurde.

**Der Schluss auf die Vermutung stimmt.** Ich habe ihn Schritt für Schritt nachvollzogen: n und k bleiben fest, die Blockzahl sinkt, S_i = T ist ausgeschlossen, und der Fall eines Umhängens ist in Lean geprüft.
Es genügt sogar eine Kirsche je Paar und irgendein c > 0. Darf c von n und k abhängen, ist die Aussage aber nur die Vermutung in anderen Worten (das sagt der Autor selbst).

**Die Induktion hilft beim Schritt nicht.** Sie liefert nur „D(T,S_i) > 0“. Zu zeigen ist B₀ ≤ A + B₂ + ½·D(T,S_i), und dafür müsste man wissen, *wie groß* D(T,S_i) ist. (A, B₀, B₂ sind Anzahlen von Färbungen, siehe `5-frei.md`, Abschnitt 1.)

**Die Luft ist nur scheinbar groß [neu].** Die 75 % beziehen sich auf den Vorsprung D. Verglichen werden aber A und B₀, und die sind viel größer als D. Luft heißt hier (D(T,S) − ½·D(T,S_i)) / B₀ für die bessere der zwei Richtungen:

| n (k am Rand) | 12 | 24 | 48 | 96 | 192 | 384 |
|---|---|---|---|---|---|---|
| Paar 1 | 1,93 | 0,71 | 0,30 | 0,14 | 0,066 | **0,033** |
| Paar 2 | 2,63 | 1,00 | 0,42 | 0,20 | 0,094 | **0,046** |
| Paar 3 | 1,68 | 0,63 | 0,28 | 0,13 | 0,062 | **0,031** |

(Exakt gezählt, `slack.py`. Je sechs Blöcke, einer davon wächst. Bei allen drei Paaren entsteht S nicht durch ein Umhängen.) Die Luft fällt wie 1/n. *Grund:* Unterscheiden sich T und S nur an wenigen Stellen, ist D/N_k von der Größe 1/n, während A und B₀ feste Anteile
aller Merkmale N_k bleiben. **Das gilt für jeden Faktor c, nicht nur für ½:** Die Luft ist höchstens D/B₀. Wer A und B₀ getrennt abschätzt, darf also bei großem n auch hier fast nichts verlieren. Die Beobachtung aus `5-frei.md`, Schritte mit Verlustfaktor seien leichter, hilft
deshalb gerade bei ähnlichen Bäumen nicht. Bei stark verschiedenen Bäumen ist die Luft echt (mindestens 2,0 bei 89 Zufallspaaren, n = 12 bis 18, `far.py`), aber die Induktion führt immer durch die ähnlichen Bäume hindurch.

**Der Grenzfall k → ∞ rettet es nicht.** Dort würde aus C½ nur die Aussage M folgen. M allein gibt die Vermutung nicht, und selbst M mit festem Abstand gibt sie nur ab einem riesigen k (behauptet, `../ohne-glattheit/BEWEIS.md`).

**Härtester noch fehlender Test:** ein einzelner, großer, verzweigter Umbau. Ich habe ihn mit dem Suchprogramm des Autors begonnen (Grenze für direktes Zählen von 18 auf 24 Blätter erhöht, sonst unverändert, 100 Sekunden je Zeile). Erlaubt ist ρ ≤ 2:

| Blöcke, n | 8, 12 (Kontrolle) | 13, 18 | 15, 18 | 18, 18 | 10, 21 | 13, 21 | 16, 21 | 21, 21 |
|---|---|---|---|---|---|---|---|---|
| größtes ρ | 1,129 (bekannt) | 1,053 | 1,028 | 1,007 | 1,045 | 1,008 | 0,994 | 0,983 |
| ausgewertete Paare | 3,4 Mio. | 8.601 | 7.438 | 5.597 | 2.185 | 866 | 571 | 336 |

Kein Verstoß. Bei n = 21 ist die Suche sehr dünn. Dass C½ vermutlich stimmt, ist aber nicht der Streitpunkt: Es fehlt ein Grund dafür.

## 3. Brücke

**Aussage.** Der Vorsprung bei zwei Farben ist mindestens β mal eine Größe C_k aus der Welt mit k + 1 Farben, geteilt durch den passenden Wert beim Nachbarbaum. C_k ist immer positiv.

**Folgerung:** lückenlos für jedes feste β > 0. Nach dem Blocktest kann β höchstens etwa 0,34 sein.

**Warum sie nicht trägt.**
1. *Was man abschneiden kann, ist nur C_k.* Der Autor nennt als entscheidende Prüfung, ob der Gewinn beim Abschneiden einer Kirsche bei zwei Farben durch den Gewinn von C_k nach unten beschränkt ist. In der Fassung, die zu seiner Abschneideregel passt, **ist das falsch [neu]**: Bei n = 12, k = 3 gibt es
   Kirschen, an denen der Gewinn bei zwei Farben in beiden Richtungen negativ ist, bei C_k aber klar positiv (`cut.py`, exakt):

   | D(T,S) | D(T,S_i) = D(T,S_j) | Gewinn bei zwei Farben | Gewinn von C_k |
   |---|---|---|---|
   | 342 | 346 | −4 | +76 |
   | 202 | 206 | −4 | +61 |
   | 320 | 322 | −2 | +43 |

   Gezeigt ist das für einzelne Kirschen. Ob es zu jedem Paar eine bessere Kirsche gibt, ist offen. Dass die Regel mit c = 1 fällt, war bekannt (`../versuche/vierer-schranke.md`), neu ist der Vergleich mit C_k.
2. *Am Rand passt es ohnehin nicht.* Auch bei einer gemeinsamen Kirsche braucht der Schritt das Paar mit n − 1 = 3k + 2 Blättern. Dort kann der Vorsprung negativ sein, C_k ist es nie. Die Brücke gilt dort für kein β > 0.
3. Damit bleibt sie, wie ihr Autor für diesen Fall selbst sagt, eine Umformulierung.

## 4. Flächen-Systeme F

**Folgerung:** lückenlos. Echte Bäume gehören zur Klasse K₂, für sie ist F genau J★, und „J★ ⇒ Vermutung“ ist in Lean geprüft.

**Warum sie nicht tragen.**
1. F verlangt mehr als J★, und zu J★ sind alle Beweisversuche gescheitert. Der Kopplungsterm wird in der Klasse mitgeführt, aber nicht abgeschätzt.
2. Der versprochene Beweis ist je Baum T ein eigenes, großes Rechenzertifikat. Für alle n bräuchte man ein Muster darin. Bei n = 8 sah es örtlich aus, ab n = 14 nicht mehr. `../versuche/vierer-schranke.md` meldet dasselbe von einem ähnlichen Programm.
3. In der Vorgängerklasse K₁ hielt die Vermutung bis elf Blöcke und fiel bei zwölf. K₂ ist über zwölf Blöcke ungetestet, und J★ selbst lief schon bei zwölf nicht mehr durch.

**Eigener Versuch, ohne Aussage.** Ich wollte K₂ über zwölf Blöcke hinaus angreifen und habe dafür nur Systeme betrachtet, die von wenigen Kennzahlen eines Wortes abhängen (T eine Raupe, n = 8 bis 18). Diese Auswahl war zu eng: Bei n = 12 und 15 ist darin auch der *größte* Wert 0, sie enthält dort also praktisch nur den Baum T selbst.
Das sagt nichts für oder gegen F. Das Programm liegt nicht im Repo. Der fehlende Test sind weiter 13 bis 16 Blöcke, nach Schätzung im Blocktest mehrere Millionen Unbekannte.

## 5. BV

**Aussage.** k·D_k ≥ (n − 3k − 3)·h_{k−1} für n ≥ 3k + 3.

**Folgerung:** fast. Abseits des Rands folgt die Vermutung. Genau am Rand steht rechts 0, BV sagt dort D_k ≥ 0. Das strenge „>“ fehlt, und mehr als die Vermutung (mit „≥“) steht am Rand nicht da.

**Warum es nicht trägt.** Der Rand ist der schwere Fall, und dort ist BV keine Umformung, sondern dieselbe Ungleichung. Für den Schritt von n − 1 nach n braucht BV die breitere Fassung BV⁺, und BV⁺ bräuchte eine dritte, die falsch ist (`../freie-ideensuche/BERICHT.md`, Abschnitt 4).
Als Prüfstein und für die Umformungen U1 bis U5 bleibt der Bericht nützlich.

## 6. Was sonst in den Berichten steht

- **Freie Nulllinie** (`6-paarfluss-test.md`, Abschnitt 5): Das erlaubte Fenster schließt sich mit wachsendem n, und die richtige Wahl hängt vom Paar ab. Der Autor hält sie selbst nicht für einen Beweisweg. Ich auch nicht.
- **Gegenbeispielsuche** (PR 190): kein Gegenbeispiel. Sie liefert ein brauchbares Maß: Am Rand fehlt den knappsten Paaren weniger als ein Blatt bis zum Kippen (0,81 bei k = 7, fallend). Ein Beweis darf also kein ganzes Blatt verschenken.
- **M mit festem Abstand** (keine Idee dieser Runde, der Vollständigkeit halber): eine Ungleichung ohne k, bei der die gemessene Luft mit n nicht verschwindet (kleinster gefundener Überschuss 0,20, gebraucht > 0). Daraus folgt aber nur die Vermutung ab einem riesigen, unbezifferten k, nicht die ganze (behauptet).
  Zwei Beweisversuche sind gescheitert (`../versuche/m-stern.md`, `../versuche/m-allgemein.md`), eine neue Idee gibt es nicht. Darum steht es hier nicht als Weg.
- **J★, JQ, M★, X½:** offen, aber seit den letzten Versuchen gibt es keine neue Idee dazu.
- **Dot:** alle drei Ideen widerlegt. **Geminis Bericht** ist ungeprüft und nennt nach `../fremdberichte/README.md` keinen Satz, der sich direkt übertragen lässt. Ich habe ihn nicht ausgewertet.

## 7. Empfehlung

Nach der Vorgabe von Justus („Bleibt kein Weg übrig, pausiert das Projekt“) heißt das: **Pause.** Wieder anfangen lohnt sich mit einer neuen Idee, von innen oder außen. Vier Fragen sieben schnell aus, was hier immer wieder gescheitert ist:

1. **Wie viel Luft bleibt bei n = 384, gemessen an den Zahlen, die man wirklich abschätzt?** Fällt sie wie 1/n, braucht die Idee einen exakten Grund, warum sich die großen Teile aufheben.
2. **Was sagt sie bei n = 3k + 2?** Eine Induktion über Blätter kommt dort vorbei, und dort ist die Vermutung falsch.
3. **Hält sie an Hunderten Kopien eines kleinen Umbaus?** Daran fielen Dots dritte Idee und der Paarfluss.
4. **Was benutzt sie davon, dass S ein Baum ist?** Allgemeinere Klassen fielen erst bei zwölf Blöcken.

**Unsicher ist:** Mein Urteil betrifft die Ideen, so wie sie aufgeschrieben sind. Dass einer dieser Wege mit einem zusätzlichen Einfall trägt, ist nicht ausgeschlossen. Am ehesten sehe ich das bei C½, weil der Schluss auf die Vermutung so einfach ist. Es müsste ein exakter Grund dazukommen, warum
A und B₀ − B₂ für ähnliche Bäume bis auf 1/n gleich sind **und** auf welcher Seite der Rest liegt. Das Zweite ist die Vermutung selbst.

## 8. Wiederholen

```
cd ideenrunde/8-programme          # Python 3 mit numpy
python3 slack.py                   # Tabelle in Abschnitt 2, unter 1 s, mit Kontrolle am bekannten Nachbartausch
python3 far.py                     # stark verschiedene Bäume, wenige Sekunden
python3 cut.py                     # Tabelle in Abschnitt 3, etwa 100 s, Suche mit Zeitgrenze
```
Suche in Abschnitt 2: `../5-frei/anneal.cpp` mit `n<=24` statt `n<=18` in `main` übersetzen, Aufruf `anneal Blöcke k 100 1 3`. Zeitgrenze, also je nach Rechner andere Umfänge.
Ausgaben in `8-programme/ergebnisse/`. In `slack.py` wird die Zerlegung D(T,S) − D(T,S_i) = A + B₂ − B₀ in jedem Fall mitgeprüft.
