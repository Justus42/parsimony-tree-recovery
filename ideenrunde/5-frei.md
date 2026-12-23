# Ideenrunde, Thema 5: ganz frei

Stand 23.12.2026, Claude Opus 5.6, Runde 12, fünfter Auftrag. **Nichts ist bewiesen, höchster Status „vermutet“.** Nicht gegengelesen, kein Mathematiker hat geprüft.
Die ersten Ideen (`5-frei/ideen-vorab.md`) sind vor dem Lesen von `versuche/` geschrieben und committet. V1 und C kamen danach dazu.

| Idee | Ergebnis |
|---|---|
| **C½: Kirsche in S zusammensetzen, aber mit erlaubtem Verlust** | **offen, vermutet.** Größter Wert 1,13 bei erlaubten 2. Einziger Kandidat hier. Kein Beweisansatz |
| V1: zwei Blöcke in beiden Bäumen zugleich verschmelzen, ohne Verlust | **widerlegt durch Rechnung**, n = 24, k = 7 |
| V1 im Mittel über alle Blockpaare | **widerlegt durch Rechnung**, n = 12, k = 3 |
| V1 für jedes Blockpaar, mit Faktor ½ | **widerlegt durch Rechnung**, n = 30, k = 9 |
| F2: andere Basis, feste Vorzeichen | gefallen, n = 6 |
| F1, F3, F4, F5 (Aufsummieren und Nullstellen, Fourier, Stelle der Uneinigkeit, totale Positivität) | standen schon in `versuche/`: V und M, `verschobene-fassung`, `m-stern`, `methodentransfer`. Gestrichen |
| F6: Umfärbekette mit Drift | im Kern `kleine-k` und `methodentransfer`, nicht neu gerechnet. Gestrichen |

**Bezeichnungen.** t = l(x,T), s = l(x,S), D(T,S) = Σ_{t=k}(s − k), die Vermutung ist D > 0 für S ≠ T und n ≥ 3k + 3. *Block* = größter gemeinsamer Teilbaum von T und S.
*Ein Umhängen* heißt: Lässt man einen passenden Block weg, sind T und S gleich. Dafür ist die Vermutung im ganzen Bereich geprüft (Lean).

## 1. C½: Der halbe Vorsprung genügt

**Kernaussage.** {i,j} seien zwei Blöcke, die in T eine Kirsche bilden. S_i ist S, nachdem j neben i gehängt wurde, S_j umgekehrt.

> **C_c (vermutet für c = ½).** Ist n ≥ 3k + 3 und S nicht durch ein Umhängen aus T entstanden, dann gilt für jede solche Kirsche D(T,S) ≥ c · min( D(T,S_i), D(T,S_j) ).

> **Satz (behauptet, kurzer Handbeweis).** Gilt C_c mit irgendeinem c > 0 für mindestens eine Kirsche je Paar, dann gilt die ganze Vermutung.

*Beweis.* Induktion über die Zahl m der Blöcke, n und k bleiben fest. Für m ≤ 3 ist S = T. Entsteht S durch ein Umhängen, ist der Fall geprüft. Sonst ist S_i ≠ T, denn ohne j ist S_i gleich S und das ist nicht T ohne j. Ebenso S_j ≠ T.
In S_i und S_j ist {i,j} gemeinsam, beide haben also gegen T weniger Blöcke. Nach Annahme sind beide Vorsprünge > 0, also auch D(T,S). ∎

**Was daran neu ist.** Nur der Verlustfaktor. Mit c = 1 steht die Regel in `versuche/nachbarweg.md` (Punkt 1) und ist dort bei n = 12 gefallen, mit 100 gegen 98. Für die Induktion ist das aber gar kein Schaden: Man braucht nur, dass D(T,S) positiv bleibt, nicht dass es wächst.
Dasselbe gilt für J★: Auch [z^k](1+2z)^a(Δ − c(1+2z)Δ°) ≥ 0 mit festem c > 0 gibt durch Induktion Vorsprung ≥ 0. Der Satz der Lageanalyse, jeder verlorene feste Faktor sei ausgeschlossen, trifft auf solche Schritte nicht zu.

**Warum das ein Hindernis umgeht.** n und k bleiben fest, der Rand wird nie verlassen, ein Zusatz a ist unnötig. T bleibt gleich, S geht einfach ein. Statt 4 bis 5 % Luft gibt es rund 75 %.

**Was es nicht umgeht.** Exakt gilt für zwei einzelne Blätter (`formula.py`, 48 von 48 Fällen):

    D(T,S) − D(T,S_i) = A + B₂ − B₀

A zählt Merkmale der Stufe k mit x_i = x_j, bei denen j in S eine Änderung kostet. B₀ und B₂ zählen die mit x_i ≠ x_j, bei denen i und j in S zusammen 0 oder 2 Änderungen kosten. Nötig wäre also B₀ ≤ A + B₂ + (1 − c)·D(T,S_i).
B₀ und A sind einzeln von der Größe eines guten Teils von D. Man muss sie weiter gegeneinander aufrechnen, und die Induktion liefert für D(T,S_i) nur „positiv“, keine Größe. **Das alte Hindernis bleibt, es ist nur weniger knapp.**
Erlaubt man, dass c von n und k abhängt, ist C_c sogar gleichwertig zur Vermutung. Gehalt hat erst ein festes c.

**Test.** ρ = min(D(T,S_i), D(T,S_j)) / D(T,S), C½ verlangt ρ ≤ 2.

| Umfang | größtes ρ |
|---|---|
| alle Paare ohne die mit einem Umhängen, n = 9, k = 2 | 1,111 |
| ebenso n = 10, k = 2, 5 bis 9 Blöcke | 1,056 |
| ebenso n = 12, k = 3, 5 bis 8 Blöcke (11,1 Mio. Paare) | **1,129** |
| ebenso n = 15, k = 4, 5 und 6 Blöcke | 1,043 |
| gezielte Suche n = 12 (9, 10, 12 Blöcke), 15 (7 bis 11), 18 (8, 9) | 1,086, 1,088, 1,059 |
| gezielte Suche n = 21, 24, 33 mit 6 bis 7 Blöcken | 1,022, 1,031, 1,025 |
| lange Ketten mit bis zu 36 Blöcken, n = 15, 24, 33, 42 | 1,044, 1,022, 1,018, 1,008 |
| Grenzfall k → ∞ (Λ statt D, Gleitkomma): bis zu 12 Umbaustellen mit je 3 bis 6 Blöcken in verzweigten Bäumen, 1,7 Mio. Auswertungen, fünf Startwerte | 1,021 |
| *Gegenprobe außerhalb des Bereichs,* n = 14, k = 4, 7 Blöcke | 84 Paare mit D ≤ 0, dort fällt C |

Die Suche findet bei n = 12 den vollständig bestimmten Höchstwert 1,129 selbst. Im Grenzfall fanden drei von fünf Läufen denselben Höchstwert an kleinen Paaren, die anderen zwei lagen darunter, viele Umbaustellen machen es also nicht schlimmer.
In diesen Suchen sinkt ρ mit k. **Grenzen:** Ab n = 15 nur Suchen, bei n = 18 dünn. Im Grenzfall sind einzelne Umbaustellen höchstens sechs Blöcke groß. Große Umbauten in stark verzweigten Bäumen mit n > 18 sind nicht geprüft.

**Schnellster nächster Test.** Genau diese großen, verzweigten Umbauten. Wächst ρ dort über 2, ist C½ tot.

## 2. V1: zwei Blöcke in beiden Bäumen zugleich verschmelzen

**Kernaussage.** Nimm Block j in **beiden** Bäumen weg und setze ihn in beiden neben Block i. Für mindestens ein Paar (i, j) soll D dabei nicht wachsen.

**Warum es das Hindernis umgehen sollte.** n und k bleiben fest, die Blockzahl sinkt um 1, und bis sechs Blöcke ist die Vermutung geprüft. Für einzelne Blätter ist der neue Vorsprung D_k(T−j,S−j) + 2·D_{k−1}(T−i−j,S−i−j), enthält also nur kleinere Paare.

**Gegenbeispiel** (n = 24, k = 7, 16 Blöcke, Block 4 hat 9 Blätter, alle anderen eins):

    T = (((((((((((((0,(1,(3,2))),4),5),6),7),8),9),10),11),12),13),14),15)
    S = ((((((((((((4,5),6),7),8),9),10),11),12),13),14),15),(2,(3,(0,1))))

D = 283.714. Alle 240 Verschmelzungen geben mehr, die beste knapp (Faktor 1,00001). Zwei Verfahren stimmen überein: alle 2²⁴ Färbungen (`one.cpp`) und Nachrichten entlang der Kette (`chain.cpp`). T gewinnt hier, das ist **kein** Gegenbeispiel zur Vermutung.
*Grund:* Hängt ein Ast von einem Ende einer langen Kette ans andere, pendelt D mit der Kettenlänge leicht um seinen Endwert. Bis n = 12 sah die Regel sehr gut aus, größter Wert dort genau 1.

**Weitere Fassungen.** Im Mittel über alle (i, j) steigt D schon bei n = 12, k = 3 um 6 %. „**Jedes** Paar (i, j) mit Faktor ½“ fällt bei n = 30, k = 9 (Faktor 2,03) an zwei getrennten Nachbartauschen mit Zweierblöcken (`two_sites.cpp`).
„**Mindestens ein** Paar mit Faktor ½“ ist nicht gefallen und folgt aus C½, denn bei einer Kirsche von T ist das Verschmelzen in beiden Bäumen genau der Schritt von S zu S_i.

## 3. F2: andere Basis

**Kernaussage.** Mit z = v/(2(1−v)²) wird [z^k]Δ zu einer Summe über Koeffizienten q_j in v. Wechselten die q_j höchstens einmal das Vorzeichen, folgten alle k zugleich.
**Warum es helfen sollte.** Eine Vorzeichenregel statt einer Ungleichung je k, ohne Abschneiden.
**Gefallen.** Schon bei n = 6 ist das Muster für alle 208 Paare + − +, ebenso + − + 0 bei n = 7 und meist + − + − bei n = 8 (`basis.cpp`).

## 4. Einschätzung

C½ ist die einzige Idee, die ich dem Skeptiker weitergebe. Dafür spricht der große Abstand und die sehr einfache Rückführung. Dagegen spricht, dass kein Beweisweg da ist und dieselben zwei Zählgrößen verglichen werden müssen wie bisher.
Nützlicher als C½ selbst ist vielleicht die Beobachtung dahinter: **Induktionsschritte, die nur um wenige Prozent gefallen sind, waren zu streng gefragt.** In `versuche/` könnten weitere solche Regeln stehen, die mit Faktor ½ noch leben.
Auch „keine Idee trägt“ wäre mit diesem Stand vertretbar.

## 5. Wiederholen

```
cd ideenrunde/5-frei            # g++ mit OpenMP, Python 3
g++ -O3 -march=native -fopenmp -o /tmp/rulec rulec.cpp   && /tmp/rulec 8 12 3          # Blöcke n k, etwa 2 min
g++ -O3 -march=native -fopenmp -o /tmp/anneal anneal.cpp && /tmp/anneal 8 3 40 1 3     # Blöcke k Sekunden Startwert Ziel
g++ -O3 -march=native -o /tmp/chain chain.cpp            && /tmp/chain 7 7 13 ; /tmp/chain cherry 10 45 1
g++ -O3 -march=native -fopenmp -o /tmp/one one.cpp       # Aufruf für das Gegenbeispiel in ergebnisse.txt
g++ -O3 -march=native -fopenmp -o /tmp/limit limit.cpp   && /tmp/limit 1 1 check && /tmp/limit 75 2   # Grenzfall
python3 formula.py
```

Ausgaben in `5-frei/ergebnisse.txt`. Die Programme geben D/2 aus (erstes Blatt festgehalten). `pairs.h` (alle Färbungen) und `msg.h` (Nachrichten der Blöcke) stimmen in 1.626 Fällen überein (`crosscheck.cpp`), `formula.py` ist davon unabhängig geschrieben.
**KI-Nutzung:** Text, Beweis und Programme stammen von Claude Opus 5.6. **Quellen:** nur dieses Repo, keine Literatursuche.
