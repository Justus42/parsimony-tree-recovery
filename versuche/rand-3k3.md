# Der Rand n = 3k + 3 über die Form von H

Stand 22.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **Die Vermutung ist damit nicht bewiesen, und es gibt keinen neuen bewiesenen Teilfall.** Hier steht, was gefallen ist, was hält und welche Abschätzung fehlt.
Bezeichnungen: Lemma H aus `sieben-bloecke/BEWEIS.md`, Abschnitt 4: Σ_x z^t(s − t) = (1 − z)·H(z), Koeffizienten h_j ≥ 0. W = s − t, E = Mittel über alle Merkmale, *Block* = gemeinsamer Teilbaum. Vermutung M aus `lemma-h-verschaerfungen.md`.
Programme in `lemma-h/`: `check_edge.py` rechnet exakt, `search_edge.py` sucht in Fließkomma. Ausgaben in `lemma-h/ergebnisse/`.

## Gefallen

1. **„H hat nur reelle Nullstellen.“** Falsch bei 6 Blöcken, T = (((((0,2),3),4),5),1), S = ((3,5),(0,(4,(2,1)))), Größen (3,4,2,3,3,2), n = 17: H = 8z + 136z² + 888z³ + 2736z⁴ + 3968z⁵ + 2304z⁶ + 256z⁷ hat außer 0 nur 4 reelle Nullstellen statt 6 (exakt mit Sturmketten).
2. **Die Ungleichungen von Newton**, eine schwächere Folge davon. Falsch bei n = 10 mit H = 12z + 50z² + 72z³.
3. **Der Satz von Darroch hätte auch sonst nicht gereicht.** Er legt den größten Koeffizienten nur auf weniger als 1 vom Schwerpunkt fest. Am Rand ist (n − 5)/3 = k − 2/3, und mehr als etwa k − 4/9 gibt der Schwerpunkt nicht immer her (siehe M\*). Gebraucht wird Lage ≥ k, erlaubt wäre dann auch k − 1.
4. **Kirschen-Schritt für M.** Idee: n und k bleiben fest. Nimm eine Kirsche {i, j} von T, die S nicht hat, hänge in S einmal j neben i und einmal i neben j. Wird M dabei im Mittel knapper, folgt M durch Induktion über die Blockzahl.
   - Für *jede* Kirsche: fällt schon bei 5 Blöcken.
   - Für die *beste* Kirsche, Mittel beider Züge: hielt in allen Mustern bis 7 Blöcke, die gerechnet wurden, der kleinste Gewinn fiel aber mit der Blockzahl (0,028, 0,021, 0,004 bei 5, 6, 7). Bei **8 Blöcken** fällt es.
   - Für die beste Kirsche und den *besseren* Zug: fällt ebenfalls bei 8 Blöcken.
   - Beide Beispiele fallen auch direkt am Rand n = 3k + 3, exakt gezählt für k = 5, 8, 12, 20, 40. Der Verlust wird relativ kleiner, bleibt aber (0,8 bis 0,9 Prozent bei k = 40). Es ist also kein Effekt kleiner n.

   Punkt 1 und 2 in `nachbarweg.md` hatten das nur für einzelne kleine (n, k) gezeigt.

## Hält bisher (nur gerechnet)

- **M ist linear in s.** *M gilt für (T, S) genau dann, wenn E[(t − s)·t·(3t − 2n + 7)] ≥ 0.* Beweis: Zweimal Ableiten von Σ z^t(s − t) = (1 − z)H bei z = 1 gibt Σ t(t−1)(t − s) = 2H'(1), einmal Ableiten Σ t(t − s) = H(1). Einsetzen in H'(1) ≥ H(1)(n − 5)/3 ist die Behauptung. ∎
  M sagt also: Unter allen Bäumen S mit denselben Blättern macht S = T die Summe Σ_x s(x)·q(t(x)) am größten, mit q(t) = t(3t − 2n + 7). Das ist die Vermutung mit einem quadratischen Gewicht statt „t = k“.
- **M\*, schärfer und für jedes n genau.** **Nachtrag 23.12.2026: falsch, widerlegt durch Rechnung bei n = 16 (`m-stern.md`, Abschnitt 1).** *Der kleinste Wert von H'(1)/H(1) − (n − 5)/3 über alle Paare mit n ≥ 8 Blättern wird von Nachbarbäumen mit Größen (2, 2, 2, n − 6) angenommen.* Er ist 0 bei n = 8, 1/3 bei 9, 2/15 bei 10, 3/11 bei 11, 4/21 bei 12 und geht gegen 2/9.
  Exakt bestätigt für alle Paare ohne gemeinsame Kirsche auf 5 Blöcken (Größen 1 bis 6) und 6 Blöcken (Größen 1 bis 3). Gezielte Suche mit einem unendlich großen Block: 0,2328 (7 Blöcke), 0,2262 (8), 0,2235 (9), immer über 2/9. Mehr Blöcke bringen also zwei fast unabhängige Nachbarschritte, aber nichts Knapperes.
- **H ist log-konkav,** h_j² ≥ h_{j−1}h_{j+1}. Kleinster gefundener Quotient 1,28 bei 5 bis 7 Blöcken und höchstens 44 Blättern. Gilt das, dann genügt für jedes n das größte erlaubte k: Wächst H von k − 1 nach k, wächst es auch vorher.
- **„Irgendein Umhängen macht M knapper“** (Behauptung D auf der Ebene von M). Kein Gegenbeispiel, kleinster gefundener Gewinn 0,027, 0,015, 0,019 bei 6, 7, 8 Blöcken. Bei 8 Blöcken ist die Suche dünn. Eine Regel, welches Umhängen man nimmt, fehlt weiter.

## Plan für große k, mit der Lücke

**Nachtrag 23.12.2026:** M\* und der Grenzwert 2/9 gelten nicht (`m-stern.md`). Wo der Plan sie benutzt, braucht man stattdessen irgendeine feste positive Schranke für H'(1)/H(1) − (n − 5)/3. Vorgeschlagen ist 2/15 ab n = 9, nur vermutet.

Skizze, nichts davon ist geprüft. Ziel: Aus M\* folgt die Vermutung für alle k ab einer Schranke K, gleichmäßig für alle Baumpaare.

1. Nahe am Rand liegt der Sattelpunkt bei z = 1. H(e^{iθ})/H(1) sieht dort aus wie bei einer Glockenkurve mit bekannter Breite und Schiefe. Die Breite und die Schiefe kommen von Σ z^t allein und sind für alle Bäume gleich. Von S und T hängt in der nötigen Genauigkeit nur der Schwerpunkt ab.
2. Der größte Koeffizient liegt dann bei Schwerpunkt + Konstante + kleiner Fehler, und das Vorzeichen von h_k − h_{k−1} am Rand ist das Vorzeichen in M. Der Abstand 2/9 aus M\* fängt den Fehler auf.
3. **Fehlende Abschätzung.** Der Fehler muss gleichmäßig klein sein, auch wenn S und T fast gleich oder ganz verschieden sind. Dafür würde genügen: Es gibt Konstanten A und r = n^{−1/5}, so dass für alle komplexen z mit |z − 1| = r

       |Σ_x z^t (t − s) / Σ_x z^t|  ≤  A·r·E[W²].

   Für reelle z nahe 1 ist die linke Seite harmlos. Für komplexe z löschen sich die Gewichte z^t gegenseitig aus, und eine einfache Betragsabschätzung verliert einen Faktor, der exponentiell in n·r² ist. Eine Zerlegung nach Blattmengen (Fourier) hilft, solange s und t dieselben Blätter nahe beieinander haben. Für beliebige S habe ich keine Schranke. Dazu kommt eine Schranke für |H(e^{iθ})| bei großem θ.
4. Auch M\* selbst ist offen.

Es fehlen also zwei Dinge, die nichts miteinander zu tun haben: eine Ungleichung ohne k (M\*) und eine gleichmäßige Grenzwertaussage (Punkt 3). Beide zusammen gäben die Vermutung nur für große k. Dazwischen und für kleine k bliebe Rechnung.

## Wiederholen

```
cd lemma-h
python3 check_edge.py                 # Gegenbeispiele exakt, etwa 1 s
python3 check_edge.py table           # M* für 5 und 6 Blöcke, etwa 3 s
python3 search_edge.py mean 8 25      # Suche: Art, Blöcke, Sekunden; Arten stehen im Programm
```
