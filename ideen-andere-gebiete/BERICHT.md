# Ideen aus anderen Gebieten: Schwerpunkt und Gipfel, und was sie verbindet

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8 (freier Auftrag). **P⁺ und die Vermutung sind damit nicht bewiesen.** Nichts steht in Lean, kein Mathematiker hat geprüft.
Satz 1, Satz 2, das Lemma und die symmetrische Form von M hat eine frische Sitzung gegengelesen und nachgerechnet, sie halten (`../pruefungen/pr-138.md`). Ihre Berichtigungen sind eingearbeitet. **Nachtrag:** Der Weg über V ist inzwischen aufgegeben, Gründe in `../ordnungsprinzip/BERICHT.md`.
**Zweiter Nachtrag: V ist falsch.** Gegenbeispiel mit n = 20, auch mit Exponent 2n ab n = 28 (`../gegensuche-v-und-m/BERICHT.md`, vom Schriftführer mit eigenem Programm nachgezählt). Satz 1 bleibt für jedes einzelne Paar richtig, für das V und M gelten. **Die ganze Vermutung trägt er nicht mehr**, weil V nicht für alle Paare gilt. Alles Weitere zu V unten ist in diesem Licht zu lesen. Satz 2 und M sind davon nicht betroffen.
Frage: Welche Methode aus einem anderen Gebiet kann erklären, warum T für alle k ab n = 3k + 3 gewinnt?

## 0. Kurz

**Antwort.** Am besten passt ein Vergleich aus der Kombinatorik und Statistik: *Gipfel gegen Schwerpunkt* einer Verteilung. Die Vorsprünge r_0, r_1, r_2, … von T, aufsummiert bis j + 1 Änderungen, sind nichtnegative Zahlen, also bis auf einen Faktor eine Verteilung. Die Vermutung sagt, dass sie bis (n − 6)/3 streng wachsen. Die bekannte Ungleichung M ohne k sagt, dass ihr Schwerpunkt über (n − 8)/3 liegt. Es fehlt ein Satz, der vom Schwerpunkt auf den Gipfel schließt. Der klassische (Darroch, nur reelle Nullstellen) gilt hier nicht. Der neue Kandidat dafür heißt unten **V**.

| | Aussage | Status |
|---|---|---|
| Satz 1 | Gelten V und M für ein Paar, dann auch P⁺ und die Vermutung für dieses Paar, **für alle k**, ohne unbezifferte Schranke | behauptet, gegengelesen (kurzer Handbeweis). Trägt die ganze Vermutung nicht, weil V falsch ist |
| V | F_K/[w^K]u^{n−2} wächst nie mit K | **widerlegt** ab n = 20 (`../gegensuche-v-und-m/`). Bis n = 10 gilt es für alle Paare |
| M | 3R'(1) > (n − 8)R(1) für alle T ≠ S **außer (2,2,2,2)** | **vermutet**. Schon vorher im Repo war nur die Fassung mit „≥“, die strenge ist etwas stärker |
| Satz 2 | Mit m gemeinsamen Blöcken gewinnt T für alle k mit n ≥ 3k + 2m − 5 | behauptet, gegengelesen (Handbeweis, ohne Rechner) |
| (R) | (j+1)·r_{j+1} ≤ 2(n − 5 − j)·r_j | vermutet, kein Gegenbeispiel |
| Fünf weitere Ideen | Abschnitt 5 | widerlegt durch Rechnung |

**Was Satz 1 nicht leistet.** Er teilt das Problem in zwei Aussagen, die beide offen sind. Dass eine davon leichter ist als P⁺, ist nicht gezeigt.

**Bezeichnungen** wie in `../viele-tausche/BEWEIS.md`: t = l(x,T), s = l(x,S), W = s − t, Σ_x z^t W = Δ = 2z(1 − z)R, R = Σ r_j z^j, u² = 1 + 2z, z = wu³, F = R·u^{8−n} = Σ F_K w^K. ⪰ 0 heißt: alle Koeffizienten in w sind ≥ 0. P⁺ heißt: alle F_K > 0 (außer beim Paar (2,2,2,2)). Es ist r_j = ½·Σ_{x: t ≤ j+1} W ≥ 0, weil genau die Merkmale mit t ≤ j + 1 die kleinste Summe von t haben.

## 1. Vermutung = Gipfel, M = Schwerpunkt

[z^k]Δ = 2(r_{k−1} − r_{k−2}). Die Vermutung für ein Paar mit n Blättern heißt also

    r_0 < r_1 < … < r_J   mit J = ⌊(n − 6)/3⌋.

M heißt R'(1)/R(1) = Σ j·r_j / Σ r_j > (n − 8)/3. Beim Paar (2,2,2,2) mit n = 8 und R = 1 steht dort Gleichheit, M ist da also falsch, ebenso P⁺. Dieses Paar ist überall ausgenommen. Zwischen „Schwerpunkt über (n−8)/3“ und „Gipfel frühestens bei J“ liegt eine Lücke, die ohne weiteres Wissen über die Form nicht zu schließen ist. Selbst bei nur reellen Nullstellen reicht der Satz von Darroch nicht (`../versuche/rand-3k3.md`), und die Nullstellen sind schon ab n = 9 nicht alle reell (Abschnitt 5).

**Symmetrische Form von M.** Mit m = (s + t)/2 gilt für jedes Paar exakt

    3R'(1) − (n − 8)R(1) = ¾·( Σ_x m·W² − (2n−7)/6·Σ_x W² − ⅙·Σ_x W³ ).

*Beweis.* Einmal und zweimal Ableiten von Δ = 2z(1−z)R bei z = 1 gibt Σ tW = −2R(1) und Σ t(t−1)W = −4R'(1) − 4R(1). s und t haben dieselbe Verteilung. Aus Σ s² = Σ t² folgt Σ tW = −½ΣW², aus Σ s³ = Σ t³ folgt Σ t²W = −Σ tW² − ⅓ΣW³ = −Σ mW² + ⅙ΣW³. Einsetzen. ∎

Vertauscht man T und S, wechselt nur ΣW³ das Vorzeichen. M gilt also für (T,S) **und** (S,T) genau dann, wenn

    Σ_x (m − (2n−7)/6)·W²  >  ⅙·|Σ_x W³|.

Lesbar: Gewichtet man Merkmale danach, wie uneinig sich die Bäume sind (W²), dann liegt die mittlere Änderungszahl höchstens knapp 17/18 unter dem gewöhnlichen Mittel, mit einem Zuschlag für Schiefe. Die Seiten lassen sich nicht durch Σ|W|³ entkoppeln: Bei n = 10 ist das für 16 Paare falsch (Zählung in `../pruefungen/pr-138.md`; bei n = 8 nur für (2,2,2,2), bei n = 9 für keines), und für große, stark verschiedene Bäume wächst Σ|W|³/ΣW² vermutlich wie √n.

## 2. Das Ordnungsprinzip V

b_0 = 1, b_K = [w^K]u^{n−2} = (n−2)/K!·Π_{i=1}^{K−1}(3K + n − 2 − 2i) > 0 für K ≥ 1, und G_K = F_K/b_K.

> **V (war vermutet, ist widerlegt ab n = 20).** Für alle T ≠ S mit n ≥ 6 Blättern ist G_0 ≥ G_1 ≥ G_2 ≥ …

> **Satz 1.** Gelten V und M für ein Paar T ≠ S, dann gilt P⁺ für dieses Paar, und T gewinnt für alle k ≥ 1 mit n ≥ 3k + 3.

*Beweis.* Für K → ∞ strebt [w^{K−j}]u^{3j+8−n} / [w^K]u^{n−2} gegen (3j + 8 − n)·3^{5−n}/(n − 2) (aus der Produktformel oder daraus, dass u = √3 die nächste Verzweigungsstelle von w = (u²−1)/(2u³) ist). Also

    G_K → 3^{5−n}/(n−2) · Σ_j (3j + 8 − n)·r_j = 3^{5−n}/(n−2) · (3R'(1) − (n−8)R(1)) > 0   nach M.

Nach V fällt G_K gegen diesen Grenzwert, ist also immer größer oder gleich. Damit ist F_K = b_K·G_K > 0 für alle K. Der Rest ist Satz 1 in `../viele-tausche/BEWEIS.md` (behauptet, gegengelesen). ∎

**Alle Paare zusammen.** M wird für alle T ≠ S außer (2,2,2,2) verlangt. Bei diesem Paar ist n = 8, im Bereich n ≥ 3k + 3 liegt nur k = 1, und [z¹]Δ = 2 > 0. Mit M nur in der Fassung „≥“ gäbe V bloß F_K ≥ 0. T gewinnt dann für n > 3k + 3, am Rand n = 3k + 3 bleibt „mindestens gleich gut“.

**Unterschied zum Bekannten.** `../ohne-glattheit/BEWEIS.md` schließt aus M mit **festem** Abstand δ auf alle k ab einer riesigen, unbezifferten Schranke. Hier genügt M ohne festen Abstand, und es gibt keine Schranke für k. Der Preis ist V.

**Bemerkungen.**
1. *K = 0.* G_0 ≥ G_1 heißt r_1 ≤ 2(n − 5)r_0, das ist (R) für j = 0. Für Nachbarbäume mit Blöcken (1,1,1,n−3) gilt Gleichheit. Darum ist n − 2 der kleinste mögliche Exponent. Bei n − 3 gibt es Verletzungen.
2. *Größerer Exponent.* Satz 1 gilt wörtlich mit jedem festen Exponenten e ≥ n − 2 statt n − 2. Das ist die schwächere Forderung, denn das Verhältnis b_{K+1}/b_K wächst mit dem Exponenten (Lemma 2 in `../ordnungsprinzip/BERICHT.md`), solange F_K ≥ 0 ist. Bei negativem F_K dreht sich die Richtung um. Eine Fassung mit etwa 2n würde also genügen, ist aber ab n = 28 ebenfalls falsch. Umgekehrt folgt aus P⁺ und M, dass V für einen genügend großen, vom Paar abhängigen Exponenten gilt (Satz A dort).
3. *V ist nicht rein formal.* Für die abgeschnittene Binomialverteilung r_j = C(n−5, j)·2^j, j ≤ J, gilt (R) mit Gleichheit, V aber nur für J ≥ (n−6)/3 (exakt gerechnet für n = 9, 12, 15, 20, K < 80). Die Grenze ist genau die der Vermutung. Ausnahme ist n = 8: Dort gilt V auch für J = 0, das ist gerade R = 1 vom Paar (2,2,2,2).
4. *Schärfer geht es nicht beliebig.* „G ist vollständig monoton“ (alle höheren Differenzen haben wechselndes Vorzeichen, dann wäre G eine Momentenfolge) ist falsch, schon die zweite Differenz bei K = 0, etwa r = (1, 4) bei n = 7.

**Woher V kommen könnte.** t(x) ist die Wortlänge von x in der Gruppe F₂ⁿ/⟨1⟩, wenn die 2n − 3 Kanten von T die Erzeuger sind: Jedes Merkmal ist eine Summe von t Kantenaufteilungen. s ist subadditiv, s(x+y) ≤ s(x) + s(y). Damit sind Mittelwerte über die Stufe t = k etwas Ähnliches wie Mittelwerte über k-elementige Kantenmengen. Für solche Mittel gibt es in der Informationstheorie die Ungleichungen von Han und Shearer, und (R) hat genau diese Form: Der Zuwachs von Stufe zu Stufe ist nach oben durch den Zuwachs einer Binomialverteilung mit Verhältnis 2 begrenzt. Das erklärt die Richtung von V (Wachstum **höchstens** so groß wie …), beweist es aber nicht. Das nächste konkrete Teilziel wäre (R) für j = 0.

## 3. Rechnungen zu V

Alle Suchen sind Hinweise, keine Belege.

| Suche | Umfang | V verletzt | Positivkontrolle |
|---|---|---|---|
| Alle Paare, n = 6 bis 10, K ≤ 40, exakt | 10, 38, 397, 2.764, 70.686 verschiedene r | 0 | Exponent n − 3: 8, 4, 6, 8, 17 Verletzungen |
| Zufällige große Paare mit gemeinsamem Gerüst, n ≤ 70, K ≤ 60, exakt | 2.744 Paare | 0 | Exponent 4: 2.521 Verletzungen |
| Gezielte Suche (Simulated Annealing), Gleitkomma, K ≤ 48 und Grenzwert | n = 11: 8,4 Mio., n = 13: 3,3 Mio., n = 15: 0,85 Mio. Paare | 0, größter Wert genau 0 bei K = 0 | Exponent 8 bei n = 13: verletzt um 0,375 |

In denselben exakten Läufen: (R), P⁺ und Log-Konkavität von r (r_j² ≥ r_{j−1}r_{j+1}) ohne Verletzung, außer P⁺ beim bekannten Paar (2,2,2,2). *Grenze der Suche:* Die großen Paare sind zufällig und bestehen aus Nachbartauschen in einem gemeinsamen Gerüst. Stark verschiedene Bäume mit n > 15 sind kaum getestet (nur kurze, nicht abgelegte Läufe).

## 4. Wenige gemeinsame Blöcke, ohne Rechner

> **Satz 2.** T ≠ S seien aus denselben m gemeinsamen Blöcken zusammengesetzt (Größen beliebig). Dann ist F·u^{2m−8} ⪰ 0, und T gewinnt für alle k ≥ 1 mit **n ≥ 3k + 2m − 5**.

X_d und Y_d zählen die Färbungen eines Blocks mit d Blättern nach Änderungszahl, X_d mit Wurzelzustand 1, Y_d unentschieden: X_1 = X_2 = 1, X_{d+1} = X_d + 2zX_{d−1}, Y_1 = 0, Y_d = 2zX_{d−1}.

*Lemma.* Für X̂_d = u^{2−d}X_d gilt X̂_{d+1} = X̂_{d−1} + 2w·X̂_{d−2} für d ≥ 3, und X̂_1 = u, X̂_2 = 1, X̂_3 = u. Also ist X̂_d ⪰ 0, für d ≠ 2 mit lauter positiven Koeffizienten, und u^{−d}Y_d = 2w·X̂_{d−1} ⪰ 0 für d ≥ 2.
*Beweis.* Wegen z = wu³ ist X̂_{d+1} = u^{−1}X̂_d + 2wu·X̂_{d−1} und X̂_d = u^{−1}X̂_{d−1} + 2wu·X̂_{d−2}. Die zweite Gleichung mal u^{−1} ist u^{−2}X̂_{d−1} + 2wX̂_{d−2}. Aus u² = 1 + 2wu³ folgt u^{−2} = 1 − 2wu. Einsetzen gibt die Rekursion. X̂_3 = u^{−1}(1 + 2z) = u, X̂_4 = 1 + 2wu. u hat nur positive Koeffizienten, und X̂_{d+1} − X̂_{d−1} ⪰ 0. Für Y_d: u^{−d}·2wu³·X_{d−1} = 2w·u^{3−d}X_{d−1}. ∎

*Beweis von Satz 2.* Ein unentschiedener Block verhält sich wie ein gelöschter. Also ist R(T,S) = Σ_K Π_{i∈K} X_{d_i}·Π_{i∉K} Y_{d_i}·R_K(z), wobei K die Mengen entschiedener Blöcke durchläuft und R_K zum Paar der auf K eingeschränkten Baupläne gehört. Alle R_K haben Koeffizienten ≥ 0 (Bezeichnungen, oben). Der Beitrag von r·z^j aus R_K zu F·u^{E}, E ≥ 2m − 8, ist

    r·w^j · Π_{i∈K} X̂_{d_i} · Π_{i∉K} u^{−d_i}Y_{d_i} · u^{8 + E − 2|K| + 3j},

und der letzte Exponent ist ≥ 0, weil |K| ≤ m. Also F·u^E ⪰ 0. Nun ist [z^k]Δ = 2[w^{k−1}]F·u^{n−3k−3}, mit E = n − 3k − 3 ≥ 2m − 8.
*Echt positiv:* K = alle Blöcke, j = 0 hat r_0 > 0, denn die Baupläne sind verschieden. Der Beitrag enthält Π X̂_{d_i}·u^{8+E−2m}. Ist der Exponent > 0 oder ein d_i ≠ 2, sind alle Koeffizienten positiv. Sonst wäre n = 2m und E = 2m − 8, also 3k = n − 3 − E = 5, unmöglich. ∎

**Einordnung.** Für m = 4 ist das der ganze Bereich n ≥ 3k + 3 (bekannt, im Kern Vu-Le). Für m ≤ 9 gibt es im Repo mehr. Neu ist nur die einfache Schranke für jedes m: Sie braucht keinen Rechner. Besser als die geprüften allgemeinen Schranken ist sie, solange 2m − 5 unter dem Überschuss der besten dieser Schranken über 3k liegt: 1,25k + 12 für k ≤ 236, ab k = 237 der kleinste Wert aus 0,75k + 130, k/2 + 200 und k/4 + 520. Gesucht nach „2m − 5“ im Repo: kein Treffer. Mit `check.py` an 150 Zufallspaaren exakt gegengerechnet. Sie wächst mit m und kann allein nie den ganzen Bereich geben.

## 5. Was gefallen ist

Alles exakt nachrechenbar mit `check.py` und `cluster_cone.py`, kurz auch in `../versuche/ideen-andere-gebiete.md`.

1. **Nur reelle Nullstellen (Darroch, Newton).** Stimmt für n = 6, 7, 8. Falsch ab n = 9 für 78 von 2.764 verschiedenen R, etwa R = 5 + 23z + 27z². Das ist kleiner als das bisher im Repo genannte Beispiel.
2. **Regression zum Mittel (Jensen).** Wäre der mittlere Vorsprung E[s − t | t = k] konkav in k, folgte die Vermutung sofort: Er ist 0 bei k = 0 und im Mittel 0. Falsch bei n = 9, R = 1 + 6z + 4z², Werte 0, 1/15, 5/72, −1/60, −1/12. Auch „fällt ab k = 1“ ist falsch.
3. **Vergleich mit festen Potenzen von u.** F_K/[w^K]u^e steigt erst und fällt dann: für e = 1 falsch bei n = 10, für e = 4 falsch bei n = 12. Übrig blieb e = n − 2, das ist V.
4. **M blattweise.** M lässt sich als Summe über die Blätter schreiben. Jeder Summand einzeln, auch mit einer beliebigen Korrektur φ(T) − φ(S), bräuchte die Konstante 3295/2944 ≈ 1,119 statt 17/18 (Zweierkreis mit sieben übrigen Blättern).
5. **Summe von Vierer-Produkten.** F als nichtnegative Kombination von Produkten über vier (oder mehr, mit passendem Faktor) Gruppen von Blöcken, gleichzeitig für alle Blockgrößen. Das wäre ein Beweis von P⁺ durch Hinsehen. Bei fünf Blöcken geht es im gerechneten Beispiel, bei sechs nicht mehr: `cluster_cone.py` gibt ein ganzzahliges Zertifikat für ein Raupenpaar.

## 6. Empfehlung

- V nicht weiter verfolgen: V ist falsch (`../gegensuche-v-und-m/BERICHT.md`). Schon vorher war klar: V enthält M fast ganz, und die abgeschwächte Fassung ist bei gegebenem M gleichwertig zu P⁺ (`../ordnungsprinzip/BERICHT.md`).
- M bleibt der Kern. Die symmetrische Form in Abschnitt 1 ist die handlichste, die ich gefunden habe, einen Beweis habe ich nicht.

**Quellen.** X_d, Y_d: Vu-Le (`vltanh/phylogenetics-open-questions`), wie in `../viele-tausche/`. P⁺, F, w: `../viele-tausche/BEWEIS.md`. Darroch, Han und Shearer aus dem Gedächtnis genannt und hier nirgends im Beweis benutzt. Ob V, (R) oder Satz 2 anderswo stehen, wurde nicht gesucht.

## 7. Nachrechnen

```
python3 check.py                       # etwa 2 s, Standardbibliothek
python3 cluster_cone.py                # etwa 1 s, numpy und scipy
g++ -O3 -march=native -std=c++17 -o enumerate enumerate.cpp && ./enumerate 9 > R9.txt    # n = 10 dauert deutlich länger
python3 small_pairs.py 9 R9.txt        # n ≤ 9 braucht sympy
python3 large_pairs.py 1 45            # Startwert, Sekunden
g++ -O3 -march=native -std=c++17 -o search search.cpp && ./search 11 9 1 50 5
```

Ausgaben in `ergebnisse/`. Die Zahlen aus `search.cpp` und `large_pairs.py` hängen von der Rechenzeit ab.
