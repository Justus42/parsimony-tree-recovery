# P⁺ in Ordnung 1, für alle Bäume und alle n

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. **Behauptet, gegengelesen, nicht in Lean.** Eine frische KI-Sitzung hat die Beweise nachvollzogen und nachgerechnet, sie halten (`../pruefungen/pr-130.md`). Vier dort verlangte Klarstellungen sind eingearbeitet. Kein Mathematiker hat geprüft.
Auftrag: Ordnung 1 von J∃ oder J_Σ für alle n (`../gemeinsame-kirsche/BERICHT.md`, dazu der Bericht des Gegenspielers in Pull Request 127, `kirsche-gegensuche/BERICHT.md`).

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| **Satz 1** | Für alle Paare T ≠ S mit n ≥ 9 Blättern ist der Koeffizient F_1 von w in F(T,S) positiv. Das ist P⁺ in Ordnung 1 | behauptet, gegengelesen (Handbeweis, Abschnitte 2 bis 5) |
| Folgerung | Der gemeinsame Kirschenschritt wird nur noch in den Ordnungen **ab 2** gebraucht | behauptet, gegengelesen (Abschnitt 6), gestützt auf die Rechnung bis acht Blöcke in `../viele-tausche/` |
| Ordnung 1 von J∃ und J_Σ selbst | dass der Vorsprung beim Entfernen einer Kirsche nicht wächst | **nicht bewiesen**, für P⁺ aber nicht mehr nötig |
| „Ab Ordnung 2 gilt der Schritt für jede Kirsche“ | wäre die bequemste Fortsetzung | **falsch**: n = 50, Ordnung 3, Zuwachs −2723/2 (exakt gerechnet) |
| Überträgt sich der Beweis auf höhere Ordnungen? | **nicht unmittelbar**, Gründe in Abschnitt 7 | Einschätzung |

Für die ganze Vermutung ist damit **kein neues Paar (k, n)** gewonnen. Satz 1 nimmt dem Weg über J∃ die Stelle ab, die nach der Gegensuche die knappste war.

**Der Gedanke.** Statt eine Kirsche zu entfernen, färbt man einzelne Blätter um. Jede Kante e von T, die S nicht hat, kostet in F_1 das (n − 9)-Fache ihres Überschusses. Färbt man auf einer Seite von e ein Blatt um, entsteht ein Merkmal mit zwei Änderungen in T, und davon gibt es fast n Stück. Verloren geht nur etwas bei Blättern, deren Umfärben S nicht verlängert, und deren gewichtete Anzahl ist höchstens 4·l(e,S). Weil 9 mehr ist als 4 plus alle Nebenkosten, geht die Rechnung für jede Kante einzeln auf.

## 1. Bezeichnungen und Formel

T ≠ S sind binäre Bäume ohne Wurzel auf denselben n ≥ 5 Blättern. Ein *Merkmal* x ist hier eine Aufteilung der Blätter in zwei Farbklassen, die Farben sind vertauschbar. t(x) = l(x,T), s(x) = l(x,S). Eine Kante von T ist zugleich ein Merkmal, E(T) ist die Menge dieser 2n − 3 Merkmale. x △ y ist die Summe modulo 2 (und modulo Farbtausch). Für ein Blatt y steht y auch für seine Blattkante {y}|Rest, also ist x △ y das Merkmal x mit umgefärbtem Blatt y.

Für e ∈ E(T) sei λ(e) = s(e) − 1 ≥ 0. Es ist λ(e) = 0 genau dann, wenn e auch Kante von S ist. E_d = {e ∈ E(T) : λ(e) ≥ 1}, r = |E_d| ≥ 1. Kanten in E_d sind innere Kanten. Beide Bäume haben n − 3 innere Kanten, also hat auch S genau r Kanten, die T nicht hat.

**Formel.**

    F_1(T,S) = Σ_{t(x)=2} (s(x) − 2) − (n − 9)·Σ_{e∈E(T)} λ(e).                    (1)

*Beweis.* Über Merkmale summiert (jedes zählt für zwei Färbungen) ist Σ_x z^{t(x)}(s(x) − t(x)) = z(1 − z)R(z). Mit D_k = Σ_{t(x)=k}(s(x) − k) ist also R = D_1 + (D_1 + D_2)z + … . Wegen z = wu³ und u = 1 + w + … ist F = R·u^{8−n} = D_1 + (D_1 + D_2 + (8 − n)D_1)·w + … . ∎

**Merkmale mit t = 2.** Zwei Kanten heißen *benachbart*, wenn sie eine Ecke gemeinsam haben.

(2a) Es gilt t(x) = 2 genau für x = e △ f mit zwei verschiedenen, nicht benachbarten Kanten e, f von T.
(2b) Ein solches x hat höchstens zwei Darstellungen dieser Art. Hat es zwei, dann gibt es eine innere Kante h mit Nachbarkanten a, b am einen und c, d am anderen Ende, und die Darstellungen sind a △ c = b △ d.

*Beweis.* Die Summe der drei Kanten an einer inneren Ecke ist 0. Diese n − 2 Relationen sind unabhängig, denn jede nichtleere Menge innerer Ecken hat Randkanten (Zählung unten). Weil die 2n − 3 Kanten den ganzen Raum der Merkmale (Dimension n − 1) erzeugen, sind das alle Relationen. Eine verschwindende Summe von Kanten ist also der Rand einer Menge W innerer Ecken: die Kanten mit genau einem Ende in W. Ein Zusammenhangsstück mit k Ecken hat k + 2 Randkanten, und keine Kante liegt im Rand zweier Stücke. Drei Kanten sind nur Rand einer einzelnen Ecke, also ist e △ f genau dann eine Kante, wenn e und f benachbart sind. t(x) ≤ 2 heißt: x ist Summe von höchstens zwei Kanten. Das gibt (2a). Zwei Darstellungen e △ f = e' △ f' haben vier verschiedene Kanten, die Rand sind. Dann ist W ein Paar benachbarter Ecken, verbunden durch h, und die vier Kanten sind a, b, c, d. Nicht benachbart sind nur Paare mit einer Kante von jedem Ende. Eine dritte Darstellung gibt es nicht: a und c legen h fest und damit auch b und d. ∎

## 2. Zwei Lemmata über das Umfärben

Sei x ein Merkmal mit l = l(x,S) ≥ 1. Für ein Blatt y sei die *Einbuße*

    pen(y) = 1 − (l(x △ y, S) − l(x,S)) ∈ {0, 1, 2}.

> **Lemma 1.** Die Einbußen aller Blätter **einer** Farbe haben zusammen höchstens die Summe 2l.
> **Lemma 2.** Hat ein Blatt einer Farbe Einbuße 0, dann ist die Summe für diese Farbe höchstens 2l − 1.

*Beweis.* Farben 0 und 1, gezählt werden die Blätter der Farbe 0. Fitchs Regel: Zwei Mengen A, B ⊆ {0,1} geben A∗B = A∩B, falls das nicht leer ist, sonst A∪B mit einer Änderung mehr. Ein Teilbaum U an einer Kante schickt eine Menge a(U) nach außen und enthält c(U) Änderungen. Von außen kommt eine Menge o herein. Ein Blatt y der Farbe 0 hat Einbuße 0, 1, 2, je nachdem, ob die Menge des restlichen Baums {0}, {0,1}, {1} ist. (Zählt der Rest c, dann ist l(x) = c oder c + 1, je nachdem, ob 0 in der Menge liegt, und nach dem Umfärben ebenso mit 1.)

Sei N(U,o) die Summe der Einbußen der 0-Blätter in U, wenn o hereinkommt. **Behauptung:** N(U,o) ≤ 2c(U) + φ(a(U), o) mit

| φ(a,o) | o = {0} | o = {0,1} | o = {1} |
|---|---|---|---|
| a = {0} | 0 | 1 | 2 |
| a = {0,1} | −1 | 0 | 0 |
| a = {1} | 0 | 0 | 0 |

Für Blätter stimmt das. Sei U aus U_1, U_2 zusammengesetzt. In U_1 kommt o∗a(U_2) herein, in U_2 kommt o∗a(U_1) herein. Zu prüfen ist jeweils φ(a_1, o∗a_2) + φ(a_2, o∗a_1) ≤ φ(a,o), bei a_1 = {0}, a_2 = {1} mit +2 rechts:

| a_1, a_2 → a | o = {0} | o = {0,1} | o = {1} |
|---|---|---|---|
| {0},{0} → {0} | 0+0 ≤ 0 | 0+0 ≤ 1 | 1+1 ≤ 2 |
| {0},{0,1} → {0} | 0−1 ≤ 0 | 1−1 ≤ 1 | 2+0 ≤ 2 |
| {0},{1} → {0,1} | 1+0 ≤ 2−1 | 2+0 ≤ 2+0 | 2+0 ≤ 2+0 |
| {0,1},{0,1} → {0,1} | −1−1 ≤ −1 | 0+0 ≤ 0 | 0+0 ≤ 0 |
| {1},{1} → {1} | 0+0 ≤ 0 | 0+0 ≤ 0 | 0+0 ≤ 0 |
| {1},{0,1} → {1} | 0+0 ≤ 0 | 0+0 ≤ 0 | 0+0 ≤ 0 |

*Lemma 1.* Sei y ein 0-Blatt und U der Rest von S. In U kommt {0} herein. Die Summe ist pen(y) + N(U,{0}). Ist a(U) = {0}, dann ist l = c(U) und die Summe ≤ 0 + 2l. Ist a(U) = {0,1}, dann ist l = c(U) und die Summe ≤ 1 + 2l − 1. Ist a(U) = {1}, dann ist l = c(U) + 1 und die Summe ≤ 2 + 2(l − 1).

*Lemma 2.* Ist pen(y) = 0, dann ist a(U) = {0} und c(U) = l ≥ 1. Es genügt: Für a(U) = {0} und c(U) ≥ 1 ist N(U,{0}) ≤ 2c(U) − 1. Zeile 2 der Tabelle gibt bei o = {0} schon −1. In Zeile 1 kommt in beide Teile {0} herein, ein Teil hat c ≥ 1, und Induktion liefert dort die −1. ∎

(Dass höchstens etwa 4l Blätter beim Umfärben nicht verlängern, ist im Repo als Umfärbungslemma bekannt, `../schranke-5k/`. Neu ist hier die Aufteilung nach Farben und Lemma 2.)

## 3. Abschätzung durch die Kanten in E_d

Sei Y die Menge der Merkmale e △ y mit e ∈ E_d und einem Blatt y, dessen Blattkante nicht zu e benachbart ist. Nach (2a) ist t = 2 auf Y. Merkmale mit t = 2 außerhalb von Y tragen in (1) mindestens −1 bei, und negativ nur, wenn s(x) = 1 ist, also x eine Kante von S ist, die T nicht hat. Das sind höchstens r Stück:

    F_1 ≥ Σ_{x∈Y}(s(x) − 2) − r − (n − 9)·Σ_{e∈E_d} λ(e).                          (3)

**Doppelte.** Ein x ∈ Y kann aus höchstens zwei Paaren (e,y), (e',y') entstehen, und dann ist e ≠ e'. Summiert man über Paare statt über Merkmale, zählt man für jedes solche *geteilte* x den Wert s(x) − 2 einmal zu viel. Ist er positiv, soll jede der beiden Kanten die Hälfte zahlen. Wegen s(x) ≤ s(e) + 1 zahlt e dafür höchstens λ(e)/2.

**Summe für eine Kante.** Sei e ∈ E_d, λ = λ(e), pen die Einbuße für x = e, M(e) = Σ_y pen(y) über alle Blätter. Dann ist s(e △ y) − 2 = λ − pen(y). Ist die Blattkante y zu e benachbart, dann ist e △ y die dritte Kante an der gemeinsamen Ecke und λ − pen(y) = λ(e △ y) − 1. Also

    Σ_{y nicht benachbart}(s(e △ y) − 2) = nλ − M(e) + Σ_{y benachbart}(1 − λ(e △ y)).

Summiert man die Terme λ(e △ y) über alle e ∈ E_d, dann läuft die Summe über geordnete Paare (e,g) aus E_d, die sich an einer Ecke mit einer Blattkante treffen. Man darf e und g vertauschen, also zahlt jede Kante e ihr eigenes λ(e) für jeden solchen Partner g. Zusammen:

    F_1 ≥ Σ_{e∈E_d} Q(e) − r,    Q(e) = 9λ(e) − M(e) − K_1 − K_2,                  (4)

wobei K_i zum i-ten Ende von e gehört:

    K = −(Zahl der Blattkanten am Ende)
        + λ(e)·(Zahl der Blattkanten y am Ende mit e △ y ∈ E_d)
        + ½·Σ (s(x) − 2)⁺ über die geteilten x = e △ c, deren Blatt c auf dieser Seite von e liegt.

> **Lemma 3.** Q(e) ≥ 1 für alle e ∈ E_d, und Q(e) ≥ 2λ(e) − 2, falls λ(e) ≥ 2.

Mit (4) folgt F_1 ≥ r − r = 0.

## 4. Beweis von Lemma 3

**Die Enden.** Nach (2b) gehört zu einem geteilten x = e △ c = b △ d eine innere Kante h am Ende von e, b ist die dritte Kante dort, c und d hängen am anderen Ende von h. Nach Definition von Y ist c ein Blatt, und eine der Kanten b, d ist ein Blatt, die andere liegt in E_d.

| Am Ende von e hängen | geteilte x | K für λ ≥ 2 | K für λ = 1 |
|---|---|---|---|
| zwei Blätter | keine, denn h ist eine innere Kante | −2 | −2 |
| ein Blatt b, eine innere Kante h | höchstens eins: d ∈ E_d | ≤ −1 + λ + λ/2 | ≤ ½, und ≤ −½, falls h ∉ E_d |
| zwei innere Kanten h, b | je zwei, wenn h Kirsche und b ∈ E_d ist, und ebenso mit vertauschten Rollen | ≤ λ | ≤ 1 bei einer Rolle, ≤ 2 bei beiden |

Zur letzten Zeile: Ist nur eine Rolle möglich, sind es zwei geteilte x zu je höchstens λ/2. Sind beide möglich, sind h und b Kirschen in E_d. Eine Kirsche hat s ≤ 2, also ist s(x) − 2 ≤ λ(b) = 1 und jedes der vier x kostet höchstens ½, zusammen 2.

**Fall λ ≥ 2.** An jedem Ende ist K ≤ (3/2)λ − 1. Nach Lemma 1, für beide Farben, ist M(e) ≤ 4(λ + 1). Also Q(e) ≥ 9λ − 4λ − 4 − 3λ + 2 = 2λ − 2 ≥ 2.

**Fall λ = 1.** Hier ist s(e) = 2. Die Blätter auf einer Seite von e haben alle dieselbe Farbe. Sei M_i die Summe ihrer Einbußen. **Behauptung: M_i + K_i ≤ 4 an jedem Ende.** Nach Lemma 1 ist M_i ≤ 4, das genügt für K_i ≤ 0. Ist K_i > 0, dann gibt es ein geteiltes x = e △ c mit s(x) = 3. Dann hat c Einbuße 0, und Lemma 2 gibt M_i ≤ 3. Das genügt für K_i ≤ 1. Es bleibt der Fall, dass beide Kanten am Ende Kirschen in E_d sind. Dann hat die Seite genau vier Blätter. Haben j ≥ 1 davon s(e △ c) = 3, dann ist K_i = j/2 und M_i ≤ min(3, 2(4 − j)), zusammen höchstens 3½, 4, 3½, 2 für j = 1, 2, 3, 4.
Also ist Q(e) = 9 − (M_1 + K_1) − (M_2 + K_2) ≥ 1. ∎

## 5. F_1 ist nicht 0

Sei n ≥ 9 und angenommen F_1 = 0. Dann ist Q(e) = 1 für jedes e ∈ E_d, also λ(e) = 1 und **M_i + K_i = 4 an beiden Enden**. Das lässt nur wenige Arten von Enden zu:

- Zwei Blätter: M + K ≤ 4 − 2. Unmöglich. *Also ist keine Kante in E_d eine Kirsche*, und jede Kirsche von T ist auch Kirsche von S.
- Ein Blatt und h: K = ½ erzwingt M ≤ 3, und h ∉ E_d gibt K ≤ −½. Beides reicht nicht. Also **(A)** K = 0, M = 4, h ∈ E_d.
- Zwei innere Kanten: Dass beide Kirschen in E_d sind, ist nach dem ersten Punkt ausgeschlossen. K = ½ erzwingt M ≤ 3 und reicht nicht. Also **(B)** K = 1, M = 3, eine Kante am Ende ist eine Kirsche, die andere liegt in E_d, und beide geteilten x haben s(x) = 3. Oder **(C)** K = 0, M = 4.

In (A) und (C) ist M = 4 = 2l, also hat nach Lemma 2 jedes Blatt dieser Seite Einbuße ≥ 1, und die Seite hat höchstens vier Blätter. Wegen n ≥ 9 hat deshalb **jedes e ∈ E_d mindestens ein Ende der Art (B)**.

Wähle e ∈ E_d und eine Seite A von e so, dass |A| möglichst klein ist. In (A) und (B) liegt am Ende eine Kante aus E_d, die eine kleinere Seite hat. Also ist das Ende von A von der Art (C), A hat höchstens vier Blätter und besteht aus zwei Kirschen {a,a'} und {b,b'}. Das andere Ende von e ist von der Art (B): Dort hängen eine Kirsche h = {c,c'} und eine Kante g ∈ E_d, und e △ c = g △ c', e △ c' = g △ c haben beide s = 3.

Betrachte jetzt g und seine Seite {a,a',b,b',c,c'}. An diesem Ende von g hängen die Kirsche h und e ∈ E_d, mit denselben zwei geteilten Merkmalen. Also ist dort K = 1 und deshalb M = 3. Die drei Kirschen von T sind aber auch Kirschen von S, und auf dieser Seite haben alle Blätter dieselbe Farbe. Zwei Blätter einer Kirsche von S mit gleicher Farbe haben gleiche Einbuße. Also ist M gerade. Widerspruch. ∎ (Satz 1)

Für 5 ≤ n ≤ 8 gibt der Beweis F_1 ≥ 0. Für das ausgenommene Paar (2,2,2,2) aus acht Blättern ist F_1 = 0, die Konstante 9 lässt also keinen Spielraum.

## 6. Was das für den Kirschenschritt heißt

> **Satz 2 (behauptet, gegengelesen).** P⁺ für alle Paare T ≠ S außer (2,2,2,2) und damit die ganze Vermutung folgen schon aus: Für jedes Paar mit mindestens neun gemeinsamen Blöcken und **jede Ordnung j ≥ 2** gibt es eine passende Kirsche {i,j'} von T, für die der Koeffizient von w^j in F(T,S) − F(T−ij', S−ij') nicht negativ ist. Die Kirsche darf von der Ordnung abhängen.

*Beweis.* Die Induktion aus Satz 1 in `../gemeinsame-kirsche/BERICHT.md` läuft für jede Ordnung getrennt. Ordnung 0 ist Σλ(e) > 0, Ordnung 1 ist Satz 1 oben. Paare mit höchstens acht Blöcken sind wie dort durch `../viele-tausche/` erledigt (behauptet, gegengelesen). ∎

Alle bekannten Gegenbeispiele zu „jede Kirsche“ waren in Ordnung 1 negativ. Naheliegend wäre also, ab Ordnung 2 den Schritt für **jede** Kirsche zu vermuten. **Das ist falsch.** Nimmt man das Paar mit 26 Blättern aus der Gegensuche und verlängert die gemeinsame Kette, dann gilt für die Kirsche {0,24} (`higher_orders.py`, exakt):

| n | Ordnung 1 | Ordnung 2 | Ordnung 3 | Ordnung 3 der anderen Kirsche {1,25} |
|---|---|---|---|---|
| 26 | −9 | 746 | 1925/2 | 2741 |
| 32 | −15 | 1732 | 2383/2 | 6116 |
| 38 | −21 | 3438 | 2049/2 | 11795 |
| 44 | −27 | 6080 | 491/2 | 20426 |
| 50 | −33 | 9874 | **−2723/2** | 32657 |

Für die andere Kirsche ist alles positiv, J∃ und J_Σ sind also nicht betroffen. Die Werte in Ordnung 3 passen zu einem Polynom dritten Grades in der Kettenlänge. Ist σ die Steigung in Ordnung 1 je Kettenblatt, dann ist der führende Koeffizient σ/6, hier −1/6 und +3/6. In fünf weiteren Familien mit σ = −1, 0 und 1 war es ebenso (Programm nicht im Repo). Vermutung, nicht bewiesen: Bei langen gemeinsamen Ketten entscheidet Ordnung 1 des Zuwachses über das Vorzeichen in Ordnung 3 und wohl in allen ungeraden Ordnungen. **Die Auswahl der richtigen Kirsche bleibt also auch in höheren Ordnungen nötig**, und Suchen in Ordnung 3 sehen das erst ab etwa n = 46.

## 7. Überträgt sich der Beweis auf höhere Ordnungen?

Nicht so, wie er dasteht. Drei Dinge sind in Ordnung 1 besonders:

1. **Bei t = 1 ist s ≥ t, und s = t heißt: gemeinsame Kante.** Gemeinsame Kanten kosten nichts und dürfen ganz wegbleiben. Bei t = 2 gibt es Merkmale mit s = 1 < t und viele mit s = t, die trotzdem nicht „gemeinsam“ sind. Beim Umfärben von Blättern verlieren sie bis zu 4s und haben keinen Überschuss, aus dem man das bezahlen könnte. Hier waren die Merkmale mit s < t höchstens r Stück zu je −1, und jede Kante hatte genau 1 übrig.
2. **Jedes Merkmal hat höchstens zwei Darstellungen.** Bei t = j + 1 sind es viele, und ihre Zahl hängt von T ab. Die Gewichte müssten den Hauptteil n^j/j! genau treffen, sonst fehlt schon ein fester Anteil.
3. **Es bleibt eine Konstante übrig (9 gegen 4 + Nebenkosten).** Für festes j und sehr großes n könnte dieselbe Rechnung mit j umgefärbten Blättern aufgehen, weil der Vorteil dann mit n^{j−1} wächst. Das gäbe nur etwas für n ≥ C(j). Für die Vermutung zählt der Rand n = 3j + 6, und dort ist gegenüber den geprüften Schranken nichts zu gewinnen.

Übertragbar sind die beiden Lemmata aus Abschnitt 2. Sie gelten für jedes Merkmal x und jeden Baum.

**Empfehlung.** (a) Satz 1 prüfen lassen. (b) J∃ in Ordnung 1 nicht weiter verfolgen, es wird nicht gebraucht. (c) Wer am Kirschenschritt weiterarbeitet, sollte mit Ordnung 2 anfangen (dort war in allen gerechneten Fällen auch die schlechtere Kirsche klar positiv) und in Ordnung 3 lange gemeinsame Ketten zuerst ansehen. Einen Weg zu allen Ordnungen zugleich sehe ich hier nicht.

## 8. Rechnung

```
cd ordnung-eins
python3 check.py 40 1                     # gut 40 s, bricht beim ersten falschen Schritt ab
python3 higher_orders.py 26 32 38 44 50   # exakt mit Brüchen, bis n = 38 eine halbe Minute, n = 44 und 50 einige Minuten
```

`check.py` rechnet für jedes Paar beide Lemmata, die Schranke an jedem Ende, Lemma 3 und (4) nach: alle S für n = 5, 6, 7 und jede Form von T, dazu rund 10.000 zufällige Paare mit n = 8 bis 30, viele davon wenige Nachbartausche auseinander. Formel (1) ist an 30 Paaren mit der Definition über alle 2^n Färbungen verglichen (Programm aus `../gemeinsame-kirsche/`). Zwei weitere Läufe mit anderem Startwert und zusammen 24.000 Paaren stimmten ebenfalls, ihre Ausgabe liegt nicht im Repo. Die Tabelle in Abschnitt 6 kam auf einem zweiten Weg (`low_orders.cpp` aus `../gemeinsame-kirsche/`, Gleitkomma) genauso heraus. Ausgaben in `ergebnisse/`.

## 9. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 3: ob das Vertauschen von e und g bei den benachbarten Blättern und das Halbieren bei den geteilten Merkmalen jede Kante höchstens einmal belastet.
2. Abschnitt 4: ob die Tabelle der Enden vollständig ist, besonders zwei innere Kanten, die beide Kirschen sind.
3. Abschnitt 5: der Schluss mit der kleinsten Seite.
