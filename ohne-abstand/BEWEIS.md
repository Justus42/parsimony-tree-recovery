# Beliebig viele direkt benachbarte Nachbartausche

**Status: behauptet, gegengelesen, ohne Lean.** Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Rechnergestützt (exakt, mit ganzen Zahlen). Kein Mathematiker hat geprüft.
Eine frische, unbeteiligte Sitzung hat den Text geprüft, alle 13.368 Rechenbelege mit eigenem Programm bestätigt und keine Lücke gefunden (`../pruefungen/pr-103.md`). Satz G stützt sich auf Satz C aus `../gruppen/`, den sie nicht neu geprüft hat. Ihre Hinweise sind unten eingearbeitet, an den Programmen ist nichts geändert.
**Die ganze Vermutung ist nicht bewiesen.** Satz F und G gelten nur für Bäume S, die aus T auf bestimmte Weise entstehen.

Baut auf `../viele-tausche/BEWEIS.md` auf (kurz **VT**, Prüfung in `../pruefungen/pr-088.md`), Satz G auch auf `../gruppen/BEWEIS.md` (kurz **GR**, Prüfung in `../pruefungen/pr-094.md`). Bezeichnungen wie dort: Block, X_d, Y_d, z = wu³, u² = 1 + 2z, Δ = 2z(1 − z)R, F = R·u^{8−n}, Zustand (x, y, q, a, b), Größe 0 heißt „Block fehlt“. **„Nichtnegativ“ heißt: als Reihe in w sind alle Koeffizienten ≥ 0**, kurz „≥ 0“.

## 1. Aussagen

**Satz F (entlang eines Weges, ohne Abstand).** Sei W ein Weg in T von Blatt zu Blatt und K ≠ ∅ eine Menge innerer Kanten von T, jede vom Typ
- (i) Kante von W, oder
- (ii) Kante mit genau einem Ende auf W, oder
- (iii) Kante, die W nicht berührt, von der aber ein Ende Nachbar einer Ecke von W ist.

Eine Kante aus K *belegt* ihre Ecken auf W, bei (iii) die benachbarte Ecke von W. Einzige Bedingung: **Keine Ecke wird doppelt belegt.** Das ist mehr als „keine Ecke gehört zu zwei Tauschen“, denn bei (iii) liegt die belegte Ecke nicht auf der Tauschkante. Ein Tausch an einer Kante von W und einer vom Typ (iii) neben einer Ecke dieser Kante sind also nicht zusammen erlaubt. S entsteht aus T durch je einen Nachbartausch an allen Kanten aus K. Dann gilt [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

Die Voraussetzungen sind die von Satz A aus VT, nur ohne den Mindestabstand (dort zwei freie Ecken, in GR, Satz D, eine). Auf W darf zum Beispiel jede zweite Kante getauscht werden, für beliebig lange Wege. Die Bäume, die an W hängen, sind beliebig groß und beliebig geformt.

**Satz G (Ketten als Gruppen).** Satz C aus GR gilt auch, wenn unter den Gruppen beliebig lange *Ketten* sind. Eine Kette ist ein Stück eines Weges W mit Tauschen vom Typ (i) bis (iii), keine Ecke doppelt belegt, von dem aus **nur die beiden Enden** zu weiteren Umbauten führen. Alle anderen Gruppen haben höchstens acht Arme. Zwischen zwei benachbarten Ereignissen (Gruppen, Ketten, Verzweigungen) liegen mindestens **95** freie Ecken. Dann gilt [z^k]Δ > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

Einzelne Tausche mit kleinerem Abstand, die in GR eigens erlaubt waren, sind hier einfach eine Kette. Die 95 ist nicht optimiert.

## 2. Warum man die Summe mitführen muss

In VT und GR ist F eine Summe von Beiträgen, einer je Tausch, und jeder Beitrag war einzeln ≥ 0. Ohne Abstand ist das falsch: Von den 169 Wörtern aus zwei Tauschen, die auf den ersten Tausch zwischen drei Blättern folgen, haben 3 einen negativen Beitrag (abgeschlossen mit zwei Blättern, `selftest.py`). Man muss ihn mit den Beiträgen davor verrechnen.

**Erweiterter Zustand.** Ein gewurzeltes Paar (T', S') mit n Blättern sei aus T durch Tausche entlang W entstanden. Zusätzlich zu (x, y, q, a, b) merken wir uns

    Φ(e) = Summe der Beiträge aller bisherigen Tausche zu R, wenn man das Paar mit einem gemeinsamen Block aus e Blättern abschließt,
    F(e) = Φ(e)·u^{8−n−e}.

Schließt man wirklich mit e Blättern ab, ist F(e) = F(T,S). Φ(e) ist linear im Block, nach VT (3), (4) also

    F(d) = F(d−2) + 2w·F(d−3)  für d ≥ 3.                                                       (1)

Mit F(0), F(1), F(2) kennt man alle F(d).

**Buchstaben.** Geht man auf W eine Ecke oder einen Tausch weiter, ist das einer von 15 Buchstaben: ein Block der Größe 1 oder 2, oder ein Tausch vom Typ A, B (i), C (ii), N (iii) aus VT mit Blockgrößen 1 oder 2 (gleiche Abbildungen zusammengefasst). Fügt ein Buchstabe d Blätter hinzu, ist nach Satz 3 aus VT

    Φ_neu(e) = Φ_alt(e + d) + Beitrag,
    Beitrag bei A, B, C:  X_b·X_c·X_e·(x − q − a),
    Beitrag bei N:        X_a·X_b·X_c·( X_e·(x + y − q − b) + Y_e·(x − q − a) ),                       (2)

mit dem Zustand (x, …, b) *vor* dem Buchstaben. Bei A, B, C ist der Arm zur Wurzel hin gerade das bisherige Paar, die drei anderen sind b, c und der Rest des Weges. Bei N gehört zum Arm zur Wurzel hin auch noch der Rest des Weges, das ergibt die Klammer. Bei einem Block ist der Beitrag 0.

**Anfang.** Nach dem ersten Tausch zwischen drei Blöcken a, b, c ist der Zustand `triple(a,b,c)` und Φ(e) = X_aX_bX_cX_e. Mit a, b, c ∈ {1, 2} sind das acht *Startzustände*. (Ist der erste Tausch vom Typ (iii), hängen alle drei Blöcke neben W, und der nächste Buchstabe ist der Block davor auf W.)

**Kleine Größen genügen.** F(T,S) ist in jedem Block linear, (1) gilt also für jeden Block von T. Blöcke mit d ≥ 3 Blättern führt man auf d − 2 und d − 3 zurück, Induktion nach n. Fällt dabei ein Block weg (d = 3), bleibt man in der Klasse: Eine freie Ecke verschwindet. Bei einem Tausch wird die Vertauschung wirkungslos, und übrig bleiben ein oder zwei gemeinsame Blöcke. Sind keine Tausche mehr da, ist F = 0.

## 3. Bedingungen und Belege

Eine *Bedingung* ist eine Aussage der Form V ≥ 0 mit

    V = F(D) + (L_x·x + L_y·y + L_q·q + L_a·a + L_b·b)·u^{−n},      L_x, …, L_b Laurent-Polynome in u,

oder dasselbe ohne F(D). „V nach dem Buchstaben l“ ist wieder so ein Ausdruck in dem Zustand *vor* l (`pull`), denn alles in (2) ist linear.

**Beleg** für „aus h_1 ≥ 0, h_2 ≥ 0, … folgt V ≥ 0“: Faktoren m_i mit

    V = Σ_i m_i·h_i + Σ_{e=0,1,2} c_e·F(e) + Rest.

- Kommt in h_i ein F(D_i) vor, ist m_i eine Zahl ≥ 0 mal w^s. Dann wird der F-Teil mit (1) auf F(0), F(1), F(2) umgerechnet, und die c_e sind Polynome in w, deren Koeffizienten alle ≥ 0 sein müssen.
- Sonst ist m_i ein nichtnegatives Laurent-Polynom in u.
- Die Anteile von q, a, b müssen genau übereinstimmen. Der Rest enthält nur X_n und Y_n, erfüllt Rest_n = Rest_{n−2} + 2w·Rest_{n−3} und ist ≥ 0 für alle n ≥ 3, wenn er es für n = 3, 4, 5 ist.

Wie in VT schlägt ein lineares Programm in Gleitkomma die Faktoren vor. Geprüft wird danach nur mit ganzen Zahlen, für alle Ordnungen in w (`functional.verify`, `nonneg.prove` aus VT). Ein schlechter Vorschlag führt höchstens zu „kein Beleg“.

## 4. Die Störung bleibt beschränkt

`bounds.py` enthält drei Sätze von je zwölf Schranken

    ( C(u)·Y_n ∓ s )·u^{W−n} ≥ 0,      s ∈ {q, a, b},  W ∈ {2, 4},

genannt OUTER, MIDDLE und INNER, nacheinander enger. Wichtig ist die Form von C(u): Bei w¹ sind die Schranken fast genau, weil dort in allen gerechneten Zuständen q = 0, 0 ≤ a ≤ 2 und 0 ≤ b ≤ 1 ist (Y_n beginnt mit 2w). Der Beweis setzt das nicht voraus. Mit Konstanten statt C(u) ging es nicht, siehe `../versuche/ohne-abstand.md`.

**Behauptung 1.** Jeder Zustand nach dem ersten Tausch und einem beliebigen Wort aus Buchstaben erfüllt alle 36 Schranken.

*Beweis durch Zurückschauen* (`prove_ball.py`), ein Satz nach dem anderen, Induktion nach der Länge des Worts. Bekannt sind der vorige Satz (für alle Wörter) und der Satz selbst (für kürzere Wörter). Sei h eine Schranke und l der letzte Buchstabe.
1. Gibt es einen Beleg „bekannte Schranken ⇒ h nach l“, ist man fertig.
2. Sonst sucht man für jeden Buchstaben l' davor einen Beleg für „h nach l' und l“, und so weiter.
3. Jedes Wort ohne Beleg kann auch die ganze Vorgeschichte sein. Dafür wird h auf allen acht Startzuständen exakt nachgerechnet.

Belege / Wörter ohne Beleg, die verlängert werden:

| Länge | OUTER | MIDDLE | INNER |
|---|---|---|---|
| 1 | 100 / 80 | 99 / 81 | 103 / 77 |
| 2 | 1.092 / 108 | 1.098 / 117 | 1.011 / 144 |
| 3 | 1.597 / 23 | 1.713 / 42 | 2.118 / 42 |
| 4 | 344 / 1 | 619 / 11 | 617 / 13 |
| 5 | 15 / 0 | 163 / 2 | 189 / 6 |
| 6 |  | 29 / 1 | 83 / 7 |
| 7 |  | 15 / 0 | 104 / 1 |
| 8 |  |  | 15 / 0 |

Schritt 3 gelingt für alle 756 Wörter ohne Beleg, auf den Startzuständen und (für Satz G) auch aus K/169. ∎

## 5. Beweis von Satz F

**Behauptung 2.** Nach jedem Wort gilt F(0), F(1), F(2) ≥ 0, und dazu die 69 Bedingungen aus `ergebnisse/conditions.json`.

*Beweis* (`prove_sum.py`). Induktion nach der Länge des Worts.
- Auf den acht Startzuständen gelten alle 72 Bedingungen (exakt nachgerechnet).
- Für jede der 72 Bedingungen h und jeden Buchstaben l ist „h nach l“ entweder selbst eine der 69, oder ein reines F(D), oder es gibt einen Beleg aus den 72 Bedingungen und INNER für den Zustand vor l.

Von den 1.080 Fällen (72 Bedingungen, 15 Buchstaben) sind 15 ein reines F(D), 44 stehen selbst in der Liste, für 1.021 gibt es einen Beleg. Offen bleibt keiner. ∎

**Echt positiv.** Für n ≥ 3 hat X_nu^{2−n} positive Koeffizienten (VT, Abschnitt 4). Für e = 1, 2 und jeden der 13 Tausche l gibt es sogar einen Beleg für

    F(e) − 2^{−10}·X_n·u^{2−n} ≥ 0  nach l.

Also hat F(e), e = 1, 2, nach jedem Wort, das mit einem Tausch endet, nur positive Koeffizienten.

*Schluss.* Wähle ein Ende von W als Wurzel und gehe W entlang. Was hinter dem letzten Tausch kommt, ist ein gemeinsamer Block. Haben alle Blöcke Größe 1 oder 2, ist F(T,S) = F(e), e ∈ {1, 2}, nach einem Wort, das leer ist oder mit einem Tausch endet. Ist es leer, ist F = X̂_aX̂_bX̂_cX̂_e, positiv außer bei (2,2,2,2). Sonst ist F eben als positiv gezeigt. Größere Blöcke: wie im Beweis von Satz 2 in VT. In (1) hat der erste Summand (Größe d − 2 ≥ 1, alle Tausche bleiben wirksam) nach Induktion positive Koeffizienten, und der zweite ist ≥ 0. Gehört der erste zu (2,2,2,2), ist F = 1 + 2wu, auch positiv. Damit gilt P⁺ für alle Paare aus Satz F außer (2,2,2,2), und nach Satz 1 aus VT folgt [z^k]Δ > 0 für n ≥ 3k + 3. Bei (2,2,2,2) ist nur k = 1 im Bereich, [z¹]Δ = 2. ∎

**Wie die Liste entstanden ist** (`conditions.py`, gehört nicht zum Beweis). Man beginnt mit F(0), F(1), F(2) ≥ 0 und nimmt jede Folgebedingung „h nach l“ hinzu, für die es noch keinen Beleg gibt. So wächst die Liste endlos. Zwei Dinge machen sie endlich: Nach jedem Tausch verlangt man etwas mehr, nämlich die Bedingung mit 5/4-facher Störung (q, a, b), dann folgen viele spätere von selbst. Und die Schranken INNER müssen bei w¹ fast genau sein. In der Datei steht zum Beispiel `2 [A22 [N222 F0]]` für: „F(0) nach N222, Störung mal 5/4, nach A22, Störung mal 5/4, nach Block 2“. Auf dem Weg kommt also zuerst der Block, dann A22, dann N222.

## 6. Beweis von Satz G

Es gilt alles aus GR, Abschnitt 3 bis 7. Zu ergänzen sind drei Dinge über Ketten.

**(a) Beitrag einer Kette.** Die Wurzel ist ein Blatt. Man wählt sie so, dass jede Kette von einem ihrer Enden her betreten wird: Nimm eine Gruppe, die in H ein Ende ist, und als Wurzel ein Blatt in einem ihrer unveränderten Arme, bei einer Kette in dem Arm an ihrem freien Ende. Jede andere Kette hängt nur mit ihren Enden an H, der Weg von der Wurzel kommt also durch eines davon.

F_j sei die Summe der Beiträge aller Tausche der Kette j. Der Rest hinter der Kette ist in U_j noch unverändert, also ein Block. Wird die Kette mit einem Zustand U betreten, ist F_j das F(e) aus Abschnitt 2, nur beginnt die Summe mit Φ = 0 im Zustand U statt mit einem Startzustand.
- Ist U ein Block (erste Gruppe), ist das Satz F, F_j ist positiv.
- Sonst liegt U hinter mindestens 95 freien Ecken und hat mindestens fünf Blätter. Dann liegt U in K/169, siehe (b). Daraus folgen alle 36 Schranken und alle 69 Bedingungen schon für U mit Φ = 0 (je ein Beleg, `prove_ball.py` und `prove_gap.py`), und F(e) = 0 ≥ 0. Die Induktionen aus Abschnitt 4 und 5 laufen von da an gleich weiter. In Abschnitt 4 kommt in Schritt 3 für jedes Wort ohne Beleg ein Beleg aus K/169 dazu. Also ist F_j ≥ 0.

K/22 wie in GR genügt hier nicht: Vier der zwölf Schranken in OUTER verlangen bei w¹ fast genau 0, dafür ist K/22 zu groß.

**(b) Hinter 95 freien Ecken liegt der Zustand in K/169.** Nach einer Gruppe mit bis zu acht Armen oder einer Verzweigung führen 79 Blöcke in K/22 (GR, Abschnitt 4). Dort dürfen dafür alle veränderten Arme in K/22 liegen, also erst recht in K/169. Zwei Achterschritte mehr führen in (9/25)²·K/22 ⊂ K/169, zusammen 95. Nach einer Kette erfüllt der Zustand INNER. Sechs Blöcke führen von dort in K (`prove_gap.py`, 336 Belege), sechs Achterschritte dann in (9/25)⁶·K ⊂ K/169, zusammen 54. Überzählige Blöcke fügt man vor den Achterschritten ein (2 oder 3 Blöcke führen K in sich, einen einzelnen nimmt man als 9 statt 8), alles nach VT und GR.

**(c) U_j.** Wie in GR, Abschnitt 7: In U_j fehlen höchstens ganze Gruppen oder Ketten, dann werden die Lücken nur länger. Alle Zustände, die in eine Gruppe, Kette oder Verzweigung hineinlaufen, liegen in K/169 oder sind Blöcke. Für die Gruppen mit höchstens acht Armen reicht nach GR sogar K/11.

Die erste Gruppe trägt etwas echt Positives bei (P⁺ bis acht Blöcke oder Satz F), alle anderen ≥ 0. Ist die erste (2,2,2,2), gibt es keine weitere. ∎

*Größen.* F_j ist linear in jedem Block, Rückführung wie in GR, Abschnitt 5. Die Blöcke einer *Lücke* werden dabei nur auf die Größen 1, 2 und 3 zurückgeführt, nie auf 0, sonst würde die Lücke kürzer. So rechnet auch das Programm. Fallen Tausche weg, zerfällt eine Kette höchstens in eine kürzere mit mehr gemeinsamen Blöcken davor oder danach.

## 7. Gegenproben (`selftest.py`, knapp eine halbe Minute)

- 60 zufällige Paare aus dem ersten Tausch und ein bis vier Buchstaben (bis 13 Blätter), alle 2^n Merkmale ausgezählt: Δ stimmt mit (2) überein, ebenso F(e) nach dem Zurückziehen durch alle Buchstaben (`pull`). [z^k]Δ > 0 in allen 129 Fällen mit n ≥ 3k + 3. Außerhalb kommen negative Werte vor (102), der Bereich spielt also wirklich eine Rolle.
- 150 lange Wörter aus vier bis neun direkt benachbarten Tauschen: die ersten 40 Koeffizienten von F(e) sind alle positiv.
- Kontrollen: Mit einem Drittel der Schranken OUTER fallen 107 von 180 Schritten, und 5 der 12 sind schon am Anfang falsch. „P ≥ 0 nach einem Buchstaben“ (falsch) wird nicht bewiesen.

Alle Programme sind in derselben Sitzung entstanden und benutzen `nonneg.py`, `model.py` und `tasks.py` aus VT. Die Belege liegen nicht im Repo, sie werden bei jedem Lauf neu gesucht und dann exakt geprüft. Der Prüfer hat sie mit eigenem Zustandsmodell und eigenem Positivitätstest bestätigt (`../pruefungen/pr-103/`). Die Vorschläge dafür stammen aus dem Programm hier.

## 8. Was fehlt

- **Tausche an Kanten mit gemeinsamer Ecke.** Dort entstehen Gruppen mit fünf und mehr Armen. Bis acht Arme sind sie mit großem Abstand erlaubt (Satz G), dicht gepackt nicht. Ein nächster Schritt wäre, sie als weitere Buchstaben aufzunehmen. Ob sich die Liste dann noch schließt, ist nicht probiert.
- **Ein Tausch auf W und einer vom Typ (iii) neben derselben Ecke.** Sie haben keine gemeinsame Ecke, belegen aber dieselbe Ecke von W. Der Prüfer hat 7.597 Paare mit solchen Stellen und bis zu 13 Blättern gerechnet, die Vermutung und P⁺ hielten dort. Das ist nur ein Hinweis.
- **Verzweigungen ohne Abstand.** Treffen sich zwei veränderte Arme, ist der neue Zustand nicht mehr linear in jedem allein.
- **Paare ohne gemeinsame innere Kante** und allgemein große Gruppen, die keine Ketten sind. P⁺ ist dafür offen, ebenso die ganze Vermutung.

## 9. Nachrechnen

Python 3 mit numpy und scipy (gerechnet mit numpy 2.5.3, scipy 1.18.1), 4 Kerne.
```
cd ohne-abstand
export OPENBLAS_NUM_THREADS=1
python3 selftest.py
python3 prove_ball.py        # Abschnitt 4, 8 Minuten (oder einzeln: prove_ball.py 1, 2, 3)
python3 prove_sum.py         # Abschnitt 5, 2 bis 3 Minuten
python3 prove_gap.py         # Abschnitt 6, eine halbe Minute
python3 conditions.py 1500   # sucht die Liste neu, gehört nicht zum Beweis, gut 5 Minuten
```
Für Satz G werden außerdem `prove_path.py`, `prove_tree.py`, `p_plus.py` aus VT und `prove_decay.py`, `prove_groups.py` aus GR vorausgesetzt. Die Belege liegen nicht im Repo, sie werden bei jedem Lauf neu gesucht. Mit einer anderen scipy-Version kann die Suche scheitern, ein falsches „bewiesen“ entsteht daraus nicht.

## 10. Was ein Prüfer besonders ansehen sollte

1. Abschnitt 2: Stimmt (2), vor allem beim Typ N, und ist Φ_alt(e + d) richtig, obwohl der Rest des Weges kein Block am Stück ist, sondern in T ein größerer gemeinsamer Baum?
2. Abschnitt 2: Decken die 15 Buchstaben und acht Anfänge alle Fälle ab, auch wenn Blöcke wegfallen oder der erste Tausch vom Typ (iii) ist?
3. Abschnitt 3: Reihenfolge der Buchstaben beim Zurückziehen, und dass Faktoren vor Bedingungen mit F(D) nur Zahl mal w^s sind.
4. Abschnitt 4: Deckt Schritt 3 jede kurze Vorgeschichte ab, am Anfang und hinter einer Lücke?
5. Abschnitt 5: Die Induktion benutzt alle 72 Bedingungen gleichzeitig für den Zustand vor l. Ist das überall so?
6. Abschnitt 6 (a): Wahl der Wurzel und der Beginn mit Φ = 0.
7. Eine eigene Fassung von `pull` und `verify`.

**Quellen.** VT, GR und die dort genannten (Vu-Le, `vltanh/phylogenetics-open-questions`, `a657f5fb`, Apache 2.0, für X_d, Y_d und Nachbarbäume). Ob die Aussagen anderswo stehen, wurde nicht gesucht.
