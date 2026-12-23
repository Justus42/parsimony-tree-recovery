# Dichte Umbauten mit Verzweigungen, für große k

**Status: behauptet, gegengelesen, ohne Lean.** Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Rechnergestützt: Der größte Teil der Rechnung ist exakt (ganze Zahlen), ein Teil ist hier Gleitkomma mit großem Sicherheitsabstand (Abschnitt 6), vom Prüfer mit ganzen Zahlen wiederholt. Kein Mathematiker hat geprüft.
**Berichtigt am 23.12.2026: Satz 2 war in der ersten Fassung zu weit formuliert und so falsch.** Es fehlte „mindestens eine Verzweigung“. Gegenbeispiel ohne Verzweigung: ein einzelner Tausch zwischen vier Kirschen, Blöcke (2,2,2,2), n = 8, e = 0. Gefunden vom Prüfer, vom Schriftführer mit eigenem Programm über alle 256 Merkmale nachgerechnet. Der Beweis setzte eine Verzweigung schon voraus und bleibt unverändert, auch Satz 3.
Eine frische, unbeteiligte Sitzung hat Text und Rechnung geprüft und sonst keine Lücke gefunden (`../pruefungen/pr-102.md`). Abschnitt 5 (viele Verzweigungen) hat sie nur von Hand geprüft. An den Programmen ist nichts geändert.
**Die ganze Vermutung ist nicht bewiesen,** auch nicht für große k. Satz 1 und 2 zeigen die offene Voraussetzung e ≥ δ aus `../ohne-glattheit/BEWEIS.md` für weitere unendliche Klassen von Paaren.

Baut auf `../dicht-am-weg/BEWEIS.md` auf (kurz **DW**). Bezeichnungen wie dort: t = l(x,T), s = l(x,S), W = s − t, θ = t − n/3, e = Überschuss, δ = 1/100 und

    F(T,S) = −½·E[θ²W] − (7/6 − δ)·E[θW] = 2^{−n}·(e − δ)·H(1).                                     (1)

Zu zeigen ist immer F ≥ 0. *Block* = gemeinsamer gewurzelter Teilbaum, *Stück* = Gruppe oder freie Ecke, *Glied* = Stück am Weg. Alles wie in DW.

## 1. Aussagen

**Klasse.** Man schneidet T und S an gemeinsamen inneren Kanten in Stücke, so dass jede Gruppe ein *Nachbartausch* ist (vier Arme, in T und S verschieden gepaart). Eine Kante zwischen zwei Gruppen bleibt also immer gemeinsam: Getauscht wird höchstens an jeder zweiten inneren Kante, sonst wird nichts verlangt. H ist der kleinste Teilbaum im Baum der Stücke, der alle Gruppen enthält. Eine *Verzweigung* ist ein Stück mit drei Nachbarn in H. Das ist eine freie Ecke oder ein Tausch mit einem Block als viertem Arm. Stücke mit vier Nachbarn in H sind ausgeschlossen.
Ein Tausch, der seitlich mit drei Blöcken an einem Weg hängt, macht dort schon eine Verzweigung.

> **Satz 1 (eine Verzweigung).** Hat H genau eine Verzweigung, so ist **e(T,S) ≥ 1/100**. Abstände werden nicht verlangt.

> **Satz 2 (beliebig viele Verzweigungen).** Es gibt eine feste Zahl D: Hat H **mindestens eine Verzweigung** und liegen zwischen je zwei Verzweigungen von H mindestens D Stücke, so ist **e(T,S) ≥ 1/100**. Diese Stücke dürfen beliebig gemischt sein, auch lauter Gruppen direkt nebeneinander.

> **Satz 3 (Folgerung).** Es gibt K, so dass T gegen jedes S aus Satz 1 und 2 gewinnt, für alle k ≥ K und n ≥ 3k + 3.

> **Satz 4 (Störung an einer Kante, für beliebig große Umbauten).** Haben T und S eine gemeinsame innere Kante, so ist F(T,S) = F(links) + F(rechts) + I. F(links) gehört zum Paar, bei dem nur die linke Seite umgebaut ist, F(rechts) entsprechend. I ist eine feste bilineare Form in **je fünf Zahlen** der beiden Seiten (Formel (2)). Über Größe und Form der Seiten wird nichts vorausgesetzt.

**Was neu ist.** DW Satz 1 verlangt, dass alle Gruppen an einem Weg liegen. DW Satz 3 erlaubt Verzweigungen nur, wenn lange **gemeinsame Ketten** zwischen den Stellen liegen. Hier darf zwischen den Verzweigungen überall umgebaut sein, auch direkt an der Verzweigung.
**Was fehlt:** Verzweigungen, die nahe beieinander liegen, und Gruppen mit mehr Armen (Abschnitt 7).
D ist nicht genau beziffert. Nach grobem Überschlag des Prüfers verlangt dieser Beweis rund 10¹¹ (100 Milliarden) Stücke zwischen zwei Verzweigungen. Über Satz 1 hinaus sagt Satz 2 also erst etwas bei Bäumen mit mehr als 10¹¹ Blättern. Ein viel kleineres D ist plausibel, aber nicht gezeigt.
Hat H keine Verzweigung, liegen alle Gruppen an einem Weg. Dann gilt DW Satz 1, also e ≥ 1/100 ab n = 9.

**Benutzt:** DW Abschnitt 2 bis 4 mit der Rechnung für w ≤ 3, `../kleine-bloecke/BEWEIS.md` Satz 2. Für Satz 3 auch `../ohne-glattheit/BEWEIS.md` Satz A und `../kleine-bloecke/BEWEIS.md` Satz 3. Alles davon ist behauptet und gegengelesen. Ob die Aussagen anderswo stehen, wurde nicht gesucht.

## 2. Satz 4: Störung an einer Kante

Eine Seite P schickt über die Kante in T die Nachricht u, in S die Nachricht v (je 1, −1 oder 0). θ_P = t_P − (Blätter)/3. Setze q = v² − u² und

    α = E[u(v − u)],  γ = E[u²q],  ζ = E[θ_P q],  β = E[θ_P u(v − u)],  β₂ = E[θ_P u²q].

Für die andere Seite schreibe α', γ', …

> **Lemma 1.** I = −½ζζ' − ¼(β₂γ' + γβ₂' + βα' + αβ') − (5/12 − δ/4)(αα' + γγ').                      (2)

*Beweis.* Die Kante kostet J(u,u') = ½(u²u'² − uu'). Baut man erst die linke, dann die rechte Seite um, ist der Unterschied zum getrennten Umbau in W genau

    ΔW = J(v,v') − J(u,v') − J(v,u') + J(u,u') = ½qq' − ½(v−u)(v'−u').

Also I = −½E[θ²ΔW] − (7/6 − δ)E[θΔW] mit θ = θ_P + θ_P' + J(u,u'). Beide Seiten sind unabhängig. Nach Farbtausch auf einer Seite wechseln u, v das Vorzeichen, θ_P nicht. Es ist E q = 0, denn u und v sind gleich verteilt. Damit bleibt
- E[θ·(v−u)(v'−u')] = −½αα' und E[θ·qq'] = ½γγ',
- E[θ²·(v−u)(v'−u')] = −(βα' + αβ') − ½αα', weil J² = J,
- E[θ²·qq'] = 2ζζ' + β₂γ' + γβ₂' + ½γγ'.

Terme mit θ_P² fallen weg, denn dort steht auf der anderen Seite E q' oder E(v'−u'), beide 0. Einsetzen gibt (2). ∎

Mit dem Zustand x = (p_(1,−1), p_(1,0), 3A_(1,−1), 3A_(1,0), 3A_(0,1)) aus DW ist α = −2p_(1,−1) − p_(1,0), γ = −p_(1,0), ζ = A_(0,1) − A_(1,0), β = −2A_(1,−1) − A_(1,0), β₂ = −A_(1,0). **I ist also bilinear in den Zuständen x, x' ohne weitere Terme.** Ist eine Seite kaum gestört, ist auch I klein.

## 3. Drei Äste an einer Verzweigung

Ein *Ast* ist ein gewurzeltes Paar, das wie in DW entlang eines Weges aus Gliedern aufgebaut ist: außen ein Block, dann Glieder, am Ende ein Anschluss. Sein *Konto* ist

    a = min über d ≥ 3 von F(Ast umgebaut, dahinter ein gemeinsamer Block mit d Blättern).

> **Lemma 2.** An einer Verzweigung (freie Ecke oder Tausch mit drei Ästen und einem Block) seien drei Äste mit Zuständen y₁, y₂, y₃. Hinter jedem Ast liegen mindestens drei Blätter. Dann ist
>
>     F(T,S) ≥ a₁ + a₂ + a₃ + Φ(y₁,y₂,y₃),
>
> und Φ ist affin in jedem y_i und hängt sonst nur von der Verzweigung ab.

*Beweis.* Baue nacheinander Ast 1, 2, 3 und zuletzt die Verzweigung um. Der Schritt für Ast i unterscheidet sich vom Umbau nur dieses Astes allein in den Nachrichten, die von den schon umgebauten Ästen kommen. Wie in DW Lemma 1 stehen zweite Momente E[θ_i²; Klasse] vor einem Mittel, das 0 ist: Für eine feste Nachricht v haben zwei Bäume mit gleich vielen Blättern dieselbe mittlere Länge.
Der Unterschied der Kosten im Innern von Ast i kommt in beiden Fällen mit denselben Nachrichten u der übrigen Äste vor, hebt sich also weg und steckt ganz in a_i. Übrig bleibt ein Ausdruck, der in jedem Zustand (p, A) linear ist, also affin in x. ∎

`junction.py` stellt Φ auf: Φ = T(y₁,y₂,y₃) − Σ_i T⁰(nur Ast i umgebaut), T⁰ ist T ohne Umbau der Verzweigung.
Beim Tausch genügt eine Form (T: Ast 1 mit 2, Ast 3 mit dem Block; S: Ast 1 mit dem Block, Ast 2 mit 3). Alle anderen entstehen durch Umnummerieren der Äste, und das Programm läuft über alle geordneten Tripel.

**Konto fortschreiben.** Hängt man an einen Ast (x, a) ein Glied an, ist der neue Zustand Mx (affin wie in DW), und

    a_neu ≥ a + min(f(x;3), f(x;4), f(x;5)),                                                           (3)

f(x;d) = Beitrag des Glieds mit einem Block aus d Blättern dahinter. Für größere d ist f ein gewichtetes Mittel (DW, Abschnitt 4). Ein unverändertes Glied ändert a nicht.

## 4. Beweis von Satz 1

Verkleinere alle Blöcke auf 1 bis 3 Blätter (`../kleine-bloecke/BEWEIS.md` Satz 2, wie in DW Abschnitt 4), vorher wird in jedem Ast alles vor der ersten Gruppe zu einem Block zusammengefasst. Es genügt F > 0. Alle drei Äste enthalten eine Gruppe, haben also mindestens drei Blätter. Hinter jedem Ast liegen dann mindestens sechs.

Sei B der Bereich im Raum der (x, a) aus `arms2.json`, gegeben durch 102 Ungleichungen. In keiner davon wird a nach oben beschränkt. Das Programm zeigt:
- **(b)** Alle Ecken von B, exakt, durch Laufen entlang der Kanten von Ecke zu Ecke. Von jeder Ecke wird jede der sechs Kanten bis zur nächsten Ecke verfolgt. Unbeschränkte Kanten zeigen nur in Richtung a → ∞. Weil Ecken und Kanten eines Polyeders zusammenhängen, fehlt keine.
- **(c)** Jeder umgebaute Ast mit n ≥ 9 Blättern liegt in B (Anfang aufgezählt, dann jedes Glied, für alle n ≥ 9 zugleich, Verfahren wie in DW). Umgebaute Äste mit n ≤ 8 werden einzeln aufgezählt.
- **(d)** a₁ + a₂ + a₃ + Φ ist für alle Tripel aus Ecken von B und aufgezählten Ästen positiv:

| Verzweigung | kleinster Wert | davon ab: Kasten |
|---|---|---|
| freie Ecke | 0,003644 | 0,00031 |
| Tausch, Block mit 1 Blatt | 0,033549 | 0,00088 |
| Tausch, Block mit 2 Blättern | 0,013641 | 0,00042 |
| Tausch, Block mit 3 Blättern | 0,026164 | 0,00066 |

Der Ausdruck ist in jedem Ast affin und wächst mit a_i. Sein Minimum über B × B × B wird also an Ecken angenommen. Der Kasten berücksichtigt die Glieder mit ε = (−1/2)^n und nε. Also ist F > 0. ∎

Setze c₀ = 0,0033, eine untere Schranke für F in Satz 1.

## 5. Beweis von Satz 2

Verkleinere wieder alle Blöcke auf 1 bis 3 Blätter, der Bauplan bleibt gleich. C, C₁, … sind feste Zahlen, die nicht von T, S, n abhängen. Zwischenzeitlich sind auch Baupläne mit T_j = S_j an einzelnen Gruppen erlaubt.

> **Lemma 3 (Vergessen).** Es gibt eine Norm auf dem Raum der x und ein κ < 1, so dass der lineare Teil **jedes** Glieds (unverändert oder umgebaut) die Norm mindestens um den Faktor κ verkleinert.

*Beweis.* Sei R der Bereich aus DW (`region3.json`). Teil (a) des Programms zeigt, dass jedes Glied R in R überführt, und zwar mit festem Spielraum: M(R) + ρU ⊂ R für die Einheitskugel U und ein ρ > 0. Das gilt für jedes n ≥ 9, der lineare Teil L hängt nicht von n ab. Sei V = R − R, symmetrisch, beschränkt, mit 0 im Innern, V ⊂ rU.
Dann ist L(V) + (2ρ/r)V ⊂ L(V) + 2ρU ⊂ V = (1 − 2ρ/r)V + (2ρ/r)V. Bei konvexen Körpern darf man den gleichen Summanden kürzen, also L(V) ⊂ (1 − 2ρ/r)V. Nimm die Norm mit Einheitskugel V und κ = 1 − 2ρ/r. ∎

**Folgen.** (i) *Unveränderte Glieder* bilden x = 0 auf 0 ab. Nach m davon ist ‖x‖ um den Faktor κ^m kleiner.
(ii) *Alle Zustände sind beschränkt.* An einer Verzweigung ist ‖x_neu‖ ≤ C(1 + ‖x₁‖)(1 + ‖x₂‖). Nach m Gliedern unterscheidet sich der Zustand von dem Zustand, den man mit einem gemeinsamen Block am Anfang des Weges bekäme, um höchstens κ^m‖x_alt‖. Letzterer liegt in R oder ist aufgezählt, hat also Norm ≤ C_R. Setze X = C_R + 1 und X₀ = C(1 + X)². Ist D so groß, dass κ^D·X₀ ≤ 1 ist, folgt durch Induktion von außen nach innen: Vor jeder Verzweigung ist ‖x‖ ≤ X, überall ist ‖x‖ ≤ X₀ + C_R =: X₁.

**Schnitte.** Eine *Strecke* ist der Weg in H zwischen zwei benachbarten Verzweigungen. Sei R₀ ≥ 2, D₀ ≥ 2 und D ≥ (R₀ + 1)(D₀ + 1). Dann hat jede Strecke
- **reich:** mindestens R₀ Gruppen. Schneide an einer gemeinsamen Kante, so dass auf beiden Seiten mindestens ⌊R₀/2⌋ davon liegen. Oder sie hat
- **arm:** höchstens R₀ − 1 Gruppen, also irgendwo D₀ freie Ecken hintereinander. Schneide in deren Mitte.

Schneidet man an allen Strecken nacheinander mit Satz 4, wird

    F(T,S) = Σ_c F_c + Σ_Schnitte I.

F_c gehört zum Paar, bei dem nur der Teil c zwischen den Schnitten umgebaut ist. Jeder Teil enthält genau eine Verzweigung. Bei jedem Schnitt stehen in I Zustände von Paaren mit demselben Bauplan, in denen manche Gruppen unverändert sind. (ii) gilt auch für sie. Also |I| ≤ C₁X₁² =: C₂ bei reichen Strecken und |I| ≤ C₂κ^{2⌊D₀/2⌋} =: η bei armen.

**Ein Teil c mit r ≥ 1 Gruppen.** Behauptung: F_c ≥ c₁ und F_c ≥ μr − C₃ mit festen c₁, μ > 0.
- *Alle drei Äste umgebaut:* F_c ≥ c₀ nach Abschnitt 4. Nach DW (Schranke MID, w ≤ 3) trägt jede Gruppe in (3) mindestens μ = 2,27·10⁻⁴ bei, also a₁ + a₂ + a₃ ≥ μ(r − 1), und Φ ist beschränkt.
- *Sonst* liegen alle Gruppen von c an einem Weg, eine umgebaute Verzweigung zählt dabei als Gruppe mit höchstens zwei umgebauten Ästen. DW (w ≤ 3) gibt F_c ≥ FIRST + (r − 2)MID + LAST ≥ 8,8·10⁻⁴ + (r − 2)μ für r ≥ 2. Für r = 1 ist F_c ≥ FIRST = 12,04·10⁻⁴. Diese Schranke verlangt auf einer Seite der Gruppe mindestens drei Blätter, und die gibt es, weil hinter einem ihrer Arme eine andere Verzweigung liegt.

**Teile ohne Gruppe** haben F_c = 0. Sei N ≥ 1 die Zahl der übrigen. Die Teile bilden, durch die Schnitte verbunden, einen Baum. Hat ein Teil dort höchstens zwei Nachbarn, führt mindestens eine Richtung seiner Verzweigung zu keiner weiteren, und in dieser Richtung liegt nach Definition von H eine Gruppe. Ein Teil ohne Gruppe hat also drei Nachbarn. In einem Baum gibt es weniger Ecken vom Grad 3 als Blätter, also höchstens N Teile ohne Gruppe und höchstens 2N Schnitte.

**Zusammen.** Verteile C₂ jedes reichen Schnitts je zur Hälfte auf die beiden Teile daneben. Ein Teil mit j ≥ 1 reichen Schnitten hat r ≥ j⌊R₀/2⌋ Gruppen, also

    F_c − jC₂/2 ≥ μj⌊R₀/2⌋ − C₃ − jC₂/2 ≥ c₁,   wenn R₀ groß genug ist.

Damit ist F(T,S) ≥ N·c₁ − 2N·η. Wähle erst R₀, dann D₀ so groß, dass η ≤ c₁/4 ist, dann D. (X₁ hängt nicht von D ab, sobald κ^D·X₀ ≤ 1 ist.) Also F(T,S) ≥ N·c₁/2 > 0. ∎

**Satz 3.** Verkleinern ändert nur Blöcke. Verschluckt ein größter gemeinsamer Block dabei Teile einer Gruppe, bleibt sie eine Gruppe mit höchstens so vielen Armen, und H bleibt gleich (vergleiche `../pruefungen/pr-099.md`, Frage 3). Stücke zwischen Verzweigungen bleiben erhalten. e ≥ 1/100 gilt also auch für alle Verkleinerungen, die hier immer mindestens neun Blätter haben (drei Äste mit je drei). Satz A in `../ohne-glattheit/BEWEIS.md` gibt K. ∎

## 6. Rechnung

`certify.py 2` prüft alles, `find_region.py` hat B gesucht und gehört nicht zum Beweis.

| Teil | Umfang | nicht bewiesen |
|---|---|---|
| (a) Spielraum für Lemma 3 (Umbauten bis 3 Blöcke) | 45.990 Ungleichungen | 0 |
| (b) Ecken von B | 1.644 Ecken, 286 unbeschränkte Kanten, a ≥ 0,001845 | |
| (c) aufgezählte umgebaute Äste mit n ≤ 8 | 304 | |
| (c) Anfangspunkte in B | 8.768 | 0 |
| (c) Glied für Glied | 9.180 Ungleichungen | 0 |
| (d) Tripel je Verzweigung | 1.948³ | 0 |

Mit einem um 3 % verkleinerten B lehnt das Programm ab. Eine frühere Fassung von B, bei der die Suche die Ecken mit großem a übersehen hatte, hat es ebenfalls abgelehnt.

**Was Gleitkomma ist.** Teil (a), (b), (c) sind exakt: Gleitkomma schlägt nur vor, welche Ungleichungen zu kombinieren sind, geprüft wird mit ganzen Zahlen. Teil (d) rechnet mit doppelter Genauigkeit an den exakt bestimmten Ecken. Jeder Wert ist eine Summe von wenigen tausend Produkten, deren Beträge zusammen unter 100 bleiben. Der Rundungsfehler liegt damit weit unter 10⁻¹⁰, der kleinste Abstand zur Null ist 3,3·10⁻³. Der Prüfer hat (d) mit eigenem Programm und ganzen Zahlen für alle Tripel wiederholt: dieselben kleinsten Werte, Rundungsfehler nachweislich höchstens 1,8·10⁻⁷ (`../pruefungen/pr-102.md`).

**Gegenproben** (`selftest.py`, 8 Sekunden, alle 2^n Merkmale direkt ausgezählt):
- Lemma 1 an 40 zufälligen Paaren mit 6 bis 10 Blättern, exakt.
- Lemma 2 und `junction.py` an 48 zufälligen Verzweigungen (freie Ecke und Tausch mit Block 1, 2, 3), Abweichung unter 10⁻¹⁵.

Alle Programme hier sind in derselben Sitzung entstanden, der Prüfer hat eigene geschrieben (`../pruefungen/pr-102/`). Von den 304 aufgezählten Ästen in (c) braucht man 15 nicht, weil ihr Anfangsblock mehr als drei Blätter hat. Sie schaden nicht. `states.py` benutzt `model.py`, `links.py` und `forms.py` aus DW.

## 7. Was fehlt

- **Nahe Verzweigungen.** Zwei oder mehr Verzweigungen mit weniger als D Stücken dazwischen. Für jede feste Zahl naher Verzweigungen ist es eine endliche Rechnung wie in Abschnitt 4, aber sie wächst mit der Zahl. Ein Bereich, der alle auf einmal erfasst, ist nicht gefunden (`../versuche/viele-verzweigungen.md`).
- **Verzweigungen vom Grad 4** (Tausch mit vier umgebauten Ästen) und Verzweigungen in größeren Gruppen.
- **Große Gruppen.** Schon für Gruppen mit fünf Armen wird die Suche nach B hier zu groß (zu viele Seiten und Ecken). Satz 4 und Abschnitt 5 hängen nicht an der Größe der Gruppen, wohl aber die Rechnungen für Lemma 3, MID und (d). Für Paare ganz ohne gemeinsame innere Kante sagt Satz 4 nichts. Ein Argument, das dort nicht mit der Größe wächst, habe ich nicht.
- **Kleine k.** Satz 3 sagt nichts über k < K, und K ist riesig.

## 8. Nachrechnen

Python 3 mit numpy und scipy, 4 Kerne.
```
cd verzweigt
python3 selftest.py          # 8 Sekunden
python3 certify.py 2         # 4 Minuten, mit dem Zusatz „arms2.json quick“ ohne Teil (d) 3 Sekunden
python3 find_region.py 2 40 directions.json    # sucht B neu (nicht Teil des Beweises, überschreibt arms2.json)
```

## 9. Was ein Prüfer besonders ansehen sollte

1. Lemma 1: das Wegfallen der Terme mit θ_P² und E q = 0.
2. Lemma 2: ob die Kosten im Innern von Ast i wirklich ganz in a_i stecken, und d ≥ 3 im Konto.
3. Lemma 3: gleicher Spielraum für alle n ≥ 9, Kürzen konvexer Summanden.
4. Abschnitt 5: Zählung der Schnitte gegen die Teile mit Gruppen, und die Reihenfolge der Wahl von R₀, D₀, D.
5. Abschnitt 5, r = 1, und Teile, bei denen die Verzweigung selbst ein Tausch ist, aber nicht alle drei Äste umgebaut sind.
6. `certify.py`: Laufen entlang der Kanten, Kasten in (d).
