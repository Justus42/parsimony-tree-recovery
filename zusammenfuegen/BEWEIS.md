# Zusammenfügen zweier Paare: was für beliebig große Umbauten gilt und was nicht gelten kann

**Status: behauptet, nicht geprüft.** Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Satz 1 bis 5 sind Handbeweise, in Satz 2 (c) mit einer exakten Rechnung, die übrigen Rechnungen sind Gegenproben. Von einer frischen Sitzung gegengelesen, alle fünf Sätze halten (`../pruefungen/pr-107.md`). Satz 4 ist danach schärfer gefasst und in Schritt 1 ergänzt. Nicht in Lean. Kein Mathematiker hat geprüft.
**Weder die Vermutung noch P⁺ ist damit für ein neues Paar bewiesen.** Der Auftrag war, eine Aussage über beliebige gewurzelte Paare zu suchen, die beim Zusammenfügen erhalten bleibt und aus der P⁺ folgt. Gefunden ist sie nicht. Es gibt sie für eine Vorstufe (Satz 2), und es ist jetzt klarer, wie sie aussehen müsste (Satz 3 und 4).

Bezeichnungen wie in `../viele-tausche/BEWEIS.md`: t = l(x,T), s = l(x,S), W = s − t, Σ_x z^t W = Δ = (1 − z)H = 2z(1 − z)R, u² = 1 + 2z, z = wu³, F = R·u^{8−n}. E ist das Mittel über alle 2^n Merkmale.
*Nachricht* eines gewurzelten Baums: 1, −1 (eine Farbe ist an der Wurzel besser) oder 0 (unentschieden). Ein *gewurzeltes Paar* U = (T',S') hat T-Nachricht u und S-Nachricht v. U∘V verbindet zwei gewurzelte Paare durch eine Kante, U∨V verbindet sie an einer neuen Wurzel.
|V| heißt ein unveränderter Block mit so vielen Blättern wie V. Eine Hälfte heißt *verändert*, wenn ihre T- und S-Seite verschiedene Bäume sind.

## 1. Übersicht

| | Aussage | Reichweite |
|---|---|---|
| Satz 1 | Änderungszahl als Summe über die Ecken | jeder Baum, jedes Merkmal |
| Satz 2 | Bei u = √3 bleiben von den Vorsprüngen zweier Hälften mindestens 4/9 der Summe übrig | alle Paare, beliebig groß, beliebig umgebaut |
| Satz 3 | Eine erhaltene Aussage der gesuchten Art gibt es genau dann, wenn P⁺ (mit ≥ 0) stimmt | alle Paare |
| Satz 4 | Die Störung selbst ist unbeschränkt. Jede erhaltene Aussage muss sie an den Vorsprung koppeln | schon bei einfachen Nachbartauschen |
| Satz 5 | Vorzeichen in der Zerlegung über große Arme hängen nicht vom Baum ab | jeder Bauplan mit großen Armen |

Ob die Aussagen anderswo stehen, wurde nicht gesucht.

## 2. Änderungszahl als Summe über die Ecken

Die Formel stand schon im Repo: `../versuche/m-stern.md`, Abschnitt 2, Formel (1). Das war hier zuerst übersehen. Als direkter Beweisweg für die Vermutung ist sie gescheitert, siehe `../ecken-summe/BERICHT.md`.

> **Satz 1.** Für jeden gewurzelten binären Baum T mit n Blättern und jedes Merkmal x ist
>
>     3·l(x,T) = n − Σ_{innere Ecken e} u_{L(e)}·u_{R(e)} − u_Wurzel²,
>
> wobei u_L, u_R die Nachrichten der beiden Äste unter e sind.

*Beweis.* Für ein Blatt steht dort 0 = 1 − 1. Kommen Äste mit Nachrichten u₁, u₂ zusammen, kostet das J = 1 bei u₁u₂ = −1, sonst 0, und die neue Nachricht m ist 0 bei u₁ = −u₂, sonst die gemeinsame oder die von 0 verschiedene. In allen neun Fällen ist 3J = u₁² + u₂² − m² − u₁u₂. Induktion. ∎

Die Vermutung heißt damit: Unter allen Bäumen S macht S = T die Summe Σ_{x∈A_k(T)} (Σ_e v_Lv_R + v_Wurzel²) am größten. Das ist eine **Summe von Beiträgen einzelner Ecken von S**. (Ecke für Ecke gilt der Vergleich nicht, siehe `../versuche/kirschen-induktion.md`, Punkt 1 und 2.)

## 3. Vorstufe: der Fall u = √3 für alle Paare

Bei u = √3 ist z = 1, alle Merkmale zählen gleich, und F ist bis auf einen positiven Faktor, der nur von n abhängt,

    K(T,S) = 2^{−n}·H(1) = −E[tW] = ½·E[W²].

(Σ W = 0 und Σ s² = Σ t², weil t und s gleich verteilt sind.) K ist also das, was P⁺ „ganz am Ende“ verlangt, vor der Ableitung, an der die Ungleichung e ≥ δ hängt.
Für U setze **D = E(v − u)²**, **Q = E(v² − u²)²**, p = P(u ≠ 0) = ⅔(1 − (−½)^n). D', Q', p' gehören zu V. K_U = K(U∘|V|), K_V = K(|U|∘V).

> **Satz 2.** Für alle gewurzelten Paare U, V:
> (a) K(U∘V) = K_U + K_V − (DD' + QQ')/16.
> (b) K_U ≥ ⅛·(p'·D + p'(1 − p')·Q), ebenso für V mit p.
> (c) **(4/9)·(K_U + K_V) ≤ K(U∘V) ≤ K_U + K_V.**

*Beweis.* (a) Die Kante kostet J(u,u') = ½(u²u'² − uu'). Gegenüber den zwei einzelnen Umbauten kommt in W genau hinzu

    ΔW = J(v,v') − J(u,v') − J(v,u') + J(u,u') = ½qq' − ½(v − u)(v' − u'),   q = v² − u².

Also K(U∘V) − K_U − K_V = −E[tΔW] mit t = t₁ + t₂ + J(u,u'). Es ist Eq = 0 und E(v − u) = 0, darum fallen t₁ und t₂ weg. Beim Farbtausch in einer Hälfte wechseln u, v das Vorzeichen, die gemischten Terme fallen weg. Es bleibt −¼·E[u(v − u)]·E[u'(v' − u')] − ¼·E[u²q]·E[u'²q']. Wegen Eu² = Ev² und Eu⁴ = Ev⁴ ist E[u(v − u)] = −D/2 und E[u²q] = −Q/2.

(b) In U∘|V| ist W = W₁ + ½(q·u'² − (v − u)·u'), und u' ist unabhängig von der linken Hälfte. Für ein festes Merkmal links ist E[W²] mindestens die Varianz über u'. Mit Eu' = Eu'³ = 0 und Eu'² = p' ist sie ¼(q²·p'(1 − p') + (v − u)²·p').

(c) Rechts: (a). Links: Wegen (a) und (b) genügt

    G = (10/9)·[p'D + pD' + p'(1 − p')Q + p(1 − p)Q'] − DD' − QQ' ≥ 0.

*Schranken für D und Q.* Nachrichten wachsen monoton in jedem x_i, und die x_i sind unabhängig. Nach der Harris-Ungleichung ist E[uv] ≥ Eu·Ev = 0, also **D = 2p − 2E[uv] ≤ 2p**. Aus P(u ≠ 0, v ≠ 0) ≥ 2p − 1 folgt **Q ≤ 2(1 − p)**. Und Q ≤ D, denn (v² − u²)² ≤ (v − u)² für Werte in {1, −1, 0}.
Ist eine Hälfte unverändert, ist D = Q = 0 und nichts zu zeigen. Sonst haben beide mindestens drei Blätter, also liegen p, p' in [5/8, 3/4]. (D,Q) liegt im Viereck mit den Ecken (0,0), (2p,0), (2p,2(1−p)), (2(1−p),2(1−p)). G ist in (D,Q) und in (D',Q') jeweils affin, das Minimum liegt also an einem Paar von Ecken. Das sind 16 Polynome in p, p', höchstens vom Grad 3 je Variable. Eines ist 0 (beide Ecken (0,0)), die übrigen haben auf [5/8, 3/4]² nur positive Bernstein-Koeffizienten (`check.py`, exakt, kleinster Wert 0,0017). ∎

**Was daran neu ist.** Über Größe und Form der Umbauten wird **nichts** vorausgesetzt, auch nicht, dass sie aus kleinen Stellen bestehen. (b) ist genau eine Aussage der gesuchten Art: „Der Vorsprung ist mindestens ein fester Bruchteil der Störung.“
**Was fehlt.** K > 0 ist für T ≠ S ohnehin klar. Für die Vermutung bei großem k braucht man die nächste Ordnung,

    F₀ = −½E[θ²W] − (7/6)E[θW] = 2^{−n}·e·H(1),   θ = t − n/3,

und dort versagt der Schluss in (b): θ ist nach unten unbeschränkt, das bedingte Mittel ist keine Varianz mehr.

## 4. Eine erhaltene Aussage gibt es genau dann, wenn P⁺ stimmt

Der *Zustand* eines gewurzelten Paars sind sieben Reihen: x, y, q, a, b wie in `../viele-tausche/BEWEIS.md`, Abschnitt 5, dazu r_x = Σ z^t W über u = 1 und r_y = Σ z^t W über u = 0 (der *Vorsprung*). Multipliziere ihn mit u^{−n}. Dann ist der Zustand von U∨V bilinear in denen von U und V, und F(U∘V) = Λ(U,V) mit einer festen Bilinearform Λ, unabhängig von den Blattzahlen.

> **Satz 3.** Sei C die Menge aller endlichen Summen Σ c_iU_i von Zuständen mit c_i ≥ 0. Dann enthält C alle Blätter und ist unter ∨ abgeschlossen. Λ ist auf C × C genau dann nichtnegativ (alle Koeffizienten in w ≥ 0), wenn F für alle Paare (T,S) nichtnegativ ist.

*Beweis.* Bilinearität. Jedes Paar (T,S) ist U∘(Blatt), und jedes U∘V ist ein Paar. ∎

Das ist einfach, beantwortet aber die Frage nach dem bilinearen Fall: **Dass zwei veränderte Arme zusammentreffen, schließt lineare Ungleichungen als Aussage nicht aus.** C ist ein konvexer Kegel, lässt sich also (bis auf Abschluss) durch lineare Ungleichungen beschreiben. Kleine Paare, die *jede* solche Aussage ausschließen, wären schon ein Gegenbeispiel zu P⁺. Offen ist nur, ob es eine *einfache* gibt.

## 5. Die Störung allein ist unbeschränkt

> **Satz 4.** Die Störung eines gewurzelten Paars sei x = (P(1,−1), P(1,0), E[θ;(1,−1)], E[θ;(1,0)], E[θ;(0,1)]), Klassen (u,v). Schon für Paare, in denen S aus T durch Nachbartausche an getrennten Stellen entsteht, ist sie unbeschränkt: E[θ;(1,0)] wird beliebig groß, mit Vorzeichen +.

*Beweis.* Weil u und v gleich verteilt sind, ist P(0,1) = P(1,0), und mit den nur von n abhängigen Verteilungen von (u,θ) ist damit alles bestimmt, was für x beim Zusammenfügen zählt. Unverändert heißt x = 0. Sei Ω die Menge aller endlichen Häufungspunkte von x für n → ∞.
Ω ist abgeschlossen und unter der Grenzabbildung von ∨ abgeschlossen. Diese hat die Form x∨y = Mx + My + B(x,y) mit B bilinear. Exakt gerechnet (`unbounded.py`): Für **e = (0,0,0,1,1)** ist Me = ⅔e und B(e,e) = 0. M hat die Eigenwerte ⅔, ⅔, ⅓, ⅓, 0, und für den Zustand z eines einzelnen Tauschs ist (M − ⅔)(M − ⅓)²M·z ein positives Vielfaches von e. Also gilt mit c > 0 und einem Vektor h

    M^k z = (⅔)^k·(k·c·e + h) + O(k·3^{−k}).

*Schritt 1.* Hänge an z erst m große Blöcke (Zustand M^m z ∈ Ω), dann verdopple j-mal: x ↦ x∨x = 2Mx + B(x,x). Solange x klein ist, zählt der lineare Teil, x_j ≈ 2^j·M^{m+j}z. Der Anteil an e ist α_j ≈ c(m + j)(4/3)^j(⅔)^m, der Rest ist um den Faktor 1/(m + j) kleiner.
Genauer (Ergänzung aus dem Prüfurteil, `../pruefungen/pr-107.md`): Schreibe x_j = α_je + β_j. Auch β_j speist in α_{j+1} ein, und das summiert sich über die etwa 1,4·m Schritte zu einem Beitrag von der Größe des Hauptterms. Er ist deshalb eigens zu verfolgen:
- Auf dem Quotienten nach e ist ⅔ ein einfacher Eigenwert von M, die übrigen sind ⅓, ⅓, 0. Es gibt dort also eine Norm mit ‖2M‖ ≤ 4/3. Mit B(e,e) = 0 ist ‖β_{j+1}‖ ≤ (4/3)‖β_j‖(1 + C(|α_j| + ‖β_j‖)).
- Ohne quadratische Terme ist α_j = (4/3)^j(⅔)^m(c(m + j) + O(1)) und β_j = O((4/3)^j(⅔)^m). Die Einspeisung ist darin schon enthalten und positiv.
- Wähle η klein und stoppe beim ersten j mit α_j ≥ η. Solange α_i ≥ (c/2)·m·(4/3)^i(⅔)^m für alle i ≤ j gilt, ist ‖β_i‖ ≤ C'α_i/m, die α_i wachsen je Schritt mindestens um den Faktor 4/3 − C''/m, und Σα_i = O(η). Die quadratischen Terme ändern β_j dann nur um relativ O(η), die Einspeisung in α_j also um O(η)·j·(4/3)^j(⅔)^m, dazu kommt direkt O(η)·(4/3)^j(⅔)^m.
- Für kleines η und großes m bleibt also α_j ≥ (c/2)·m·(4/3)^j(⅔)^m, die Annahme erhält sich bis zum Stopp. Dort ist η ≤ α_j ≤ 2η und ‖β_j‖ = O(η/m).

*Schritt 2.* Für m → ∞ gibt es eine Teilfolge, die gegen α·e mit α ∈ [η, 2η] geht. Also αe ∈ Ω.
*Schritt 3.* Verdoppeln gibt αe ↦ (4/3)αe, beliebig oft. Also liegt (4/3)^j·αe für jedes j in Ω, und die vierte Zahl, E[θ;(1,0)], wächst mit Vorzeichen + über jede Grenze. ∎

**In Zahlen** (`unbounded.py`): Mit 240 Blöcken und 342 Verdopplungen ist P(1,0) = 0,055 und E[θ;(1,0)] = 2,17. Unter der Bedingung (u,v) = (1,0) liegt θ im Mittel bei 39. Das Wachstum ist sehr langsam, etwa wie der Logarithmus der Blattzahl. Gezielte Suchen mit einigen tausend Blättern sehen es kaum. Die Notiz in Pull Request 102, dass alle erreichten Zustände beschränkt blieben, trifft auf diese Bäume nicht zu. Dessen Sätze sind davon nicht berührt, denn sie verlangen Abstand zwischen den Verzweigungen.

**Folgerung für die gesuchte Aussage.** Die Störung I(U,V) bei F₀ enthält den Term −2·E[θ;(1,0)]·(P'(1,−1) + P'(1,0)) (aus Satz 4 in Pull Request 102, nur behauptet). Er wird entlang der Familie beliebig negativ. Der Vorsprung wächst dort viel schneller, etwa wie 0,0219 mal die Zahl der Tausche. Das ist nur gerechnet, und zwar vom Prüfer (`../pruefungen/pr-107/theorem4.py`), nicht bewiesen. Darum gilt:
- Einen beschränkten Bereich, der die Störungen einfacher Tausche enthält und unter ∨ abgeschlossen ist, gibt es nicht. Das erklärt, warum die Kasten- und Puffersuchen für dichte Verzweigungen nicht aufgehen konnten, sobald sie den Zustand für sich beschränken.
- Übrig bleiben Aussagen, die Störung und Vorsprung koppeln, etwa in der Form **Störung ≤ Konstante + Konstante · Vorsprung.**

## 6. Der Kandidat „fester Bruchteil“ über u = √3 hinaus

Satz 2 (c) legt nahe: F(U∘V) ≥ κ·(F(U∘|V|) + F(|U|∘V)). Mit κ = ½ ist das die Aussage W aus `../versuche/kirschen-induktion.md`, für P⁺ statt für festes k. Kleinster Quotient über **alle** Paare zweier veränderter Hälften (`ratios.py`, Gleitkomma):

| Blätter je Hälfte | F₀ (u = √3) | w¹ | w² | w³ | w⁵ | w¹⁰ | w⁴⁰ |
|---|---|---|---|---|---|---|---|
| 3 + 3 | 0,792 | 0,875 | 0,844 | 0,830 | 0,816 | 0,805 | 0,795 |
| 4 + 4 | 0,688 | 0,688 | 0,688 | 0,688 | 0,688 | 0,688 | 0,688 |
| 5 + 5 | 0,662 | 0,567 | 0,656 | 0,665 | 0,668 | 0,667 | 0,664 |
| 6 + 6 | 0,611 | **0,479** | 0,604 | 0,604 | 0,607 | 0,609 | 0,611 |
| 7 + 7 | 0,612 | 0,414 | 0,594 | 0,606 | 0,611 | 0,613 | 0,612 |

- **P⁺-Fassung mit κ = ½: widerlegt durch Rechnung.** T-Hälfte ((((a,f),e),d),c),b), S-Hälfte dieselbe Raupe in umgekehrter Reihenfolge, beide Hälften gleich, n = 12. Exakt: Quotient 23/48 bei w¹ (`ratios.py reversed`). Für W selbst ist das kein Gegenbeispiel, denn dort steht bei k = 2, n = 12 die Summe aus dem w¹- und dem dreifachen w⁰-Koeffizienten.
- **Vermutlich gibt es auch kein festes κ > 0 für alle Ordnungen.** Bei diesen umgedrehten Raupen fällt der Quotient bei w¹ bis 0,185 (16 Blätter je Hälfte), ungefähr wie 3 durch die Blattzahl. Die Koeffizienten selbst bleiben positiv.
- **Für F₀ hält κ = ½ bisher** und bliebe bei umgedrehten Raupen bei etwa 0,594 stehen. **Vermutet, offen:** F₀(U∘V) ≥ ½(F₀(U∘|V|) + F₀(|U|∘V)) für alle veränderten U, V.

**Was dieser Kandidat brächte.** Die Ungleichung e ≥ 0 wäre für jedes Paar, das an einer gemeinsamen Kante auf beiden Seiten verändert ist, auf Paare zurückgeführt, bei denen jede gemeinsame Kante auf mindestens einer Seite nur einen Block hat. Diese Restklasse ist dieselbe wie bei W und enthält beliebig große Umbauten ohne gemeinsame Kante. Für diese hilft Zusammenfügen grundsätzlich nicht, weil sie nicht aus kleineren gewurzelten Paaren entstehen. **Hier liegt die eigentliche Schwierigkeit.**

## 7. Vorzeichen, die nicht vom Baum abhängen

Betrachte einen Bauplan über m Armen, deren Nachrichten u_i unabhängig, farbsymmetrisch und mit P(u_i = 0) = ⅓ verteilt sind (Grenzfall großer Blöcke). Setze h_i = u_i² − ⅔. Dann bilden 1, u_i, h_i eine orthogonale Basis je Arm.

> **Satz 5.** Entwickle die Wurzelnachricht u und h = u² − ⅔ in Produkte dieser Basis. Ein Produkt mit α Faktoren u_i und β Faktoren h_i hat in u das Vorzeichen (−1)^{β+(α−1)/2} und in h das Vorzeichen (−1)^{β+α/2+1}, **für jeden Baum über den Armen**, sofern der Koeffizient nicht 0 ist.

*Beweis.* Für zwei Arme rechnet man nach: u = ⅔(u₁ + u₂) − ½(u₁h₂ + h₁u₂), h = −(3/2)h₁h₂ + ½u₁u₂. Für Teilbäume setzt man ein. Alle vier Produktarten passen: u₁h₂ mit Vorfaktor −½ hat (−1)^{1+β₁+(α₁−1)/2+β₂+α₂/2+1} = (−1)^{β+(α−1)/2}, ebenso h₁u₂. h₁h₂ mit −3/2 hat (−1)^{1+β+α/2+2} = (−1)^{β+α/2+1}. u₁u₂ mit ½ hat (−1)^{β+(α−2)/2} = (−1)^{β+α/2+1}. Weil die Produkte verschieden sind, hebt sich nichts weg. ∎

**Folge.** Sind die Arme eines beliebigen Umbaus veränderte große Äste mit E[u_iv_i] ≥ 0 und E[h_i(u)h_i(v)] ≥ 0, so gelten beide Ungleichungen auch für das ganze Paar, egal wie T und S die Arme verbinden: Beide Mittel sind Summen von Produkten gleicher Vorzeichen. Für kleine Blöcke stimmt das bei h nicht (schon bei drei Blättern ist das Mittel negativ), bei u gilt es immer (Harris).

Das ist der einzige gefundene Hebel, der Umbauten *ohne* gemeinsame Kante zugleich erfasst. Ob er für F₀ etwas bringt, ist offen. Auch die Summe Σ_e u_Lu_R + u² aus Satz 1, über die Ecken des Bauplans, hat in dieser Entwicklung nur Vorzeichen, die nicht vom Baum abhängen (gleiche Rechnung).

## 8. Nachrechnen

Python 3 mit numpy.
```
cd zusammenfuegen
python3 check.py 6             # 5 Sekunden, letzte Zeile ALL OK
python3 unbounded.py           # Satz 4
python3 ratios.py reversed 16  # exakt
python3 ratios.py all 7        # Gleitkomma, einige Minuten
```
`check.py` prüft Satz 1 an allen 11.465 Bäumen bis 7 Blätter, Satz 2 an allen 1.085.232 Paaren zweier veränderter Hälften bis 6 Blätter (exakt), Satz 5 an allen 1.069 Bäumen bis 6 Arme, und die Verbindungsformeln gegen direktes Auszählen. Alle Programme stammen aus derselben Sitzung.

## 9. Was ein Prüfer besonders ansehen sollte

1. Satz 2 (a): Welche Terme beim Farbtausch wegfallen, und E[t₁·qq'] = E[t₁q]·Eq' = 0.
2. Satz 2 (b): K_U gehört zu einem unveränderten Block, u' ist dort in T und S dieselbe Nachricht.
3. Satz 2 (c): das Viereck für (D,Q) und dass p ∈ [5/8, 3/4] ab drei Blättern gilt.
4. Satz 4: die Fehlerabschätzung in Schritt 1 und dass Ω unter ∨ abgeschlossen ist. Der Zustand z ist hier ein Tausch zwischen großen Blöcken, damit er in Ω liegt.
5. Satz 5: Heben sich beim Einsetzen wirklich keine Koeffizienten weg?
