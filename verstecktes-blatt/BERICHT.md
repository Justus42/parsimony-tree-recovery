# Kirschenschritt J★ mit umgewichteten Vorsprüngen: die naheliegende Familie ist falsch

Stand 23.12.2026, Claude Opus 5.5, Beweiser, erster Auftrag der Runde 10 (übernommen nach Sicherheitsfiltern bei Opus 5.6).
**J★ ist nicht bewiesen, die Vermutung auch nicht, auch für kein neues Paar.** Kein Mathematiker hat geprüft, niemand hat gegengelesen, nichts steht in Lean.
Formel (1), (2) und Lemma 3 sind kurze Handbeweise und exakt nachgerechnet, sonst ist alles Rechnung mit ganzen Zahlen.
Auftrag: J★ beweisen (`../jede-kirsche/BERICHT.md`), vor allem über eine stärkere Induktionsannahme, die die umgewichteten Vorsprünge mitführt, an denen frühere Versuche hängen blieben.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| Formel (1) | Gewinn von J★ an einer Kirsche von T = W₁ + Pos. W₁ ist ein Vorsprung des kleineren Paars mit einem **versteckten Blatt**, Pos hängt nur von den Lagen von i und j ab | behauptet (drei Zeilen), 152 von 152 Fällen exakt nachgerechnet |
| Formel (2) | Ist {i,j} in beiden Bäumen eine Kirsche, ist Pos ein reiner Vergleich zweier Kanten (keine Färbung von S geht sonst ein) | behauptet, 39 von 39 Fällen nachgerechnet |
| Lemma 3 | Vorsprünge mit r versteckten Blättern gehen unter dem Kirschenschritt **genau** in Vorsprünge mit r und r + 1 versteckten Blättern über, Bereich bleibt erhalten, übrig ist nur ein Lageterm | behauptet (Handbeweis), 38 von 38 Fällen nachgerechnet |
| H₀: Vorsprung nur über Färbungen, bei denen eine Kante von T frei ist | ≥ 0 im Bereich | **widerlegt**, n = 7, rund 30 % aller Fälle |
| H₁: W₁ ≥ 0 (ein verstecktes Blatt) | ≥ 0 im Bereich | **widerlegt**, Ausnahmen bei m = 7, 8, 9 sichtbaren Blättern: 2, 4, 54 |
| H₂: zwei versteckte Blätter | ≥ 0 im Bereich | **widerlegt**, m = 5, unterster Koeffizient negativ, durch keinen Bereich zu retten |
| Zerlegung für eine passende Kirsche: W₁ ≥ 0 **und** Pos ≥ 0 | | kein Gegenbeispiel: alle Paare n = 7, 8, 9 exakt, knappe Paare n = 13, 15, 20, 22 |
| J★ | | offen |

**Ergebnis in einem Satz:** Die Induktionsannahme, die umgewichtete Vorsprünge mitführt, lässt sich exakt aufschreiben und schließt sich unter dem Kirschenschritt, aber ihre Glieder sind schon auf der zweiten Stufe nicht mehr ≥ 0. Dieser Weg trägt also nicht.

## 1. Bezeichnungen

Wie in `../jede-kirsche/BERICHT.md`: t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t(s − t) über alle 2ⁿ Färbungen, A(T,S; k,a) = [z^k](1+2z)^a·Δ(T,S).
**Bereich** heißt n + 2a ≥ 3k + 3, k ≥ 1, a ≥ 0. J★ für die Kirsche {i,j} von T heißt: der *Gewinn*

    J = Δ(T,S) − (1+2z)·Δ(T°,S°),     T° = T − ij,  S° = S − ij,

hat im Bereich [z^k](1+2z)^a·J ≥ 0.

y ist eine Färbung der Blätter außer i, j, t° = l(y,T°), s° = l(y,S°), d(y) = s° − t°. Die Kirsche hängt in T° an der Kante e.
σ_e(y) ∈ {+, −, ∗} sagt, welche Farbe ein Blatt an e kostenlos hat. ∗ heißt *frei*: beide Farben kosten nichts. Ebenso ρ_f(y) für eine Kante f von S°.
Entfernen eines Blatts heißt dasselbe wie das Minimum über seine Farbe: l(y, S − i) = min_c l((y,c), S).

## 2. Formel (1): Gewinn = versteckter Vorsprung + Lageterm

> **Formel (1).** Für jede Kirsche {i,j} von T ist J = W₁ + Pos mit
>
>     W₁ = Σ_y z^{t°(y)} · ( z + (1−z)·[σ_e(y) = ∗] ) · d(y),
>     Pos = Σ_x z^{t(x)} · ( ε_S(x) − ε_T(x) ),   ε_S(x) = s(x) − s°(y),  ε_T(x) = t(x) − t°(y).

*Beweis.* Schreibe s − t = d(y) + ε_S − ε_T. Der Teil mit ε ist Pos. Im Teil mit d summiert man über die Farben c_i, c_j: Gleiche Farbe c kostet in T zusätzlich 1 genau dann, wenn e die Gegenfarbe verlangt, verschiedene Farben kosten 1. Also ist Σ_{c_i,c_j} z^{t(x)} = z^{t°}(2 + 2z) bei σ_e = ∗ und z^{t°}(1 + 3z) sonst, das ist z^{t°}((1+2z) + z + (1−z)[σ_e = ∗]). Der Anteil (1+2z) gibt (1+2z)Δ(T°,S°), der Rest W₁. ∎

Nachgerechnet: `verify.py`, 152 von 152 Paaren mit Kirsche, n = 7 bis 10, alle Färbungen, Pos direkt aus der Definition (`ergebnisse/verify.txt`).

**Was die Teile bedeuten.**
- W₁ hängt nur von T°, S° und der Kante e ab, **nicht** von den Lagen von i und j in S. Es ist der Vorsprung von T° gegen S°, wenn T ein zusätzliches Blatt p an e hat, das S nicht sieht: W₁ = A_p − Δ(T°,S°) mit A_p = Σ_{y,c} z^{l((y,c), T°+p)}·d(y). Das ist genau der „umgewichtete Vorsprung“ aus `../kirsche-von-s/BERICHT.md`, Abschnitt 6, und `../jede-kirsche/BERICHT.md`, Abschnitt 5, hier für Kirschen von T und in geschlossener Form.
- Σ_y z^{t°}[σ_e = ∗] hängt nicht von der Form von T° ab (aus N_{m+1} = (1+z)N_m + (1−z)·Σ_y z^{t°}[σ_e = ∗], N_m die formunabhängige Längenverteilung). Deshalb heißt W₁ ≥ 0: **T° ist der sparsamste Baum für die Gewichte z^{t°}·(z + (1−z)[σ_e = ∗])**, eine Aussage von derselben Art wie die Vermutung, mit anderem Gewicht.
- Pos hängt von S nur über die Kosten von i und j in S ab. Pos ≥ 0 heißt: Mit den Gewichten von T kosten i und j in S mindestens so viel wie in T. Der zweite Teil von Pos, Σ z^t ε_T, hängt nicht von der Form ab.
- Der Bereich: W₁ trägt im Bereich n + 2a ≥ 3k + 3, also für m = n − 2 sichtbare Blätter m + 2a ≥ 3k + 1.

## 3. Formel (2): bei einer gemeinsamen Kirsche

> **Formel (2).** Ist {i,j} auch in S eine Kirsche, hängt sie in S° an f, dann ist
>
>     Pos = P(e,f) = Σ_y z^{t°(y)} · π(σ_e(y), ρ_f(y)),
>     π(∗,∗) = 0,  π(∗,r) = 1,  π(r,∗) = −z,  π(r,r) = 0,  π(r,−r) = 1 − z.

*Beweis.* Verschiedene Farben kosten in beiden Bäumen 1 und fallen weg. Bei gleicher Farbe c ist ε_S = [ρ_f = −c], ε_T = [σ_e = −c], Gewicht z^{t° + [σ_e = −c]}. Die fünf Fälle ausrechnen. ∎ (`verify.py`, 39 von 39 Fällen.)

Bei gemeinsamen Kirschen ist J★ dasselbe wie M★ (`../mstern-blatt/BERICHT.md`, Abschnitt 1). Formel (2) ist dort die Zerlegung des Gewinns von M★ in W₁ und den Lageterm P. Die knappsten bekannten Fälle von J★ sind gemeinsame Kirschen. Dort ist also P(e,f) gegen W₁ abzuwägen, und P(e,f) vergleicht nur, wie oft die Kante e von T° und die Kante f von S° frei sind, gewichtet mit T°.

## 4. Lemma 3: die Familie mit versteckten Blättern

Das legt die Induktionsannahme nahe, nach der der Auftrag fragt. T' sei ein Baum auf X ∪ H (H die *versteckten* Blätter), S ein Baum auf X, und für Z ⊆ H

    A_Z(T',S) = Σ_{x auf X∪Z} z^{l(x, T'|X∪Z)} · ( l(x|X, S) − l(x|X, T'|X) ),
    W_H(T',S) = Σ_{Z⊆H} (−1)^{|H∖Z|} · A_Z(T',S).

Für H = ∅ ist W = Δ(T,S), für H = {p} ist W = W₁ aus Formel (1).

> **Lemma 3.** Ist {i,j} ⊆ X eine Kirsche von T', und entsteht T'' aus T' − j, indem man i versteckt, dann ist
>
>     W_H(T',S) − (1+2z)·W_H(T'−ij, S−ij) = W_{H∪{i}}(T'', S−ij) + Pos_H,
>
> mit Pos_H = Σ_{Z⊆H} (−1)^{|H∖Z|} Σ_x z^{l(x,T'|X∪Z)}·(ε_S − ε_T) wie in Formel (1).

*Beweis.* Für jedes Z wie in Formel (1): {i,j} ist auch in T'|X∪Z eine Kirsche, also A_Z(T',S) = 2z·A_Z(T'−ij, S−ij) + A_{Z∪{i}}(T'', S−ij) + (Glied von Pos_H zu Z), denn die Farben mit c_i ≠ c_j geben 2z, die mit c_i = c_j zählen i wie ein Blatt an der Stelle der Kirsche. Nach Definition ist W_{H∪{i}}(T'', S−ij) = Σ_{Z⊆H} (−1)^{|H∖Z|}(A_{Z∪{i}}(T'', S−ij) − A_Z(T'', S−ij)), und A_Z(T'', S−ij) = A_Z(T'−ij, S−ij), weil i dort nicht vorkommt. Mit den Vorzeichen über Z aufsummieren gibt W_H(T',S) = 2z·W_H(T'−ij,S−ij) + W_{H∪{i}}(T'',S−ij) + W_H(T'−ij,S−ij) + Pos_H. ∎ (`verify_lemma3.py`: 38 von 38 Zufallsfällen mit r = 1 und 2, n = 7 und 8, eigene Fitch-Rechnung, Pos_H aus der Definition.)

**Der Bereich passt genau.** Verlangt man von W_H, mit m = |X| sichtbaren und r = |H| versteckten Blättern,

    [z^k](1+2z)^a·W_H ≥ 0   für   m + 2a ≥ 3k + 3 − 2r,                                        (H_r)

dann liegen beide Glieder rechts wieder im Bereich: (m − 2) + 2(a + 1) für W_H(T'−ij, ·) und (m − 2) + 2a ≥ 3k + 3 − 2(r + 1) für W_{H∪{i}}. Für r = 0 ist (H_r) die Aussage P★, aus der die Vermutung folgt.

**Folge.** Gälte (H_r) für alle r, und gäbe es in jedem Paar eine Kirsche mit Pos_H ≥ 0, dann folgten J★ und die ganze Vermutung durch Induktion nach m. Die umgewichteten Vorsprünge würden einfach mitgeführt, und übrig bliebe nur der Lageterm. **Aber (H_r) ist falsch**, siehe Abschnitt 5.

## 5. Rechnung zu den Kandidatinnen

Alle Zahlen exakt mit ganzen Zahlen, jede Form von T, alle S, die zwei kleinsten erlaubten a, alle k bis n + 1.

| Kandidatin | Programm | Ergebnis |
|---|---|---|
| H₀: Σ_y z^{t}·[σ_e = ∗]·(s − t) ≥ 0 im Bereich, ebenso mit [σ_e ≠ ∗] | `h1.py` | **falsch**: n = 7 in 13.580 von 45.228 Fällen (13.562 mit freiem e, 18 mit nicht freiem), n = 8 in 352.081 von 1.163.882 |
| H₁ (ein verstecktes Blatt, also W₁ ≥ 0) | `w1fail.py`, `fam.py` | **falsch**: m = 6 kein Fall, m = 7: 2, m = 8: 4, m = 9: 54 von 13 Mio. (T, e, S) |
| H₂ (zwei versteckte Blätter) | `fam.py`, `verify_r2.py` | **falsch**: m = 5 in 64 von 420 Fällen, m = 6 in 1.461 von 10.995 |
| A_Z ≥ 0 ohne Vorzeichen-Summe, \|Z\| = 1 | `az.py` | kein Fall bei n = 7, 8 |
| ebenso \|Z\| = 2 | `az.py` | **falsch**: 12 von 588 (n = 7), 37 von 11.648 (n = 8) |

**Gegenprobe.** Dieselben Programme finden keinen Verstoß gegen J★ und M★ selbst (Spalten J_G, M_G in `ergebnisse/exist_*.txt`), und Formel (1) ist mit einer zweiten, schlichten Rechnung bestätigt (`verify.py`).

**H₁, kleinstes Beispiel** (m = 7): T° = ((((0,3),(4,6)),5),(1,2)), das versteckte Blatt hängt zwischen ((0,3),(4,6)) und 5, S° = ((((0,3),5),(4,6)),(1,2)). S° entsteht durch einen Nachbartausch genau an dieser Kante. W₁ = 2z − 2z² = Δ(T°,S°), und bei k = 2, a = 0 (7 ≥ 3·2 + 1) ist der Wert −2.
Bei m = 9 etwa T° = ((((((0,3),(4,8)),5),6),7),(1,2)) mit verstecktem Blatt zwischen ((0,3),(4,8)) und 5, S° = ((((((0,3),5),(4,8)),6),7),(1,2)): W₁ = 2z + 6z² − 8z³, bei k = 4, a = 2 der Wert −8. In allen Ausnahmen, die ich angesehen habe, sitzt das versteckte Blatt an einer Kante von T°, die S° nicht hat. T° und S° bestehen dabei aus vier bis sechs gemeinsamen Teilbäumen (m = 9: 12-mal vier, 40-mal fünf, 2-mal sechs, `ergebnisse/w1fail_*.txt`). Ihre Zahl wächst mit m. Für J★ selbst sind das keine Gegenbeispiele, dort fängt Pos sie auf oder eine andere Kirsche passt.

**H₂, Beispiel** (`verify_r2.py`, eigene schlichte Fitch-Rechnung): T' = ((((((0,3),4),5),6),(1,2)), versteckt sind 0 und 1, S = (2,(3,((4,5),6))). Dann ist W = −2z² + 2z³. Der unterste Koeffizient ist negativ, also ist [z²](1+2z)^a·W = −2 für **jedes** a. Kein Bereich rettet H₂, und Lemma 3 braucht H₂ an genau dieser Stelle mit positivem Vorzeichen.

**Deutung.** Ein verstecktes Blatt wirkt wie ein Faktor zwischen z und 1, das bleibt harmlos. Zwei versteckte Blätter wirken über die Vorzeichen-Summe wie −z²·(Vorsprung), sobald beide Kanten zugleich frei sein müssen. Die Induktionsannahme müsste diese Glieder mit falschem Vorzeichen mitführen.

## 6. Was bleibt: die Zerlegung mit Wahl der Kirsche

`exist.py` prüft für jedes Paar, ob es eine Kirsche von T gibt, bei der beide Teile aus Formel (1) im Bereich ≥ 0 sind, und ebenso ein Blatt für die Zerlegung von M★ (W₁ + P):

| n | Paare | J★ verletzt | W₁ < 0 | Pos < 0 | Paare ohne Kirsche mit W₁ ≥ 0 und Pos ≥ 0 | Paare ohne Blatt dafür (M★) |
|---|---|---|---|---|---|---|
| 7 | 1.888 | 0 | 0 | 0 | 0 | 0 |
| 8 | 41.576 | 0 | 0 | 20 | 0 | 0 |
| 9 | 810.804 | 0 | 286 | 432 | **0** | **0** |

(W₁ < 0 und Pos < 0 zählen Paar und Kirsche.) An den knappen Paaren (`tight.py`, jede Kirsche von T, k ≤ 9, drei Werte von a):

| Paar | Herkunft | Kirschen | J★, W₁, Pos | kleinster Anteil Pos am Wert |
|---|---|---|---|---|
| n = 13 | `../jede-kirsche/`, Abschnitt 5 | {3,8}, {6,9} | alle ≥ 0 | 0,11 |
| n = 15 | `../jede-kirsche-gegensuche/`, Abschnitt 3 | {0,1}, {7,8}, {11,13} | alle ≥ 0 | 0,054 bei {0,1}, k = 8 |
| n = 20 | Gegenbeispiel zu V | {0,1}, {2,3} | alle ≥ 0 | 0,0625 |
| n = 22 | Gegenbeispiel zu J_S | {0,1}, {2,3} | alle ≥ 0 | 0,19 |
| n = 33 | Gegenbeispiel zu N | nicht gerechnet (2³³ Färbungen) | | |

Beim Paar mit 33 Blättern sind T und S ein Nachbartausch aus vier gemeinsamen Teilbäumen a, b, c, d mit den Kirschen a und c. Entfernt man a, sind T° und S° gleich, also W₁ = 0 und Pos = J = Δ(T,S) > 0. Die übrigen Kirschen liegen in gemeinsamen Teilbäumen mit mindestens drei Blättern, dort ist J★ der triviale Fall aus `../jede-kirsche/BERICHT.md`, Abschnitt 2. W₁ und Pos einzeln habe ich dort nicht gerechnet.

**Einordnung.** „Es gibt eine Kirsche mit W₁ ≥ 0 und Pos ≥ 0“ verlangt mehr als J★ für eine Kirsche. Es ist nur dann nützlich, wenn man W₁ ≥ 0 und Pos ≥ 0 getrennt beweisen kann. W₁ ≥ 0 lässt sich nach Abschnitt 5 nicht in einer Familie mitführen. Ich halte die Zerlegung daher nur als Beobachtung fest.

## 7. Empfehlung

1. **Den Weg „umgewichtete Vorsprünge mitführen“ nicht weiter verfolgen**, jedenfalls nicht in der Form mit versteckten Blättern. Lemma 3 zeigt, dass genau diese Glieder entstehen, und Abschnitt 5, dass sie schon ab zwei versteckten Blättern das Vorzeichen wechseln.
2. Falls jemand weitermacht: Die Ausnahmen von H₁ haben alle dieselbe Bauart (verstecktes Blatt an einer Kante, an der T° und S° sich unterscheiden). Eine Fassung von H₁, die solche Kanten ausnimmt, wäre die nächste Kandidatin. Sie schließt sich aber unter Lemma 3 nicht, weil H₂ falsch bleibt.
3. Formel (2) macht bei gemeinsamen Kirschen den Lageterm zu einem Vergleich zweier Kanten ohne weitere Abhängigkeit von S. Wer M★ angreift, hat damit eine kurze, exakte Ausgangsformel.

## 8. Wiederholen

```
cd verstecktes-blatt                          # Python 3 mit numpy, keine weiteren Pakete
python3 verify.py ; python3 verify_lemma3.py ; python3 verify_r2.py   # Formel (1), (2), Lemma 3, Beispiel zu H2, unter 1 s
for n in 13 15 20 22; do python3 tight.py $n 9; done   # knappe Paare, Sekunden
python3 exist.py 7 ; python3 exist.py 8       # Abschnitt 6, n = 9 etwa 4 min
python3 w1fail.py 7 ; python3 w1fail.py 8     # H1, m = 9 etwa 5 min
python3 fam.py 6 1 ; python3 fam.py 5 2 ; python3 fam.py 6 2    # H1, H2
python3 h1.py 7 3 ; python3 az.py 7 3 3 ; python3 split.py 7     # H0, A_Z, Zerlegung von M*
```

Ausgaben in `ergebnisse/`. `lib.py` ist eine unveränderte Kopie von `../kirsche-von-s/lib.py` (Pull Request 155). `verify_r2.py` und `verify_lemma3.py` rechnen Fitch unabhängig von `lib.py`.

**KI-Nutzung:** Text, Beweise und Programme stammen von Claude Opus 5.5, kein Mathematiker hat geprüft. **Quellen:** nur die genannten Ordner dieses Repos. Ob Formel (1) oder Lemma 3 anderswo stehen, wurde nicht gesucht. Aus dem Repo von Pomirleanu wurde nichts benutzt.
