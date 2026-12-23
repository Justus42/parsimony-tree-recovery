# Die Änderungszahl als Summe über die Ecken, für jedes feste k

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. **Kein Beweis der Vermutung, für kein neues Paar.** Kein Mathematiker hat geprüft.
Auftrag: die Eckenformel direkt in die Vermutung einsetzen und an Paaren ohne gemeinsamen Schnitt nachsehen, ob die Beiträge der Ecken schon das richtige Vorzeichen haben oder sich einfach paaren lassen.

| | Ergebnis | Status |
|---|---|---|
| Abschnitt 1 | Umschreibung für jedes k: 3E ist eine Summe von „Fehlbeträgen“ der Ecken von S | behauptet (Handbeweis) |
| Regel 1: jede Ecke für sich | falsch ab (n, k) = (6, 1), auch wenn man die Wurzel frei wählt | widerlegt durch Rechnung |
| Regel 2: Ecken der Größe nach paaren | stimmt für alle Paare ohne gemeinsamen Schnitt bis n = 9 (mit passender Wurzel), falsch bei (10, 2) und (11, 1), bei (11, 1) für jede Wurzelwahl | widerlegt durch Rechnung |
| Regel 3: ganze Teilbäume, beliebige Paare | falsch bei (15, 4), **mit jeder Korrektur, die nur von der gesendeten Nachricht abhängt** | widerlegt durch Rechnung |
| Vermutung A′ (`../ohne-gemeinsamen-schnitt/`) | falsch bei (21, 6), Nebenbefund in Abschnitt 5 | widerlegt durch Rechnung |
| Regel 3 ohne gemeinsamen Schnitt | kein Gegenbeispiel, alle Paare bis n = 9, Suche bis n = 21 | vermutet |

„Widerlegt durch Rechnung“ heißt: Die Beispiele sind mit zwei Programmen derselben Sitzung gezählt. Der Schriftführer hat danach die Beispiele zu (6, 1), (10, 2), (11, 1), (15, 4) und (21, 6) mit eigenem Programm nachgezählt, mit denselben Zahlen, und den Beweis in Abschnitt 1 nachvollzogen. Die Zählung aller Paare bis n = 9 und die Suche zu Vermutung K hat er nicht wiederholt.

**Woher die Formel kommt.** Sie steht schon im Repo: `../versuche/m-stern.md`, Abschnitt 2, Formel (1), und wird in `../ohne-gemeinsamen-schnitt/BERICHT.md`, Abschnitt 4, benutzt. **Satz 1 in `../zusammenfuegen/BEWEIS.md` ist dieselbe Formel noch einmal, das hatte ich dort übersehen.**
Außerhalb des Repos fand eine kurze Suche (drei Anfragen) keine Quelle. MathSciNet und Google Scholar wurden nicht durchsucht. Der Beweis ist eine Zeile, sie kann also gut irgendwo stehen.

## 1. Einsetzen für festes k

**Bezeichnungen.** A = A_k(T), E = Σ_{x∈A} (l(x,S) − k). T gewinnt genau bei E > 0. Nachrichten sind 1, −1 oder 0 (unentschieden). *Schnitt* = Kante mit mindestens zwei Blättern auf jeder Seite.

Wurzle den Baum an einem Blatt ℓ. Er hat dann n − 2 innere Ecken. An jeder kommen von unten zwei Nachrichten u, u' an. Bei ℓ trifft die Nachricht m des ganzen Rests auf die Farbe x_ℓ. Setze g = 1 bei Übereinstimmung, 0 bei m = 0, −2 bei Widerspruch. Dann ist für jeden Baum und jedes Merkmal

    3·l(x,S) = n − 1 − Σ_{innere Ecken v} u_v·u'_v − g.        (1)

*Beweis.* Formel aus `m-stern.md` für den Rest mit n − 1 Blättern: 3l = n − 1 − Σ uu' − m². Dazu kommt 3 bei Widerspruch. Und m² − 3·[Widerspruch] = g in allen drei Fällen. ∎

Der *Beitrag* einer Ecke v von S ist β_v = Σ_{x∈A} u_v u'_v, der Beitrag der Wurzel ist β_ℓ = Σ_{x∈A} g. Der *Eigenwert* ω_v ist derselbe Beitrag, wenn man über A_k(S) statt über A_k(T) summiert.

> **(2)** 3E = Σ_v (ω_v − β_v), Summe über die n − 2 inneren Ecken und die Wurzel. Der Eigenwert ω_v hängt nur von den Größen der beiden Äste unter v ab (und von n, k), nicht vom Baum.

*Beweis.* (1) über A summieren gibt Σβ = |A|(n − 1) − 3Σ_A l(x,S). Über A_k(S) summieren gibt Σω = |A_k(S)|(n − 1 − 3k), und |A_k(S)| = |A|. Zum Zusatz: Wie viele Färbungen eines Asts mit j Änderungen welche Nachricht senden, hängt nur von der Blattzahl des Asts ab (Rekursion über die Blattzahl, bekannt). ∎

Die Vermutung heißt also: **Die Fehlbeträge ω_v − β_v aller Ecken von S sind zusammen positiv.** Das gilt für jedes S, auch mit gemeinsamen Schnitten. Weil Σω_v für alle Bäume gleich ist, darf man S auch mit den Ecken von T vergleichen.

## 2. Regel 1: jede Ecke für sich. Falsch, kleinstes Beispiel n = 6

| n, k | Paare ohne gemeinsamen Schnitt | davon: eine Ecke negativ bei mindestens einer Wurzel ℓ | davon: eine Ecke negativ bei **jeder** Wurzel ℓ |
|---|---|---|---|
| 6, 1 | 142 | 142 | 50 |
| 7, 1 | 1.358 | 1.358 | 334 |
| 8, 1 | 30.410 | 30.334 | 9.198 |
| 9, 1 | 613.470 | 612.710 | 166.994 |
| 9, 2 | 613.470 | 613.470 | 214.562 |

(T: ein Baum je Form, S: alle beschrifteten Bäume.) n = 6 ist die kleinste Blattzahl im Bereich n ≥ 3k + 3, kleiner geht es nicht.

**Beispiel (6, 1).** T = (0,((((1,5),4),3),2)), S = (0,((1,3),(2,(4,5)))), |A| = 18, E = 6. Gewurzelt an Blatt 0:

| Ecke von S (Größen der Äste) | (1,3): 1, 1 | (4,5): 1, 1 | (2,(4,5)): 1, 2 | oberste: 2, 3 | Wurzel |
|---|---|---|---|---|---|
| Eigenwert ω | 10 | 10 | 6 | 2 | 8 |
| Beitrag β | 2 | 6 | 0 | **6** | 4 |
| Fehlbetrag | 8 | 4 | 6 | **−4** | 4 |

Summe 18 = 3E. An der obersten Ecke ist das Vorzeichen falsch. Für die fünf anderen Wurzeln steht die Tabelle in `ergebnisse/check.txt`, jedes Mal ist mindestens eine Ecke falsch.
*Warum:* Senden die unteren Ecken von S öfter „unentschieden“ oder schwächer verteilte Nachrichten, ändert das auch, was oben ankommt. Unten verliert S, oben holt es einen Teil zurück.

## 3. Regel 2: Ecken der Größe nach paaren. Falsch ab n = 10

*Regel:* Sortiere die n − 1 Beiträge von S und die von T, beide an demselben Blatt ℓ gewurzelt. Der i-te von S ist höchstens der i-te von T. Das ist genau dann erfüllt, wenn man die Ecken von S und T **irgendwie** so paaren kann, dass jede Ecke von S gegen ihre Partnerin verliert.
Scheitert sie, gibt es zu dieser Wurzel also überhaupt keine solche Paarung, auch keine kompliziertere.

- **Bis n = 9 gilt sie für alle Paare ohne gemeinsamen Schnitt im Bereich, wenn man ℓ passend wählt.** Für jede Wahl von ℓ gilt sie schon bei (7, 1) nicht (24 von 1.358 Paaren).
- **Falsch bei (10, 2) für alle zehn Wurzeln:** T = (((((((((2,0),6),4),8),1),5),9),7),3), S = (((9,((0,((4,1),2)),6)),3),(7,(8,5))), E = 86. Wurzel 0:
  T: 56, 56, 64, 64, 64, 64, 64, 64, **92**, dagegen S: 2, 12, 12, 34, 36, 36, 52, **70, 76**. Die zweitgrößte Ecke von S (70) schlägt die zweitgrößte von T (64).
- **Falsch bei (11, 1) für alle elf Wurzeln**, Beispiel in `check.py`. Es ist also kein Randeffekt. Ob (10, 1) hält, ist offen.
- Dürfen S und T an **verschiedenen** Blättern gewurzelt sein, geht es bei (10, 2) doch (24 von 100 Wahlen), bei (11, 1) aber für keine der 121 Wahlen.

*Warum:* T kann eine Raupe sein, dann sind fast alle Beiträge gleich groß. S darf wenige starke und viele schwache Ecken haben. Die Summe ist trotzdem viel kleiner.

## 4. Regel 3: ganze Teilbäume

Nächster Versuch: nicht einzelne Ecken vergleichen, sondern alle Ecken in einem Teilbaum τ von S zusammen. Sei m die Blattzahl von τ und

- D₀ = Änderungen in τ über A, minus derselbe Wert für einen Teilbaum von T mit m Blättern,
- D_z = Zahl der x ∈ A, bei denen τ „unentschieden“ sendet, minus derselbe Wert für einen Teilbaum von T mit m Blättern.

(Auch die Vergleichswerte hängen nur von m, n, k ab.) *Regel mit Zahl c:* **D₀ ≥ c·D_z.** c = 0 sind die reinen Änderungen, c = 1/3 ist genau die Summe der Fehlbeträge aller Ecken in τ, c = ½ ist die Aussage V aus `../versuche/kirschen-induktion.md`.
Ist τ = S (m = n, an einer Kante gewurzelt), steht links bei c = 0 die Vermutung selbst.

**Für beliebige Paare hilft kein c.** Gefallen waren bisher c = 0 bei (9, 2) und c = ½ bei (15, 4). Jetzt für alle c auf einmal, n = 15, k = 4, m = 14 (|A| = 8.640):

| Paar | D₀ | D_z | verlangt |
|---|---|---|---|
| Gegenbeispiel zu V aus `kirschen-induktion.md` | −6 | 2 | c ≤ −3 |
| T = ((((12,5),(8,2)),((4,6),((1,0),((((10,14),11),9),13)))),(7,3)), τ = (((((12,5),((8,2),(7,3))),(4,6)),(0,1)),((11,(14,10)),9)) | −4 | −12 | c ≥ 1/3 |

Eine Korrektur, die nur davon abhängt, was τ sendet, ist wegen der Farbsymmetrie immer c·[unentschieden]. **Damit fällt jede Regel dieser Art**, auch wenn c von n, k und m abhängen darf. V lässt sich also nicht durch eine andere Zahl als ½ retten.
*Warum gerade hier (Erklärung, kein Beweis):* Bei m = n − 1 fehlt in τ ein Blatt. Man vergleicht dann im Kern Bäume mit n − 1 = 3k + 2 Blättern, und dort ist die Vermutung für ähnliche Bäume falsch.

**Ohne gemeinsamen Schnitt hält die Regel bisher, sogar mit c = 0:**

> **Vermutung K.** Sei n ≥ 3k + 3 und τ ein gewurzelter Baum auf m ≥ 2 der n Blätter. Kein Teilbaum von τ (auch τ selbst nicht) soll einen Schnitt von T abtrennen. Dann hat τ über A_k(T) **mindestens so viele Änderungen wie ein Teilbaum von T mit m Blättern**, also D₀ ≥ 0.

- Mit m = n enthält K die Vermutung für Paare ohne gemeinsamen Schnitt (mit ≥ 0 statt > 0).
- **Alle Paare bis n = 9 gerechnet:** kleinstes D₀ ist 0, und jedes c zwischen 0 und 1 geht.
- **Suche bis n = 21** (`clade_search`, Abkühlen, meist mit Start nahe an T), kein Verstoß. Kleinstes gefundenes D₀ geteilt durch |A|:

| n, k | m = n | m = n − 1 | kleinere m |
|---|---|---|---|
| 12, 3 | 0,200 | 0 | 0,082 (m = 10), 0,025 (8), 0,032 (5) |
| 15, 4 | 0,167 | 0 | 0,070 (13), 0,018 (11), 0,024 (8) |
| 18, 5 | 0,143 | 0 | 0,061 (16), 0,030 (13), 0,025 (9) |
| 21, 6 | 0,124 | 0 | 0,037 (18), 0,023 (11), beide dünn gesucht |

  Auch (12, 1), (15, 2) und (15, 3) mit m = n − 1 geben 0. Bei n = 21 sind es nur 60.000 bis 320.000 Bäume je Zeile.
- **Gleichheit kommt vor:** Wandert in einer Raupe ein Blatt von einem Ende ans andere, ist für τ = Rest (m = n − 1) genau D₀ = 0. Der ganze Vorsprung aus `../ohne-gemeinsamen-schnitt/BERICHT.md` entsteht erst an der Kante des gewanderten Blatts.
- **Kontrollen:** Mit gemeinsamen Schnitten findet das Programm bei (9, 2) Verstöße, bei n = 3k + 1 auch ohne gemeinsamen Schnitt (bei (10, 3) und (13, 4)).

**Was K nicht leistet.** (a) K ist schärfer als die Vermutung für diese Paare und hat keinen Beweis. Eine Induktion über τ = (τ₁, τ₂) scheitert zunächst daran, dass die neue Ecke das falsche Vorzeichen haben kann (Abschnitt 2). Man müsste aus D₀(τ₁), D₀(τ₂) ablesen, wie viel die Ecke höchstens zurückholt.
(b) Paare ohne gemeinsamen Schnitt sind nicht der ganze Rest: Laut `../ohne-gemeinsamen-schnitt/BERICHT.md`, Abschnitt 1, bleiben Paare mit gemeinsamen Blöcken übrig, und genau dort ist es am knappsten.
(c) Die Aussage V hielt auch bis n = 12 und fiel bei n = 15. Eine Suche bis 21 ist deshalb nur ein Hinweis.

## 5. Nebenbefund: Vermutung A′ ist falsch

`../ohne-gemeinsamen-schnitt/BERICHT.md`, Abschnitt 2, vermutet für n = 3k + 3 und Paare ohne gemeinsamen Schnitt E ≥ |A_k|/(k + 2), mit dem fernen Blatt als knappstem Paar. **Bei n = 21, k = 6 stimmt das nicht** (widerlegt durch Rechnung, zwei Programme derselben Sitzung):

    T = Raupe 18, 11, 5, 8, 10, 9, 7, 6, 14, 1, 16, 3, 15, 2, 4, 19, 13, 20, 12, 17, 0
    S = ((17, Raupe [(10,(8,5)), 9, 7, 6, 14, 1, 16, 3, 15, 2, 4, 19, 13, 20, 12, 0, 18]), 11)

E = 63.712, aber |A_k|/(k + 2) = 512.512/8 = 64.064. Hier wechseln an beiden Enden ein paar Blätter den Platz, die Mitte bleibt. T gewinnt trotzdem klar, für die Hauptvermutung ist es **kein** Gegenbeispiel.
Bis n = 18 bleibt das ferne Blatt das knappste gefundene Paar.

## 6. Fazit

Die Eckenformel macht aus der Vermutung eine Summe, deren Glieder kein einheitliches Vorzeichen haben und sich ab n = 10 auch nicht Ecke gegen Ecke paaren lassen. **Als direkter Beweisweg empfehle ich sie nicht weiter.** Übrig bleibt Vermutung K. Sie wäre erst dann nützlich, wenn man einen Schritt von Blöcken zu einzelnen Blättern hätte.
Falls K weiterverfolgt wird, zuerst ein Gegenspieler mit n = 24 und Startbäumen nahe an T.

## 7. Wiederholen

```
cd ecken-summe
python3 check.py    # 1 s: (1), (2) und alle Beispiele, eigener Code, alle 2^n Merkmale
python3 check.py large    # 5 s, 1 GB Speicher: dazu das Beispiel mit n = 21
./run.sh            # etwa 15 min auf 4 Kernen: alles, braucht g++
```
`check.py` zählt über alle 2^n Merkmale, die C++-Programme legen die Farbe eines Blatts fest und geben halb so große Zahlen aus. Die Zahlen im Text sind die aus `check.py`.
Die Beispiele zu Regel 2 und das zweite Paar zu Regel 3 hat eine Zufallssuche gefunden, die nicht im Repo liegt. Nachgerechnet sind sie in `check.py`.
