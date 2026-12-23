# Mit den Umfärbungslemmata den Kirschenschritt in allen Ordnungen bezahlen

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. Status: aufgegeben. Rechnung und kurze Überlegungen, nicht gegengelesen. Programme und Ausgaben in `../ordnung-eins/alle-ordnungen/`.

**Frage.** In `../gemeinsame-kirsche/BERICHT.md`, Abschnitt 5, fehlt eine Schranke dafür, wie oft S an einer Stelle „unentschieden“ sendet. Lemma 1 aus `../ordnung-eins/BEWEIS.md` begrenzt die Einbußen über alle Blätter zusammen durch 4·l(x,S). Reicht das, wenn man über alle Blätter mittelt? Und trägt sich eine Annahme, die mit der Zahl der Unterschiede wächst?

**Antwort: beides nein.**

## 1. Die Konstanten reichen nicht

Ich habe den Schritt für **ein** Blatt gerechnet, gemittelt über alle Blätter, nicht den Rest Br für eine Kirsche. Dort steht dieselbe Größe in einfacherer Form. Nimmt man ein Blatt y weg, dann ist die Störung

    W_y = #(T entschieden, S unentschieden) − #(T unentschieden, S entschieden),

gezählt über die Färbungen der übrigen Blätter mit k − 1 Änderungen in T. Sie geht mit −W_y in den Vorsprung auf Stufe k ein. (Die ganze Zerlegung prüft `level.cpp` bei jedem Paar mit.)

**Überschlag.** Am Rand n = 3k + 3 ist l etwa n/3, also 4l etwa 4n/3. Es gibt aber nur n Blätter. Als Schranke für die Zahl unentschiedener Blätter sagt Lemma 1 dort allein gar nichts. Zieht man die senkenden Blätter ab (im Mittel etwa n/3, sie zählen doppelt), bleibt höchstens 2n/3. Der wahre Mittelwert ist etwa n/3. Aussagekräftig wird das Lemma erst, wenn l deutlich unter n/4 liegt, also etwa ab n > 4k. Schärfer geht es für einzelne Merkmale nicht: 4l wird bei n = 9, 12, 15 mit l = n/3 angenommen.

**Gerechnet**, alles je Merkmal mit genau k Änderungen in T, W gemittelt über die Blätter:

| n, k | Paar | Vorsprung | wahres W | W, das Lemma 1 noch erlaubt |
|---|---|---|---|---|
| 12, 3 | ein Nachbartausch | 0,050 bis 0,057 | 0,003 bis 0,005 | 0,12 bis 0,13 |
| 15, 4 | ein Nachbartausch | 0,031 bis 0,049 | 0,003 bis 0,004 | 0,17 |
| 18, 5 | ein Nachbartausch | 0,040 bis 0,061 | 0,002 bis 0,003 | 0,21 |
| 12, 3 | Blätter zufällig vertauscht | 0,50 bis 0,62 | 0,02 bis 0,03 | 0,13 |
| 15, 4 | ebenso | 0,53 bis 0,55 | 0,03 | 0,17 bis 0,18 |
| 18, 5 | ebenso | 0,64 bis 0,69 | 0,03 | 0,21 |

Bezahlbar wäre nach der Skizze im früheren Bericht höchstens ein Viertel des Vorsprungs. Bei einem Nachbartausch erlaubt das Lemma das 2,2- bis 5,7-Fache des **ganzen** Vorsprungs. Mit n wird das schlechter: Der Vorsprung eines festen Umbaus fällt je Merkmal etwa wie 1/n, das erlaubte W nicht. Selbst bei stark verschiedenen Bäumen sind es 0,2 bis 0,33 des Vorsprungs, also kein Spielraum.

**Der Grund.** Das Lemma vergleicht S mit dem schlimmsten Baum, nicht mit T. Schon für S = T erlaubt es eine Störung fester Größe, wo die wahre 0 ist. In Ordnung 1 fiel das nicht auf, weil Merkmale mit s = t dort gemeinsame Kanten sind und ganz wegbleiben dürfen. Gebraucht würde eine Schranke, die für S = T null ist.

## 2. „Vorsprung wächst mit der Zahl der Unterschiede“ trägt sich so nicht

Sei r die Zahl der Kanten von T, die S nicht hat. Getestet ist die einfachste solche Annahme: F_j ≥ c_j(n)·r in jeder Ordnung j, bewiesen durch Entfernen einer Kirsche. Dafür dürfte F_j/r beim Entfernen der **besten** passenden Kirsche nicht größer werden. Tatsächlich ist der kleinste Wert von (F_j/r) geteilt durch (F_j/r nach dem Entfernen):

| | j = 1 | j = 3 | j = 6 | j = 12 | j = 39 |
|---|---|---|---|---|---|
| n = 9, zufällige 30 % aller S | 0,900 | 0,851 | 0,837 | 0,820 | 0,806 |
| n = 10, zufällige 1 % aller S | 0,950 | 0,891 | 0,843 | 0,815 | 0,792 |

Nötig wäre mindestens 1, in hohen Ordnungen sogar etwa 4/3, denn so wächst F dort je zwei Blätter. Ein Schritt kann also etwa ein Fünftel des Vorsprungs je Unterschied verlieren. Gerechnet mit Gleitkomma über alle Merkmale, T in jeder Form. Ausgeschlossen ist damit nur dieser Schritt mit diesem r, **nicht** die Ungleichung selbst: F_j/r war in allen Fällen positiv. Mit dem Faktor von n statt von n − 2 geht es auch in Ordnung 1 nicht: In der Familie „eine Kirsche an die andere gehängt“ (Pull Request 127, n = 12 bis 40) ist F_1 = 2F_0, der Vorsprung je Unterschied bleibt also beschränkt, während er bei einem Nachbartausch mit n wächst.

## 3. Ansatz: Gemittelt über die Blätter ist die Störung klein (für Blätter inzwischen gefallen)

**Status: Beobachtung an 16 Paaren, weder bewiesen noch ein Beleg.** Je Zeile die vier Paare aus `level.txt` (ein Nachbartausch an zufälligem T und an einer Raupe, zufällig vertauschte Blätter bei zufälligem T und bei einer Raupe):

| n, k | Startwert | W geteilt durch Vorsprung | dasselbe mal n |
|---|---|---|---|
| 12, 3 | 1 | 0,092 · 0,054 · 0,035 · 0,042 | 1,1 · 0,65 · 0,43 · 0,51 |
| 12, 3 | 2 | 0,065 · 0,054 · 0,046 · 0,039 | 0,78 · 0,65 · 0,56 · 0,46 |
| 15, 4 | 1 | 0,137 · 0,055 · 0,057 · 0,049 | 2,06 · 0,82 · 0,86 · 0,74 |
| 18, 5 | 1 | 0,031 · 0,080 · 0,048 · 0,048 | 0,56 · 1,44 · 0,87 · 0,87 |

W ist hier der Mittelwert von W_y über alle n Blätter. Er war immer positiv und höchstens 14 % des Vorsprungs, unter dem Viertel, das nach der Skizze bezahlbar wäre. An einer einzelnen Stelle kann die Störung dagegen beliebig groß werden (Satz 4 in `../zusammenfuegen/`). Daraus entstand die Frage:

> **Frage.** Gibt es eine feste Zahl C mit Σ_y W_y ≤ C·(Vorsprung auf Stufe k) für alle Paare T ≠ S, alle n ≥ 3k + 3?

**Nachtrag:** Für Blätter ist die Antwort inzwischen nein (behauptet, Handbeweis und exakte Zahlen, nicht gegengelesen): Schon bei einem einzelnen Nachbartausch wächst der Quotient ohne Grenze, und bei n = 18 ist auch das Mittel über die Blätter das 1,20-Fache des Vorsprungs, siehe [Pull Request 134](https://github.com/Justus42/parsimony-tree-recovery/pull/134), `umfaerben-gegensuche/BERICHT.md`. Die 16 Paare oben waren also nicht typisch. Offen ist nur noch die Fassung für den Rest Br, gemittelt über die Enden von T (dort Abschnitt 5). Das Folgende ist der Stand davor.

**Was für eine echte Abschätzung fehlt:**

1. *Eine Schranke, die für S = T null ist.* Lemma 1 und 2 sind das nicht. Man müsste die unentschiedenen Stellen von S und T miteinander vergleichen, nicht S mit dem schlimmsten Baum. Einen Weg dorthin habe ich nicht.
2. *Mehr Daten, bevor man daran arbeitet.* Gerechnet sind nur n ≤ 18, nur der Rand n = 3k + 3 und nur zwei Arten von S. Eine gezielte Suche nach großem Σ_y W_y/Vorsprung gab es nicht. Der größte Wert, 2,06, stammt von einem gewöhnlichen Nachbartausch, die Schranke könnte also leicht fallen.
3. *Der Schritt zu P⁺.* Gemessen ist die Störung bei festem k, nicht in den Koeffizienten von F. Am Rand führt das Weglassen eines Blatts aus dem Bereich n ≥ 3k + 3 hinaus, und für ein einzelnes Blatt ist kein Schritt F(T,S) ⪰ F(T−y,S−y) bekannt. Man bräuchte dieselbe Abschätzung für Br aus Satz 2, gemittelt über Kirschen, in jeder Ordnung.
4. *Genug Blätter zum Mitteln.* Über Kirschen statt über Blätter gemittelt (J_Σ) kann der Vorteil verschwinden, denn T kann nur zwei Kirschen haben. Das ist nicht gerechnet.

## Wiederholen

```
cd ordnung-eins/alle-ordnungen
g++ -O3 -march=native -o /tmp/level level.cpp && /tmp/level 12 1    # n, Startwert; n = 18 etwa eine Minute
g++ -O3 -march=native -o /tmp/step step.cpp && /tmp/step 9 0.3      # n, Anteil der S; auch 10 0.01
```
