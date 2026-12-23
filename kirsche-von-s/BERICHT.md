# Kirschenschritt mit einer Kirsche von S, und drei schnell gefallene Ideen

Stand 23.12.2026, Claude Opus 5.5, Beweiser in der Ideenrunde (Runde 9, vierter Auftrag). Übernommen von Opus 5.6, nachdem dort ein Sicherheitsfilter die Arbeit gestoppt hatte (Pull Request 150). Der Auftrag ist unverändert.
**Die Vermutung ist nicht bewiesen, J★ nicht, M nicht, auch für kein neues Paar.** Neu ist eine weitere vermutete Zielaussage J_S★, aus der die ganze Vermutung ebenso folgen würde. Alles hier ist Rechnung oder kurzer Handbeweis, nichts ist gegengelesen, nichts steht in Lean, kein Mathematiker hat geprüft.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| **J_S★** | Der Kirschenschritt aus J★, aber mit einer Kirsche **von S** statt von T (Abschnitt 1) | **vermutet.** Für Kirschen, die T nicht hat: alle Paare mit 7 bis 10 Blättern exakt ohne Verstoß, Suchen bis 15 Blätter und bis 242 Blätter (viele kleine Umbauten) ohne Verstoß |
| Satz 1 | J_S★ für jede Kirsche von S ⇒ ganze Vermutung | behauptet, Beweis wie Satz 1 in `../jede-kirsche/` mit vertauschten Rollen bei der Wahl der Kirsche, nicht gegengelesen |
| Luft | Kirschen, die nur einer der Bäume hat, haben rund dreimal so viel Luft wie die knappsten Fälle von J★. Knapp sind **gemeinsame** Kirschen, vor allem in Paaren, deren Kirschen alle gemeinsam sind. **Berichtigt am 23.12.2026** (`../lageanalyse/BERICHT.md`, Abschnitt 3): Bei großen k gilt das nur für Kirschen, die nur T hat. Kirschen, die nur S hat, sind dort eher knapper als J★ | Rechnung, Suche |
| J_S ohne Bereichsgrenze | jede Ordnung in w, ohne n + 2a ≥ 3k + 3 | **widerlegt durch Rechnung**, n = 22, zwei Programme |
| J_S★ mit Bereich 3k + 2 | | **widerlegt durch Rechnung**, n = 10, k = 10. Bis n = 9 hält es, aber nur für Kirschen, die T nicht hat. Mit gemeinsamen Kirschen fällt es schon bei n = 8 (berichtigt vom Schriftführer, 23.12.2026, mit eigenem Programm gerechnet) |
| Blockkirschen | Statt einzelner Blätter zwei größte gemeinsame Blöcke entfernen, die in S eine Kirsche bilden. Dann wird nie eine gemeinsame Kirsche entfernt | **widerlegt durch Rechnung**, n = 9, Block aus zwei Blättern plus ein Blatt, zwei Programme |
| M als Landschaft | Die gewichtete Länge aus M hat außer T keine lokalen Minima unter Nachbartauschen | **widerlegt durch Rechnung**, n = 7 |
| Zerlegung nach Farben | Der Teil mit verschiedenen Farben auf der Kirsche von S ist für sich ≥ 0, der mit gleichen Farben nicht | Rechnung, n = 6 und 7 |
| Beweis von J_S★ | exakte Formel (Abschnitt 6) nachgerechnet, Beweis nicht gelungen | offen |

## 1. Die Aussage J_S★

Bezeichnungen wie in `../jede-kirsche/BERICHT.md`: t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t(s − t) über alle 2ⁿ Färbungen, A(T,S; k,a) = [z^k](1+2z)^a Δ(T,S), T − ij ist T ohne die Blätter i, j.

> **J_S★.** Für jedes Paar T ≠ S, **jede Kirsche {i, j} von S**, alle k ≥ 1 und a ≥ 0 mit n + 2a ≥ 3k + 3 ist
>
>     [z^k] (1+2z)^a · ( Δ(T,S) − (1+2z)·Δ(T−ij, S−ij) ) ≥ 0.

- Die Formel ist dieselbe wie bei J★. Gewichtet wird weiter mit den Änderungen in T. Nur die Kirsche gehört jetzt zu S.
- Ist {i,j} auch eine Kirsche von T, ist das genau J★ für diese Kirsche. Neu sind die Kirschen von S, die T nicht hat.
- In w geschrieben: [w^j](F(T,S) − F(T−ij, S−ij))·u^e ≥ 0 für e ≥ max(0, n − 3j − 6), wie in `../jede-kirsche/`, Abschnitt 1.

**Warum S-Kirschen naheliegen.** Bilden i, j in S eine Kirsche, ist S an dieser Stelle ganz einfach: Haben i und j verschiedene Farben, kostet die Kirsche genau eine Änderung und der Rest von S verhält sich wie S − ij. Haben sie dieselbe Farbe c, kostet sie 0 oder 1, je nachdem, ob c an der Stelle der Kirsche in S − ij günstig ist. Die Kopplung, an der J★ hängt (die zwei Stellen von i und j in S, Abschnitt 5 dort), sitzt jetzt in T, also in den Gewichten.

## 2. Satz 1: J_S★ genügt

> **Satz 1 (behauptet).** Gilt J_S★, dann gilt P\* für alle T ≠ S außer (2,2,2,2), und damit Fischers Vermutung für alle k.

*Beweis.* Wörtlich wie Satz 1 in `../jede-kirsche/BERICHT.md`, Induktion nach n. Paare mit höchstens acht gemeinsamen Blöcken außer (2,2,2,2) erfüllen P⁺ und damit P\* (`../viele-tausche/`, behauptet, gegengelesen). Sonst wendet man Satz 1a aus `../gemeinsame-kirsche/BERICHT.md` auf das Paar (S, T) an. Lemma 1 und Satz 1a sprechen nur über zwei Bäume und ihre gemeinsamen Blöcke, sind also symmetrisch. Das gibt eine Kirsche {i,j} **von S** mit T − ij ≠ S − ij und (T − ij, S − ij) ≠ (2,2,2,2). Nach J_S★ ist A(T,S; k,a) ≥ A(T−ij, S−ij; k,a+1), und (n − 2) + 2(a + 1) = n + 2a. Die rechte Seite ist nach Induktionsannahme positiv. ∎

- Wie bei J★ braucht die Induktion **eine** passende Kirsche je Paar. Man darf also für jedes Paar wählen, ob man eine Kirsche von T (J★) oder von S (J_S★) nimmt.
- Satz 1a kann eine gemeinsame Kirsche liefern. Dann braucht man J★ für diese gemeinsame Kirsche. J_S★ nur für Kirschen, die T nicht hat, genügt nach diesem Beweis nicht, wenn alle Kirschen von S auch Kirschen von T sind.
- Ein Prüfer sollte besonders ansehen, ob Satz 1a wirklich nur Symmetrisches benutzt, auch im Fall (2,2,2,2) mit n = 10.

## 3. Rechnung zu J_S★

**Vollständig, exakte ganze Zahlen** (`skirsche.cpp`: jede Form von T, alle S, jede Kirsche von S, die T nicht hat, a vom kleinsten erlaubten Wert bis drei darüber):

| n | Paare | geprüfte Kirschen | k bis | Verstöße |
|---|---|---|---|---|
| 7 | 1.888 | 3.885 | 6 | 0 |
| 8 | 41.576 | 94.500 | 6 | 0 |
| 9 | 810.804 | 2.047.815 | 8 | 0 |
| 10 | 22.297.264 | 61.621.560 | 10 | 0 |

- **Ohne Bereichsgrenze** (jede Ordnung in w bis 12 mit e = 0, `skirsche_w.cpp`, exakt) ebenfalls 0 Verstöße für n = 9 und 10. Das ist stärker als J_S★. Bei n = 22 fällt es (Abschnitt 5).
- **Gegenprobe außerhalb des Bereichs** (dasselbe Programm): bei n + 2a ≥ 3k + 1 und n = 8 sind es 336 Verstöße, bei 3k + 2 und n = 10 sind es 16 (alle bei k = 10). Bei 3k + 2 und n ≤ 9 kein Verstoß. Mit gemeinsamen Kirschen kommen bei 3k + 2 und n = 8 genau 24 Verstöße dazu, alle an gemeinsamen Kirschen.
- Das Paar mit n = 22 aus Abschnitt 5 erfüllt J_S★ für alle Kirschen in den Ordnungen bis 14, kleinster Gewinn 14 % (`pruefe_paar.py`, exakt).

**Suchen** (Hinweis, kein Beleg, Gleitkomma):

| Suche | Umfang | Verstöße | kleinster Gewinn durch Wert, Ordnung 1 / ab Ordnung 2 |
|---|---|---|---|
| Zufallspaare mit Abstieg, J_S★ (`ssearch.cpp`), n = 11, 13, 15 | 6,5, 3,8, 1,7 Mio. Paare | 0 | 0,14 / 0,16, 0,12 / 0,16, 0,11 / 0,17 |
| dasselbe, n = 17 und 19, je 15 min | 2,0 und 0,4 Mio. Paare | 0 | 0,10 / 0,13, 0,09 / 0,14 |
| dasselbe ohne Bereichsgrenze (e = 0), n = 9, 12, 15 | 6,0, 2,9, 1,0 Mio. Paare | 0 | Ordnung 1: 0,20, 0,13, 0,17. Bei n = 12 sinkt der Wert mit der Ordnung bis 0,06 (Ordnung 40) |
| viele kleine Umbauten in einem gemeinsamen Baum, n bis 242 (`scomposite.cpp`) | 5,9 Mio. Paare, 400 Mio. Tests | 0 | bei k = 2 fällt der Wert etwa wie 2/n (0,0085 bei n = 242), wie bei J★ |

In Ordnung 0 (k = 1) fällt der kleinste Gewinn mit n (0,077, 0,048, 0,032, 0,023, 0,018 bei n = 11 bis 19), in Ordnung 1 langsamer (0,14 bis 0,09). Beides liegt bei großem n weit weg vom Rand, wo e groß ist. Für k = 1 ist die Vermutung ohnehin bekannt.

## 4. Vergleich mit J★: wo es knapp wird

- Für J★ fand die Gegensuche am Rand als kleinsten Gewinn rund 5 bis 7 % (`../jede-kirsche-gegensuche/BERICHT.md`, Abschnitt 3). Die knappste Bauart dort hat eine **gemeinsame** Kirsche neben einem fast gemeinsamen Block.
- Mit derselben Suche für Kirschen von T, **die S nicht hat** (`ssearch.cpp`, sechster Parameter 1), liegt der kleinste Gewinn bei n = 13 bei 0,13 in Ordnung 1 und 0,16 bis 0,18 ab Ordnung 2, also wie bei den Kirschen von S. Auch bei 3k + 2 gibt es dafür bei n = 9 keinen Verstoß.
- **Folgerung (Deutung, kein Satz):** Der Vorteil kommt nicht von S statt T, sondern davon, keine gemeinsame Kirsche zu entfernen. Schwer ist der Kirschenschritt vor allem dort, wo T und S an der Kirsche übereinstimmen. Ein Beweis könnte also mit Kirschen beginnen, die nur einer der Bäume hat, und gemeinsame Kirschen gesondert behandeln.
- Der Versuch, gemeinsame Kirschen ganz zu vermeiden (Blockkirschen, Abschnitt 5), scheitert aber an Blöcken mit ungerader Blattzahl.
- **Regel „gemeinsame Kirschen nur notfalls“** (`ssearch.cpp`, sechster Parameter 2): Man nimmt jede Kirsche von T oder S, die der andere Baum nicht hat und für die T − ij ≠ S − ij ist. Nur wenn es keine gibt, nimmt man gemeinsame Kirschen außerhalb gemeinsamer Blöcke mit drei oder mehr Blättern. Je 7 Minuten Suche bei n = 13, 15, 17 (2,1, 1,3, 0,5 Mio. Paare): kein Verstoß, aber die Suche landet immer bei Paaren, die die Notlösung brauchen, weil **alle** Kirschen beider Bäume gemeinsam sind. Dort ist der kleinste Gewinn in den ungeraden Ordnungen 0,06 bis 0,08 (n = 13, 15), also so knapp wie bei J★. Beispiel n = 13 mit den gemeinsamen Kirschen {1,9}, {3,6}, {5,12}, {0,11}:
  T = (0,((((((((1,9),4),2),(3,6)),8),7),((5,12),10)),11)), S = (0,(((5,12),(((((((1,9),2),4),(3,6)),10),8),7)),11)).
- **Folgerung:** Die Wahl der Kirsche verschiebt die Schwierigkeit, beseitigt sie nicht. Übrig bleiben Paare, in denen beide Bäume dieselben Kirschen haben und sich nur weiter innen unterscheiden.

## 5. Gefallene Ideen

1. **J_S ohne Bereichsgrenze** (jede Ordnung in w, e = 0). Falsch bei n = 22, Ordnung 1, Gewinn −1. Paar und Kirsche {0,18} von S:
   T = (21,((((((((0,1),18),7),8),6),12),9),((((((((((((2,3),17),11),19),14),10),15),13),16),5),4),20))),
   S = (21,((9,(12,(6,((7,(((((3,2),1),(0,18)),(11,17)),(14,19))),8)))),(((((13,(10,15)),16),5),4),20))).
   Es ist das bekannte Gegenbeispiel zu J für Kirschen von T (`../kirsche-gegensuche/`), dort mit {0,1}. Gezählt mit `low.cpp` (Kanten schneiden, nur Merkmale mit t ≤ 3) und `zweiter_weg.py` (alle 2²² Färbungen), beide geben F = 43, 125 und den Gewinn 15, −1. Das passt zu den dortigen Zahlen. Für J_S★ ist das kein Gegenbeispiel, im Bereich wiegt Ordnung 0 den Wert auf.
2. **J_S★ mit Bereich 3k + 2.** Falsch bei n = 10, k = 10, a = 11 (`ergebnisse/skirsche_10_c2.txt`). Der Bereich 3k + 3 lässt sich also auch hier nicht allgemein verbessern.
3. **Blockkirschen.** Idee: Man fasst gemeinsame Teilbäume zu größten Blöcken zusammen. Zwei Blöcke, die in S eine Kirsche bilden, sind nie eine gemeinsame Kirsche. Entfernt man beide (d Blätter), bleibt der Bereich mit a + d/2 erhalten, bei ungeradem d mit halbzahligem a. Falsch bei n = 9 (`blockkirsche.cpp` mit `__int128`, nachgerechnet mit Brüchen in `pruefe_block.py`):
   T = (0,(((((1,5),(3,4)),7),6),(2,8))), S = (0,((((((1,5),4),3),2),8),(6,7))), Blöcke {1,5} und {4}.
   Der Gewinn durch Wert ist in Ordnung 11, 12, 13, 14 bei e = 0 gleich 0,002, −0,006, −0,013, −0,020. Bei e ≥ 1 ist er positiv. e = 0 heißt hier a halbzahlig, und genau das braucht die Induktion mit ungeradem d. Bei d = 2, 4, 5, 6 kein Verstoß bis n = 9.
4. **M als Landschaft ohne lokale Minima.** Idee: Ist T der einzige Baum, von dem aus kein Nachbartausch die gewichtete Länge Σ_x (−3t² + (2n−7)t)·s(x) senkt, folgt M (`../versuche/m-allgemein.md`, Abschnitt 1). Falsch: Schon bei n = 7 gibt es 66 lokale Minima S ≠ T, bei n = 8 sind es 385 (`landschaft.py`, nur einige Formen von T). Keines hat eine kleinere Länge als T. Gleich lang sind nur zwei Nachbarn des Paars (2,2,2,2) bei n = 8, dort gilt M mit Gleichheit. Mit Umhängen statt Nachbartauschen ist das Behauptung D und nicht neu.
5. **Zerlegung nach den Farben auf der Kirsche von S.** G = Δ(T,S) − (1+2z)Δ(T−ij, S−ij) zerfällt in die Färbungen mit x_i ≠ x_j (verglichen mit 2zΔ(T−ij,S−ij)) und mit x_i = x_j (verglichen mit Δ(T−ij,S−ij)). Der erste Teil war bei n = 6 und 7 nie negativ, der zweite fast immer (`teile.py`). Ein Beweis kann die Teile also nicht getrennt behandeln. Das passt zu `../versuche/lemma-h-verschaerfungen.md`, Punkt 3.

## 6. Woran der Beweis hängt

S° = S − ij, T° = T − ij, y eine Färbung der übrigen Blätter, s°(y) = l(y,S°), t°(y) = l(y,T°), t(y, c_i, c_j) die Änderungszahl von T mit den Farben c_i, c_j an i, j. δ_c(y) ∈ {0,1} sagt, ob ein Blatt der Farbe c an der Stelle der Kirsche in S° eine Änderung kostet. Höchstens eines von δ₊, δ₋ ist 1. N_m(z) ist die Längenverteilung Σ_x z^{l(x,·)} eines Baums mit m Blättern, sie hängt nicht von der Form ab (Carter, Hendy, Penny, Székely, Wormald 1990, im Repo schon benutzt, etwa in `../rauschweg/`).

> **Formel (behauptet, kurze Rechnung).** Für jede Kirsche {i,j} von S ist
>
>     Δ(T,S) − (1+2z)Δ(T°,S°) = Σ_y s°(y)·ν(y) + Σ_y [ z^{t(y,+,−)} + z^{t(y,−,+)} + δ₊(y)·z^{t(y,+,+)} + δ₋(y)·z^{t(y,−,−)} ] − K_n(z)
>
> mit ν(y) = Σ_{c_i,c_j} z^{t(y,c_i,c_j)} − (1+2z)·z^{t°(y)} und K_n = z·N_n′ − (1+2z)·z·N_{n−2}′.

*Beweis.* s = s° + 1 bei verschiedenen Farben, s = s° + δ_c bei gleicher Farbe c. Σ_x z^t·t = z·N_n′ hängt nur von n ab, ebenso für n − 2. Einsetzen. ∎ (`formel.py`: 140 von 140 Fällen mit n = 7 bis 9 exakt.)

**Was das zeigt.** S geht nur über zwei Dinge ein: den beliebigen Baum S° mit n − 2 Blättern (linear, mit den Gewichten ν) und die Stelle der Kirsche in S° (über δ). Der erste Teil ist ein Vorsprung des kleineren Paars, aber **umgewichtet** mit ν statt mit z^{t°}. ν hängt davon ab, was die Färbung y an den zwei Stellen von i und j in T° sendet, und hat wechselnde Vorzeichen. Die Induktionsannahme sagt über einen so umgewichteten Vorsprung nichts. Das ist dieselbe Lücke wie bei J★, nur mit T und S vertauscht, und dieselbe wie bei K aus Pull Request 150 (Vorsprung unter festen Farben eines Teils von T). Einen Weg darum herum habe ich nicht gefunden.

## 7. Empfehlung

1. **Gegenspieler für J_S★**, am besten vollständig n = 11 und gezielt n = 12 bis 21 am Rand. Wie bei J★ ist es leicht zu widerlegen, wenn es falsch ist.
2. Für einen Beweis des Kirschenschritts lohnt die Trennung: Kirschen, die nur einer der Bäume hat (mehr Luft), gegen Paare, deren Kirschen alle gemeinsam sind (knapp, Abschnitt 4). Für die zweite Gruppe bräuchte man einen anderen Schritt als das Entfernen einer Kirsche. Gemeinsame Kirschen als Blöcke zu behandeln scheitert an ungeraden Blockgrößen (Abschnitt 5, Punkt 3).
3. Satz 1 hier ist kurz und eignet sich wie Satz 1 in `../jede-kirsche/` für Lean als Wenn-dann-Satz, am besten zusammen damit.

## 8. Wiederholen

```
cd kirsche-von-s                      # g++, Python 3 mit numpy
g++ -O3 -march=native -std=c++17 -o /tmp/skirsche skirsche.cpp     # ebenso skirsche_w, ssearch, scomposite, blockkirsche, low
/tmp/skirsche 9 8 3 3 1               # n kmax c extra nurNichtInT [useT]; n = 10 etwa 6 min, c < 3 ist die Gegenprobe
/tmp/skirsche_w 10 12 3 3 1           # ohne Bereichsgrenze, Ordnungen bis 12 (die Parameter 3 und 4 werden ignoriert)
/tmp/ssearch 15 240 15 1 3            # n Sekunden Startwert every c [1 = Kirschen von T, die S nicht hat; 2 = Regel aus Abschnitt 4]
/tmp/scomposite 300 7 240             # Sekunden Startwert nmax
/tmp/blockkirsche 9 12 3 0            # n JM c [1 = Blockkirschen von T]
/tmp/low 3 check < ergebnisse/bekannte_paare.txt ; python3 zweiter_weg.py
python3 pruefe_paar.py "T" "S" 14 ; python3 pruefe_block.py "T" "S" "1,4,5" 14
python3 formel.py ; python3 teile.py 7 ; python3 landschaft.py 8
```

Ausgaben in `ergebnisse/`. Die C++-Programme benutzen `../jede-kirsche/trees.h` (Fitch über alle Färbungen, Aufzählen der Bäume), ausgenommen `low.cpp`. Die Python-Programme sind davon unabhängig geschrieben (`lib.py`).

**KI-Nutzung:** Text, Beweise und Programme stammen von Claude Opus 5.5, kein Mathematiker hat geprüft. **Quellen:** die genannten Ordner dieses Repos und Pull Request 150, Carter, Hendy, Penny, Székely, Wormald, *On the distribution of lengths of evolutionary trees*, SIAM J. Discrete Math. 3 (1990) 38–47. Ob J_S★ anderswo steht, wurde nicht gesucht. Aus dem Repo von Pomirleanu wurde nichts benutzt.
