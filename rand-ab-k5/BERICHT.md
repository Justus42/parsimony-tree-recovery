# Suche nach einem Gegenbeispiel genau am Rand n = 3k + 3, ab k = 5

Stand 22.12.2026, Claude Opus 5.6, Rolle Gegenspieler, Runde 6. Kein Mathematiker hat geprüft. Alles hier ist Rechnung, also Hinweis und kein Beweis.
Ausnahme sind die zwei kurzen Rechnungen in Abschnitt 2, die sind **behauptet** und nicht gegengelesen.

**Bezeichnungen.** A_k(T): Merkmale mit genau k Änderungen auf T. E = Σ (l(f,S) − k) über A_k(T), T gewinnt genau bei E > 0.
h_j = Summe derselben Größe über alle Merkmale mit höchstens j Änderungen auf T (Koeffizienten von H aus Lemma H, `sieben-bloecke/BEWEIS.md`), also E = h_k − h_{k−1}.
**Nachbar**: S entsteht aus T durch einen Nachbarschritt (NNI). **e_min(k)** = 2^{k−1}·Cat(k−1), Cat = Catalan-Zahl: 40, 224, 1344, 8448 für k = 4, 5, 6, 7.

## 1. Ergebnis

**Kein Gegenbeispiel.** Bei n = 3k + 3 gewinnt T in jedem gerechneten Paar. Dieselben Programme finden bei n = 3k + 2 die Niederlagen von T.

Was „am knappsten“ ist, hängt vom Maß ab:

| Maß | knappstes Paar | Wert |
|---|---|---|
| **absolut**: E | immer ein Nachbar, Größen (2, 2, 2, n − 6) | genau e_min(k) |
| **relativ**: r = n·E / h_{k−1} | ab k = 5 **kein** Nachbar mehr, sondern mehrere kleine Umbauten an verschiedenen Enden | Nachbar n/(k − 1), bestes Paar darunter |

> **Vermutung A (absolut).** Für n = 3k + 3 und alle S ≠ T ist E ≥ 2^{k−1}·Cat(k−1), mit Gleichheit nur für Nachbarn mit Größen (2, 2, 2, n − 6).

> **Vermutung B (relativ).** Für n = 3k + 3 und alle S ≠ T ist n·E > 2,7·h_{k−1}. Die Zahl 2,7 ist aus der Suche abgelesen (kleinster geschätzter Grenzwert 2,713), nicht hergeleitet.

Zu A gibt es kein Gegenbeispiel in allen Rechnungen unten. **Ein Beweis, der den relativen Vorsprung nur bei Nachbarn abschätzt, reicht aber nicht.** Das bestätigt `versuche/m-stern.md` (Pull Request 65) mit eigenen Programmen und zeigt es schon bei (18, 5).

## 2. Der knappste Nachbar, genau

Für Nachbarn mit Größen B_1, …, B_4 ist E = 2(q_{k−1} − q_{k−2}) und h_{k−1} = 2q_{k−2}, dabei ist q das Produkt der P(B_i) und P(b) = Σ 2^j·C(b−1−j, j)·z^j. Bei (2, 2, 2, n − 6) ist P(2) = 1, also q_j = 2^j·C(n − 7 − j, j).

- *Absolut.* Mit n = 3k + 3: E = 2^k·C(2k−3, k−1) − 2^{k−1}·C(2k−2, k−2). Wegen 2·C(2k−3, k−1) = C(2k−2, k−1) ist das 2^{k−1}·(C(2k−2, k−1) − C(2k−2, k−2)) = 2^{k−1}·Cat(k−1).
- *Relativ.* E/h_{k−1} = q_{k−1}/q_{k−2} − 1 = k/(k−1) − 1 = **1/(k − 1)**.
- Gemessen an der Zahl der Merkmale: e_min/|A_k| = (k + 3)/(24(4k² − 1)).

Beide Formeln sind für alle k bis 199 nachgerechnet. Dass (2, 2, 2, n − 6) unter **allen** Nachbarn der einzige knappste ist, ist für k = 2 bis 20 (absolut) und k = 3 bis 15 (relativ) vollständig durchgerechnet. Der zweitkleinste Nachbar bei k = 5, 10, 15, 20 ist (2, 2, 4, n − 8) mit genau 2·e_min.

## 3. Vollständig durchsucht

| Bereich | Paare | E ≤ 0 | kleinstes E |
|---|---|---|---|
| ein umgehängter Teilbaum, **alle** Größen, (12,3), (15,4), (18,5), (21,6), (24,7) | bis 5,6 Mio. Muster | 0 | e_min(k), Nachbar |
| dasselbe über genau zwei Kanten | darin | 0 | 3·e_min(k) |
| höchstens 8 gemeinsame Teilbäume, (18, 5) | 95 Mio. | 0 | 224 = e_min, Nachbar |
| höchstens 8 gemeinsame Teilbäume, (21, 6) | 342 Mio. | 0 | 1344 = e_min, Nachbar |
| 8 Teilbäume mit Größen 1, 2 oder ∞ im Grenzfall k → ∞ | 38 Mio. | 0 | 1/32, Nachbar |

Die Zeilen mit 8 Teilbäumen gehen über den Papierbeweis (bis 7) hinaus. Der Grenzfall ist in Gleitkomma gerechnet, der Rest in ganzen Zahlen.
**Kontrolle bei n = 3k + 2:** Ein umgehängter Teilbaum gibt 6 Muster mit E ≤ 0 bei k = 3, 4, 5, 6 (kleinstes E bei (17, 5): −80).

## 4. Stichproben: beide Bäume ganz frei

`full` nimmt keine gemeinsamen Teilbäume an. Es zählt über alle Merkmale von A_k(T) und verbessert S schrittweise durch Umhängen. Für jedes T sind alle S mit **einem** Umhängen vollständig, weiter entfernte S sind Stichprobe.

| Fall | Formen von T | Abstiege | E ≤ 0 | kleinstes E: Nachbar / ein anderes Umhängen / weiter weg |
|---|---|---|---|---|
| (18, 5) | **alle 2.410** | 808.189 | 0 | 224 / 672 / 446 |
| (21, 6) | 280 zufällige von 23.846 | 23.107 | 0 | 1344 / 4032 / 2672 |
| Kontrolle (14, 4) | alle 135 | | ja | −16 / −8 / −30 |
| Kontrolle (17, 5) | 200 | | ja | −80 / −48 / −154 |

- Am Rand endete **kein** Abstieg an einem falschen Baum. Behauptung D (jedes S ≠ T lässt sich durch ein Umhängen verbessern) ist damit an allen gerechneten Abstiegen nicht widerlegt, bewiesen ist sie dadurch nicht. Bei n = 3k + 2 blieben Tausende hängen.
- Das Paar mit 446 hat zwei Umbauten an verschiedenen Enden und liegt unter 2·e_min = 448. Zwei entfernte Umbauten addieren sich also nicht ganz. Die Regel „jeder weitere Umbau kostet mindestens e_min dazu“ ist falsch.

## 5. Stichproben: viele kleine Umbauten in großen Bäumen

`boundary` rechnet E und h_{k−1} über alle 2^n Merkmale für Paare, die aus Umbauten an beliebig vielen Stellen zusammengesetzt sind, und verbessert T und S **gemeinsam** (Abkühlen). `large_pairs` sucht für sehr große n nach dem kleinsten
Überschuss X = H'(1)/H(1) − (n − 5)/3. Für große n geht r gegen 13,5·X (Skizze in `versuche/m-stern.md`, nicht bewiesen).

| n, k | r beim Nachbarn = n/(k−1) | balanciert, ein Schritt an jedem Ende | kleinstes gefundenes r (Umbauten) |
|---|---|---|---|
| 18, 5 | 4,500 | | **4,480** (2) |
| 21, 6 | 4,200 | | 4,164 (2) |
| 24, 7 | 4,000 | 4,647 | 3,917 (2) |
| 30, 9 | 3,750 | | 3,685 (2) |
| 48, 15 | 3,429 | 3,745 | 3,357 (5) |
| 60, 19 | 3,333 | | 3,261 (5) |
| 192, 63 | 3,097 | 3,197 | |
| 252, 83 | 3,073 | | 2,963 (23) |
| 768, 255 | 3,024 | 2,997 | |
| 1008, 335 | 3,018 | | 2,846 (97) |
| 3072, 1023 | 3,006 | 2,903 | |
| 4074, 1357 | 3,004 | | **2,773** (407) |

- Die Zeilen 192, 384 und 768 stimmen mit der Tabelle in `versuche/m-stern.md` überein, gerechnet mit anderem Programm. Auch das Gegenbeispiel zu M\* dort kommt heraus: H = 4, 64, 336, 638, 320 und X = 149/681.
- **Grenzwert.** Bis n = 2,9 Millionen fällt X auf 0,20095, fünf Startwerte geben 0,200946 bis 0,200953. Das ist etwas unter dem dortigen 0,2013. Der Abfall wird bei jeder Verdopplung etwa halb so groß, der geschätzte Grenzwert ist 0,2009, also r ≈ 2,71.
  Ein Gegenbeispiel bei großem k bräuchte X ≤ 0. Davon ist nichts zu sehen.
- **Absolut wird es mit vielen Umbauten nicht knapper.** Bei m Umbauten ist E mindestens etwa 0,9·m·e_min, zum Beispiel 367·e_min bei 407 Umbauten. Das passt zu Vermutung A.
- **Kontrolle bei n = 3k + 2:** `boundary` findet r = −2,43 bei (17, 5), −1,97 bei (29, 9), −1,71 bei (59, 19).
- **Zusatz mit freiem S auf 9 oder 10 Blöcken** (`joint.py`, T-Form, Größen und S gemeinsam verbessert, Start von Raupen, balancierten und zufälligen Formen, je rund 640 T). Das kleinste E ohne Nachbarn ist 2,018·e_min bei (18, 5), 2,025 bei (24, 7), 2,010 bei (39, 12) und 1,996 bei (63, 20). Das Programm rechnet in Gleitkomma.

## 6. Was das für einen Beweis heißt

1. **A folgt aus zwei Teilen** (behauptet, einfache Überlegung): Gilt Behauptung D, dann hat das S ≠ T mit dem kleinsten E einen besseren Baum in einem Umhängen Abstand, und der kann nur T sein. Also genügt E ≥ e_min für **ein** Umhängen. Das ist Abschnitt 3, Zeile 1, und dort für k = 3 bis 7 vollständig gerechnet.
   Zu D am Rand siehe `versuche/behauptung-d.md`.
2. **Wer über H, also relativ, argumentiert**, muss Paare mit sehr vielen schwach gekoppelten Umbauten mit abdecken. Dort ist der Spielraum etwa 2,71/n statt 3/n beim Nachbarn. Er wird mit n nicht beliebig klein im Vergleich zu 1/n, soweit die Suche reicht.
3. **Das absolute Maß ist das gutmütigere.** Dort bleibt der Nachbar in jeder Rechnung der Extremfall.

## 7. Grenzen

- Abschnitt 4 und 5 sind Stichproben. Ein Gegenbeispiel mit ungewöhnlicher Form kann durchrutschen.
- `boundary` und `large_pairs` kennen nur Paare, die sich aus Umbauten von drei oder vier Teilen schachteln lassen. Paare, in denen S mit T fast nichts gemeinsam hat, deckt nur `full` ab, also n ≤ 21.
- `boundary`, `large_pairs` und der Grenzfall rechnen in Gleitkomma.
- **Nachzählung:** `verify.py` zählt mit Sankoffs Algorithmus statt Fitch und mit eigenem Code. Es stimmt bei 201 Paaren aus `full` und den drei besten Paaren von `boundary` bis n = 21 (`ergebnisse/recount.txt`). Beide Programme sind von derselben Sitzung.
- k = 4 bearbeitet eine andere Sitzung, hier nur als Kontrolle.

## 8. Wiederholen

```
cd rand-ab-k5
g++ -O3 -march=native -fopenmp -std=c++17 full.cpp -o /tmp/full            # braucht AVX-512
python3 shapes.py 18 | /tmp/full 5 2.3 11 > /tmp/a; python3 summary.py /tmp/a     # etwa 25 min auf 4 Kernen
g++ -O3 -march=native -fopenmp -std=c++17 spr_min.cpp -o /tmp/spr; /tmp/spr 21 6    # n k, Sekunden
g++ -O3 -march=native -ffast-math -fopenmp -std=c++17 blockmin.cpp -o /tmp/bm
(cd ../umhaengen-suche; python3 patterns.py 8 5 n=18) | /tmp/bm 8                   # etwa 1 min
g++ -O3 -march=native -fopenmp -std=c++17 large_pairs.cpp -o /tmp/lp; /tmp/lp 80 800 60000 7
g++ -O3 -march=native -ffast-math -std=c++17 boundary.cpp -o /tmp/bd
python3 families.py | /tmp/bd eval;  /tmp/bd anneal 30 9 60 1                       # n k Sekunden Startwert
python3 closed_form.py
```
Ausgaben in `ergebnisse/`.
