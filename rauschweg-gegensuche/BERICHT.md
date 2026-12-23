# Der Rauschweg N ist widerlegt, auch dort, wo er gebraucht würde

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 9. Ziel war, N aus `../rauschweg/BERICHT.md` (Pull Request 148) ab k = 5 im offenen Bereich zu widerlegen. **Das ist gelungen: N ist falsch für k = 10, n = 33 und am Rand n = 3k + 3 für jedes k von 10 bis 200.** Für Fischers Vermutung ist das **kein** Gegenbeispiel: T gewinnt in allen diesen Fällen, F(1) > 0. Kein Mathematiker hat geprüft, nichts steht in Lean, keine andere Sitzung hat gegengelesen.

## 0. Kurz

| Frage | Ergebnis | Art |
|---|---|---|
| N bei k = 10, n = 33 | **falsch**, C₂·4ⁿ = −299.002.469.302.272 | exakt, drei Verfahren |
| N am Rand n = 3k + 3, k = 10 bis 200 | **falsch für jedes k**, F(1/20) < 0 < F(1) | exakt, zwei Verfahren |
| N bei n = 3,25k | **falsch** bei k = 1540, n = 5005 | exakt, ein Verfahren (Produktformel) |
| Rand bis k = 10⁶ | C₂ < 0 an allen gerechneten Stellen, wird relativ immer deutlicher | Gleitkomma |
| k = 5 bis 9 am Rand | **nichts gefunden**, bei k = 9 fast 0 | k = 5, 6: alle Nachbartausche, sonst Suche, Gleitkomma |
| Schwächere Fassung, die noch genügt | **keine brauchbare gefunden** | Abschnitt 4 |

**Folge:** Der Weg ist für „alle k“ zu Ende. Übrig bliebe N höchstens für k = 5 bis 9.

## 1. Die Bauart

Bezeichnungen wie in `../rauschweg/BERICHT.md`: F(r) = 2ⁿ·Σ_d C_d r^d, a = 0. Ungerade C_d sind 0 (Farbtausch), also ist F(r) = 2ⁿ(C₂r² + O(r⁴)). **Ist C₂ < 0, dann ist F selbst nahe 0 negativ**, nicht nur F′.

Alle Treffer sind ein einziger Nachbartausch mit vier gemeinsamen Teilbäumen:

    T = ((a,b),(c,d)),   S = ((a,c),(b,d)),   a und c Kirschen, b und d groß und buschig.

T hat also zwei große Hälften und dazwischen zwei Kirschen, S rückt die zwei Kirschen zusammen. Beispiel n = 33, k = 10:

    a = c = (1,1)
    b = (((1,1),((1,1),(1,1))),(((1,1),(1,1)),((1,1),(1,1))))          14 Blätter
    d = (((1,1),((1,1),(1,(1,1)))),(((1,1),(1,1)),((1,1),(1,1))))      15 Blätter

**Warum.** Nahe r = 0 zählen nur Blattpaare. Paare aus a–b und c–d sprechen für T, Paare aus a–c und b–d für S. Je größer und buschiger b und d sind, desto weniger verraten ihre einzelnen Blätter über den Tausch, denn jede Ecke auf dem Weg dämpft. Das Paar a–c wird nicht gedämpft und bleibt übrig. Es ist dieselbe Bauart wie bei n = 15, k = 1: Auch dort rückt S zwei kleine Äste zusammen.

## 2. Belege

**n = 33, k = 10, drei Verfahren.**

| Verfahren | Programm | Ergebnis |
|---|---|---|
| Auszählen aller 2³³ Färbungen (Fitch auf Bitebene, Farbtausch genutzt, keine Formel) | `brute.cpp` | C₂·4ⁿ = −299002469302272, Vorsprung 5927936, \|A₁₀(T)\| = 1833689088 |
| Produktformel über Weglängen, Brüche | `exact.py`, `path_formula` | C₂·4ⁿ = −299002469302272 |
| Rekursion über die Nachrichten von x und seiner verrauschten Kopie x′, Brüche, ohne Walsh-Zerlegung | `exact.py`, `noise_at` | F(1/20) ≈ −84,7, F(1/10) ≈ −309,5, F(1) ≈ 5,92794·10⁶ |

Weil F(0) = 0 und F(1/20) < 0 ist, kann F nicht monoton wachsen. Die Programme haben keinen gemeinsamen Code, stammen aber aus derselben Sitzung.

**Kontrollen.** `brute.cpp` liefert für das bekannte Paar n = 15, k = 1 den Wert −17744 aus Pull Request 148. `exact.py` stimmt bei n = 9 und 10 mit dem Auszählen aller Paare (x, x′) überein. |A₁₀(T)| passt zur Münzform in `../rauschweg/BERICHT.md`, Abschnitt 4.

**Rand, k = 10 bis 200** (`ergebnisse/exact.txt`): je ein Paar dieser Bauart, C₂ < 0, F(1/20) < 0 und F(1) > 0, alles exakt.

**Neben dem Rand.** Größtes gefundenes n mit C₂ < 0 bei ausgewogenen b, d (`large.py`, Gleitkomma):

| k | 30 | 100 | 300 | 509 | 1000 | 3000 | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|---|---|---|---|---|---|
| n − 3k | 4 | 9 | 29 | 80 | 233 | 1000 | 4014 | 54.673 | 616.640 |
| n / k | 3,13 | 3,09 | 3,10 | 3,16 | 3,23 | 3,33 | 3,40 | 3,55 | 3,62 |

Bei n = 3,25k fällt N mit dieser Bauart erst irgendwo zwischen k = 1.230 (dort noch positiv) und k = 1.540, für kleinere k ist es dort nicht widerlegt. (5005, 1540) ist exakt bestätigt (`exact.py big`). Es liegt unter der geprüften Schranke 3,25k + 520.

## 3. Verhalten für große n

**Skizze, nicht bewiesen im Sinn des Protokolls.** Sei n = ck mit festem c zwischen 3 und 4. Der Sattelpunkt z der Koeffizientenbildung liegt dann zwischen 3/8 und 1. Mit s = √(1 + 8z) und ρ = (1 + s)/2 ist k/n = (s − 1)/(2s), und g_m verhält sich wie ρ^m·(ρ/s). In einem ausgewogenen Ast multipliziert jede Verdopplung den Beitrag seiner Blätter mit ungefähr 2·(2/3)·(ρ/s). Das ist genau dann kleiner als 1, wenn s > 2, also **n < 4k** ist. Dann gehen alle Beiträge von b und d gegen 0. Übrig bleibt das Paar a–c mit festem Faktor (2/3)² − 2/3 = −2/9. C₂ ist also für jedes solche c negativ, sobald k groß genug ist, nur bei c nahe 4 sehr spät. Die Gleitkommawerte passen dazu, auch am Rand selbst (relativ −0,46 bei k = 100, −0,87 bei k = 10⁶).

**Der Schaden bleibt nicht bei kleinem r** (`weaker.py`, Gleitkomma, Rand, r-Raster 0,005):

| k | 12 | 30 | 100 | 300 | 1000 | 3000 |
|---|---|---|---|---|---|---|
| kleinstes F(r)/F(1) | −0,003 | −0,04 | −0,18 | −0,33 | −0,48 | −0,69 |
| F negativ bis r = | 0,505 | 0,78 | 0,92 | 0,96 | 0,98 | 0,99 |

Für k = 100 sind F(1/2), F(4/5) und F(9/10) auch exakt negativ (`ergebnisse/exact.txt`).

## 4. Genügt eine schwächere Fassung?

1. **C₂ ≥ 0:** fällt mit, es ist genau das, was verletzt ist.
2. **Nur F ≥ 0 statt F′ ≥ 0:** fällt ebenso, F(1/20) < 0.
3. **N erst ab einer festen Stelle r₀ < 1, zusammen mit F(r₀) ≥ 0:** Bei dieser Bauart ist F bis immer näher an r = 1 negativ. Ein festes r₀ hilft nach diesen Zahlen nicht für alle k.
4. **F(r) ≤ F(1) für alle r:** hält in allen gerechneten Fällen und würde genügen (r = 0). Bei r = 0 steht dort aber schon die Vermutung selbst. Ein Fortschritt ist das nicht.
5. **Jeder Block mit eigener Rauschstärke, Weg frei wählbar:** Für k = 10 und 30 gibt es auf dem Raster 0, 1/6, …, 1 einen Weg ohne Rückschritt, bei k = 100 und 300 nicht mehr. Nur Gleitkomma und nur vier Stärken. Eine eigene Stärke für jedes einzelne Blatt ist damit nicht ausgeschlossen, dafür spricht aber nichts.
6. **N nur für k = 5 bis 9:** nicht widerlegt, hilft aber nicht für alle k.

**Zur Frage, ob F konstant sein kann.** Der Einwand stimmt: Aus F′ ≥ 0 allein folgt nur F(1) ≥ 0. Wegen F(0) = 0 heißt „F konstant“ dasselbe wie F ≡ 0, also Vorsprung 0. Ein solches Paar T ≠ S im Bereich n ≥ 3k + 3 wäre selbst ein Gegenbeispiel zu Fischers Vermutung. Ich habe keines gefunden und auch kein kurzes Argument dagegen. Für einen einzelnen Nachbartausch schließt es der geprüfte Lean-Satz zum einmaligen Umhängen aus. Da N fällt, ist die Lücke praktisch erledigt.

## 5. Was für k = 5 bis 9 gerechnet ist

Alles Gleitkomma. Die Zahl ist das kleinste F′(r)/(r·F(1)) über acht Stellen r zwischen 0,02 und 1.

| k, n | Umfang | kleinster Wert |
|---|---|---|
| 5, 18 | alle 51.218 Nachbartausche | 0,170 |
| 5, 19 | alle 117.290 | 0,327 |
| 6, 21 | alle 625.318 | 0,144 |
| 7, 24 | 4,2 Mio., größter Teilbaum bis 16 Blätter | 0,087 |
| 8, 27 | 2,9 Mio., zwei Teilbäume mit höchstens 2 Blättern, größter bis 13 | 0,057 |
| 9, 30 | 22 Mio., ebenso, größter bis 14 | **0,0099** |
| 10, 33 | ein Teil von 40, ebenso, größter bis 15 | **−0,012** (7 Treffer) |

- **Beliebige Paare** bei n = 18 (`full.cpp`, alle Färbungen, Suche mit nur je rund 9.000 Auswertungen): kleinster Wert 0,163 (Vorlauf, `ergebnisse/full_earlier_run.txt`), also kaum unter dem der Nachbartausche.
- **Bei k = 9** habe ich um das knappste Paar herum alle S gerechnet, die höchstens zwei Umhängungen von T entfernt sind (rund 3,7 Mio., `two.cpp`, nur C₂): C₂ bleibt positiv, am kleinsten ist es beim Nachbartausch selbst. Auch eine Suche, die T mitverändert, fand nichts (`pairs.cpp`).
- Der kleinste Anstieg liegt fast immer bei r nahe 0. Mittlere r waren nie der erste Ort, an dem N bricht.
- **Nicht abgedeckt:** n > 3k + 3 für k = 6 bis 9, für k ≥ 7 Nachbartausche außerhalb der genannten Größen und bei n ≥ 21 die Paare mit mehreren Umbauten für mittlere r.
- Die knappen Paare aus `../jede-kirsche-gegensuche/` habe ich nicht einzeln durchgerechnet, weil die Treffer aus einer anderen Bauart kamen.

## 6. Empfehlung

Den Rauschweg aufgeben, C₂ ≥ 0 nicht beweisen. Brauchbar bleibt eine Lehre für andere Wege: **Bei leicht verrauschten Merkmalen gewinnt nahe am Rand der falsche Baum** (k = 1000: noch bei r = 0,98). Ein Beweis der Vermutung muss also benutzen, dass die Merkmale *genau* k Änderungen auf T haben. Er darf keinen Schritt enthalten, der auch für leicht gestörte Merkmale gelten würde.

## 7. Wiederholen

```
cd rauschweg-gegensuche
python3 exact.py 200      # exakt, rund 1 min, nur Standardbibliothek
bash run.sh               # alles, rund 6 min auf 4 Kernen; brute.cpp braucht AVX-512 (VPOPCNTDQ)
```
Ausgaben in `ergebnisse/`. Suchen mit Zeitgrenze liefern je nach Rechner andere Umfänge.

**Was ein Prüfer besonders ansehen sollte:** `brute.cpp` (setzt voraus, dass sich die Längen auf S und T höchstens um 1 unterscheiden, das Programm prüft es) und ob F(1/20) < 0 wirklich N widerlegt (Definition in `../rauschweg/BERICHT.md`, Abschnitt 1).

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6. **Quellen:** Aussage N, Produktformel und das Paar mit n = 15 aus `../rauschweg/`. Aus dem Repo von Pomirleanu wurde nichts benutzt.
