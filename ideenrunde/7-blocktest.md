# Ideenrunde, siebter Auftrag: vier Ideen an Paaren aus vielen Kopien kleiner Blöcke

Stand 24.12.2026, Claude Opus 5.6, Gegenspieler. **Nichts ist bewiesen, höchster Status „vermutet“.** Nicht gegengelesen, kein Mathematiker hat geprüft.
Anlass: Dots dritte Idee hielt bis 33 Blätter und fiel erst bei 24 Kopien eines Achterblocks (n = 192). Der Paarfluss ist nicht Teil dieses Auftrags.

## 1. Ergebnis

**Keine der vier Ideen fällt.** Zur Vermutung selbst fand sich auch kein Gegenbeispiel. Die Abstände sind aber sehr verschieden:

| Idee | gebraucht | knappster Wert | wo | Trend mit der Kopienzahl |
|---|---|---|---|---|
| **BV** | Abstand > 0 (Nachbarbaum = 1) | 0,927, im Grenzfall 0,904 | oberste Stufe, n = 3k + 3, vier Kirschen je Block | sinkt langsam und bleibt bei 0,90 stehen |
| **BV⁺** | Abstand ≥ 0 (Nachbarbaum = 1) | 0,859 bei n = 2.048, im Grenzfall etwa 0,81 (Überschlag) | n = 3k + 2, derselbe Block | sinkt langsam, bleibt positiv |
| **C½** | ρ ≤ 2 | 1,111 bei einer Kopie, 1,016 ab zwei Kopien | n = 9, k = 2 und n = 18, k = 5 | geht gegen 1, viele Kopien helfen also |
| **Brücke** | fester Bruchteil β > 0 | 0,77 bei Blöcken, **0,34 bei großen, ganz verschiedenen Bäumen** (Stichprobe) | **unterhalb** des Rands, k etwa n/20 bis n/10 | bei festem Block stabil, sinkt mit der Größe des Umbaus, scheint bei etwa 1/3 stehen zu bleiben |
| **Flächen-Systeme** | Wert ≥ 0 | 0 (bei G = T) | siehe Abschnitt 6 | an Baumpaaren nur J★ prüfbar, dort kein Verstoß |

**Für den Skeptiker in einem Satz:** Viele Kopien bringen BV, C½ und J★ nicht in Gefahr, die Brücke gilt nur noch mit einem Bruchteil von höchstens etwa 0,34, und bei den Flächen-Systemen bleibt die eigentliche Sorge (mehr als zwölf Blöcke) offen.

## 2. Was gerechnet wurde

T und S bestehen aus r Kopien eines Blocks, in T als A angeordnet, in S als B, darüber dasselbe Skelett (gleichmäßig verzweigt oder Kette). Ein Platz im Block ist ein Blatt oder ein gemeinsamer Teilbaum.

- **Zufall, exakt in ganzen Zahlen:** 607.804 Ziehungen (Wiederholungen möglich). Darin 214.259 mit 3 bis 8 Einzelblättern je Block, 3 bis 12 Kopien, n ≤ 84; 299.743 mit 3 bis 6 Plätzen zu 1 bis 4 Blättern, n ≤ 100; 93.802 mit 3 oder 4 Blättern und 12 bis 32 Kopien. **Verstöße: 0** bei allen Ideen und bei der Vermutung.
- **Gezielte Suche** je Idee, 1 bis 24 Kopien, n bis 200 (Gleitkomma mit 19 Stellen).
- **Dots Block** bis 192 Kopien (n = 1.536), die knappsten Blöcke bis n = 3.072 (Gleitkomma).
- **Grenzfall unendlich vieler Kopien** für BV und Brücke, über exakte Mittelwerte statt ganzer Verteilungen.

**Kontrollen.** `verify.py` ist ein zweites, getrennt geschriebenes Programm (Kosten je Wurzelfarbe statt Fitch-Mengen, ganze gemeinsame Verteilung in großen ganzen Zahlen, Färbungen und Zerlegungen einzeln aufgezählt).
12 von 12 Vergleichsfällen mit 9 bis 14 Blättern stimmen überein, die Brücke dabei in den vier Fällen mit 9 und 10 Blättern. Dots Block mit 24, 32 und 54 Kopien ist damit auch exakt bestätigt, ohne die Brücke.

**Dots Block** (gleichmäßiges Skelett). Er ist für alle vier Ideen harmlos:

| Kopien | n | BV-Quotient | Abstand BV (Nachbar = 1) | C½, größtes ρ | J★ ab dem Rand, Anteil am Vorsprung | Brücke am Rand |
|---|---|---|---|---|---|---|
| 12 | 96 | 1,149 | 4,48 | 0,981 | 0,274 | 17,1 |
| 24 | 192 | 1,072 | 4,47 | 0,991 | 0,262 | 18,3 |
| 54 | 432 | 1,031 | 4,47 | 0,996 | 0,255 | 19,0 |
| 192 | 1.536 | 1,009 | 4,46 | 0,999 | 0,251 | 19,5 |

## 3. BV und BV⁺

Der Quotient (j+1)h_{j+1} / ((n−5−2j)h_j) geht für **jedes** Paar mit wachsendem n gegen 1, auch beim Nachbarbaum. Allein sagt er wenig. „Abstand“ heißt hier deshalb: (Quotient − 1), geteilt durch denselben Wert beim Nachbarbaum (2,2,2,n−6).

**Die fremden Zahlen von Justus:**
- **Bestätigt:** 1,049 bei n = 72, j = 22 gibt es wirklich, und zwar bei 12 Kopien des Tauschs (((0,1),(2,3)),(4,5)) gegen (((0,1),(4,5)),(2,3)). Exakt 1,04900 mit Kette und 1,04876 mit gleichmäßigem Skelett, zwei Programme.
- **Bestätigt:** kein Verstoß an Dots Block mit bis zu 32 Kopien, hier exakt bis 54.
- **Bestätigt in der Sache:** kein Verstoß an Zufallspaaren derselben Bauart. Es sind eigene Paare, die 183.000 fremden lagen mir nicht vor.
- **Nicht das Minimum dieses Bereichs:** Mit denselben Grenzen gibt es kleinere Quotienten, 1,0456 bei n = 72 (9 Kopien, Achterblock aus dem Tausch und einer Kirsche) und 1,0384 bei n = 84 (12 Kopien, Tausch und ein Blatt). Beide exakt mit zwei Programmen. Ein Verstoß ist das nicht.

**Der knappste Block** sind vier Kirschen, ((a,b),c),d gegen (a,(b,c)),d, auf gleichmäßigem Skelett:

| Kopien | n | Abstand BV | | Kopien | n = 3k + 2 | Abstand BV⁺ |
|---|---|---|---|---|---|---|
| 6 | 48 | 1,014 | | 4 | 32 | 1,122 |
| 24 | 192 | 0,979 | | 16 | 128 | 0,981 |
| 96 | 768 | 0,948 | | 64 | 512 | 0,909 |
| 384 | 3.072 | 0,927 | | 256 | 2.048 | 0,859 |

**Grenzfall.** Sei ω der Schwerpunkt des Profils h minus (n−5)/3. Dann gilt exakt ω = 17/18 − (−1/2)ⁿ⁻¹/9 + E[(s−t)²·(t + (s−t)/3 − E t)] / E[(s−t)²] (kurze Umrechnung aus U1 in `../freie-ideensuche/BERICHT.md`, numerisch an mehreren Paaren bestätigt). M heißt ω ≥ 0.
Für große n verlangen BV und Fischer am Rand ω ≥ 0 und BV⁺ verlangt ω ≥ 1/9, der Nachbarbaum hat 2/9 (Überschlag mit Glockenkurve, kein Beweis).
Bei unendlich vielen Kopien ist der kleinste gefundene Wert **ω = 0,2009** (Suche mit 4 bis 8 Plätzen), also 90 % des Nachbarbaums. Die Suche mit 7 und 8 Plätzen war dünner und fand nichts Kleineres.

**Warum viele Kopien hier wenig ausrichten (Überlegung, kein Beweis).** Bei weit getrennten Umbauten addieren sich Zähler und Nenner in ω. ω ist dann ein gewichtetes Mittel der einzelnen Werte und kann nicht unter den kleinsten fallen. Nur die Kopplung über das Skelett drückt es, beim Vierkirschenblock von 0,222 auf 0,201.
Dots getrennte Flüsse haben diese Eigenschaft nicht, dort wächst der Verlust mit der Zahl der Kopien.

## 4. C½

Geprüft an jeder Kirsche aus zwei Blöcken (Einzelblätter oder gemeinsame Teilbäume, bis rund 30 Blätter), geändert in der ersten, mittleren oder letzten Kopie, alle Stufen im Bereich.

| Kopien | 1 | 2 | 6 | 24 |
|---|---|---|---|---|
| größtes ρ (gezielte Suche) | 1,111 (n = 9) | 1,016 (n = 18) | 1,003 (n = 54) | 1,001 (n = 192) |

Zum Vergleich: Der Autor fand 1,129 bei n = 12 ohne Kopien. Der Grund für den Trend ist einfach: C½ ändert nur **eine** Kopie, die übrigen verdünnen den Effekt. **Viele Kopien sind für C½ also kein harter Test.** Hart wäre ein einzelner großer, verzweigter Umbau. Bis 9 Blöcke und n = 90 fand die Suche dort nichts über 1,111.

## 5. Brücke

Wert = D_{k,2}/C_k, geteilt durch denselben Quotienten beim besten Nachbarbaum. Gebraucht wird ein festes β > 0 für alle Paare.

1. **Am Rand** ist der Vierkirschenblock am knappsten: 0,966 (n = 96), 0,929 (n = 384), 0,890 (n = 3.072). Das ist die Abnahme, die `3-verallgemeinern.md` als größtes Risiko nennt. **Sie hört auf:** Der Grenzwert ist 0,868, nicht 0. Beim dort untersuchten Tausch (2,2,2) lief n nur bis 576.
2. **Unterhalb des Rands ist die Brücke knapper.** Das hat der erste Bericht kaum geprüft. Bei unendlich vielen Kopien und k zwischen 0,18n und 0,22n:

   | Plätze im Block | 6 | 7 | 8 | 9 |
   |---|---|---|---|---|
   | kleinster Wert (Suche) | 0,853 | 0,813 | 0,789 | 0,773 |

   Verschachtelt man die Umbauten (Block im Block), sinkt der Wert nur wenig weiter (0,853, 0,838, 0,829).
3. **Große, ganz verschiedene Bäume** (keine Kopien, zwei Ketten aus Kirschen in zufälliger Reihenfolge, **Stichproben von Färbungen, nicht exakt**, Fehler unter 0,01):

   | n | 120 | 480 | 1.920 | 6.000 | 24.000 | 120.000 |
   |---|---|---|---|---|---|---|
   | Wert bei k = 0,10n | 0,64 | 0,47 | 0,404 | 0,374 | 0,358 | 0,349 |

   Der kleinste gemessene Wert ist 0,344 (k = 0,06n, n = 120.000).

**Lesart.** β darf nach diesen Stichproben höchstens etwa 0,34 sein. Als Endwert erwarte ich 1/3, das passt zu einer einfachen Überlegung (kein Beweis): Bei wenigen Farbwechseln sieht S lauter zufällige Farben, zwei Farben kosten dann 1/3 je Einheit, sehr viele Farben fast 1. Ein Abfall auf 0 ist nicht zu sehen.
Ausgeschlossen ist er nicht, denn bei großen Paaren wurden nur zwölf Bauarten probiert, ohne gezielte Suche. Als Aussage „mit β nahe 1“ ist die Brücke erledigt, als Aussage „mit irgendeinem β“ lebt sie.

## 6. Flächen-Systeme

**Was an Baumpaaren prüfbar ist.** Vermutung F spricht über alle Systeme G in K₂. Echte Bäume S sind nur ein Teil davon, und für sie ist F **genau J★**. Ein Baumpaar kann F also nur widerlegen, indem es J★ widerlegt. Hält J★ an allen Baumpaaren, sagt das über die zusätzlichen Systeme **nichts**.

- **J★ an Baumpaaren:** kein Verstoß in den 607.804 Ziehungen, an Dots Block und in der gezielten Suche (alle Stufen k bis 1,5n, je Stufe das kleinste erlaubte a). Ab dem Rand bleiben mindestens 16,9 % des Vorsprungs übrig (n = 60, 3 Kopien), bei 24 Kopien mindestens 24 %, die Werte laufen gegen 25 %.
  Bei k = 1 kann der Rest genau 0 sein, das erlaubt J★.
- **Die ganze Klasse K₂** (Programm des Autors, Lösung für alle G zugleich), nur die Vermutung selbst, T aus zwölf gleich großen Blöcken: kein negativer Wert.

  | Blattzahl je Block | 1 | 2 | 3 | 4 | 6 |
  |---|---|---|---|---|---|
  | n, k | 12, 3 | 24, 7 | 36, 11 | 48, 15 | 72, 23 |
  | untere Schranke, geteilt durch den kleinsten Vorsprung eines Nachbarbaums | −9·10⁻⁷ | −5·10⁻⁸ | −3·10⁻⁷ | −3·10⁻⁶ | −5·10⁻⁸ |

  Die Schranken sind bis auf Rechengenauigkeit 0. Ab drei Blättern je Block reicht die Genauigkeit nicht für den strengen Schluss „≥ 0“.
- **J★ in der ganzen Klasse mit zwölf Kirschen** (n = 24, k = 7): auch hier nicht fertig. Ein schnellerer Löser (HiPO) verlangt 18,2 GB Speicher, der Container hat 15.
- **Nicht geprüft:** 13 und mehr Blöcke, also genau der Test, den der Autor selbst als nächsten nennt. Bei 16 Blöcken wären es nach Überschlag mehrere Millionen Unbekannte. K₁ fiel erst bei zwölf Blöcken. Für K₂ bleibt diese Sorge bestehen.

## 7. Grenzen

- Alle Kopien eines Paars sind gleich. Mischungen verschiedener Blöcke sind nicht gerechnet.
- Blöcke mit mehr als 9 Plätzen kommen nur in den Stichproben zur Brücke vor.
- Exakt in ganzen Zahlen sind die Zufallspaare und die Fälle in `verify.txt`. Bei J★ ist dort nur der letzte Schritt (Faktor (1+2z)ᵃ) Gleitkomma, in `verify.py` auch der exakt. Suchen und große n sind Gleitkomma. Wo beide Programme liefen, stimmten sie auf 5 Stellen.
- Nach dem Muster von Dot gilt weiter: Kein Gegenbeispiel in Suchen ist nur ein Hinweis.

## 8. Wiederholen

`sh 7-programme/run.sh` erzeugt alle Tabellen (etwa 20 Minuten, 4 Kerne), Ausgaben in `7-programme/ergebnisse/`. Suchen mit Zeitgrenze geben auf anderen Rechnern leicht andere Werte.

| Programm | Inhalt |
|---|---|
| `repeat.cpp`, `blocks.h` | alle Ideen für ein Paar, Zufall, gezielte Suche |
| `verify.py` | zweites Programm, exakt |
| `limit.cpp` | ω im Grenzfall |
| `bridge_limit.cpp`, `bridge_nested.cpp` | Brücke im Grenzfall, auch verschachtelt |
| `bridge_sample.cpp` | Brücke an großen Paaren, Stichproben |
| `faces_sizes.py` | K₂ mit zwölf Blöcken, benutzt `2-programme/holes2.py` unverändert |

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6. **Quellen:** dieses Repo, Dots Bericht (Block und Skelett), keine Literatursuche.
