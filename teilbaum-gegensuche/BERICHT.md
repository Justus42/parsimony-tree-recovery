# K ist in der aufgeschriebenen Form falsch, ab k = 5 aber nicht widerlegt

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 9. Auftrag: die Vermutung K aus `../teilbaum-fassung/BERICHT.md` (Pull Request 150) widerlegen. **K fällt bei n = 10, k = 3, a = 1 und, wichtiger, bei n = 15, k = 4, a = 0.** Für Fischers Vermutung ist das **kein** Gegenbeispiel: T gewinnt in allen Fällen. **Ab k = 5 (n ≥ 18) fand ich keinen Verstoß.** Kein Mathematiker hat geprüft, nichts steht in Lean, keine andere Sitzung hat gegengelesen.

## 0. Kurz

| Frage | Ergebnis | Art |
|---|---|---|
| K mit a ≥ 1 | **falsch** bei n = 10, dort für jedes ungerade k von 3 bis 39 mit n + 2a = 3k + 3 | exakt |
| K mit a = 0, nur das braucht die Vermutung | **falsch** bei n = 15, k = 4, zwei Paare | exakt, zwei Verfahren |
| K mit a = 0, k ≥ 5 | **kein Verstoß** | ein Nachbartausch: n = 18 und 21 vollständig, bis n = 600 gesucht. Mehrere Umbauten: Suche |
| Bauarten, mit denen V und N fielen | kein Verstoß | V: exakt, n = 12 bis 40. N: in der Suche enthalten |
| Genügt eine schwächere Fassung? | **Ja, möglich:** K nur für a = 0 und k ≥ 5 | offen, Abschnitt 4 |

## 1. Die Gegenbeispiele

K: Man sieht nur die Farben auf C, einer Seite einer Kante von T, und würfelt den Rest U aus. Behauptet war Σ_x π_C w(x)·W(x) ≥ 0 für n + 2a ≥ 3k + 3. Zahlen in den Bäumen sind Blöcke, „Kirsche“ heißt zwei Nachbarblätter.

| | Blöcke | U | k, a | Wert von K | Vorsprung (alles sichtbar) |
|---|---|---|---|---|---|
| A | 0 bis 4 Kirschen, n = 10 | Kirsche 0 | 3, 1 | **−1** | 8 |
| B | 0 ein Blatt, 1 bis 7 Kirschen, n = 15 | Blatt 0 | 4, 0 | **−7** | 40 |
| C | 0 ein Dreier, 1 bis 6 Kirschen, n = 15 | Dreier 0 | 4, 0 | **−3/2** | 40 |

    A:  T = (0,((4,3),(1,2)))                    S = (0,(2,(4,(1,3))))
    B:  T = (0,(1,(2,(3,(4,(5,(6,7)))))))        S = (0,(1,(2,(3,(4,(6,(5,7)))))))
    C:  T = (0,((((3,(1,4)),5),6),2))            S = (0,((6,(((4,3),1),5)),2))

**B ist der klarste Fall:** T ist eine Kette aus sieben Kirschen mit einem einzelnen Blatt an einem Ende. S entsteht durch einen einzigen Nachbartausch am anderen Ende. Man muss nur das eine Blatt auswürfeln, 14 von 15 Blättern bleiben sichtbar, und S liegt vorn.

**Zwei Verfahren** (`exact.py`, ganze Zahlen, kein gemeinsamer Code, beide aus dieser Sitzung): Auszählen aller 2ⁿ Färbungen mit Sankoffs Algorithmus, und Rechnung mit Fitch-Nachrichten ganzer Blöcke. Beide geben dieselben Werte.

**Woran es liegt (Deutung).** Kirschen sind der Fall, in dem der Vorsprung am wenigsten Luft hat. Das kennt man von M (`../gegensuche-v-und-m/BERICHT.md`, Abschnitt 3: nur Kirschen kosten nichts). Alle drei Bäume bestehen fast nur aus Kirschen. Das Auswürfeln nimmt den kleinen Rest weg.

**Warum es vorher nicht auffiel.** Vollständig gerechnet war K nur bis n = 9. Die Suche ab n = 10 war dünn und hat A übersehen.

## 2. Ab k = 5: kein Verstoß

**Ein einzelner Nachbartausch.** Sichtbare Blöcke gehen nur mit ihrer Größe ein, ihre Form ist egal. Deshalb lassen sich alle Fälle aufzählen (`nni.cpp`, Gleitkomma; U aus zwei ganzen Blöcken exakt in `exact.py`). Angegeben ist das kleinste Verhältnis K-Wert durch Vorsprung.

| n, k, a | Fälle | K < 0 | kleinstes Verhältnis |
|---|---|---|---|
| 12, 3, 0 | 1.981 | 0 | 0,125 |
| 13, 4, 1 | 4.017 | 0 | **0** (Gleichheit bis auf Rundung) |
| 15, 4, 0 | 16.278 | **2** (B und sein Spiegelbild) | −0,175 |
| 16, 5, 1 | 32.647 | 0 | 0,122 |
| 18, 5, 0 | 130.918 | 0 | **0,075** |
| 21, 6, 0 | 1.048.365 | 0 | 0,103 |

Darüber nur Suche, Rand n = 3k + 3, a = 0:

| n | 24 | 30 | 45 | 60 | 150 | 600 |
|---|---|---|---|---|---|---|
| kleinstes gefundenes Verhältnis | 0,121 | 0,141 | 0,161 | 0,169 | 0,184 | 0,187 |

**Es wird mit n nicht knapper, sondern lockerer.** Das ist der Unterschied zu N, wo es mit n immer schlimmer wurde. Knapp ist immer dieselbe Bauart: ein Tausch zwischen drei Kirschen, zwei oder drei weitere Kirschen auf dem Weg zu U.

**Mehrere Umbauten** (`blocks.cpp`, 7 bis 10 Blöcke, beliebige S auf diesen Blöcken; `big_blocks.cpp`, Blöcke bis 1.000 Blätter). In den Läufen bei n = 10 und 15 finden sie die Verstöße sofort und zu Zehntausenden. Bei n = 11 bis 14, 16, 17, 18, 21 und 24 bis etwa 2.000 fanden sie keinen. Außerhalb des Bereichs (Gegenprobe, n + 2a = 3k + 1 und 3k + 2) finden sie viele.

**Kleine und große Teilbäume getrennt**, a = 0:

| Ausschnitt | Verstöße |
|---|---|
| U höchstens 4 Blätter, n ≥ 18 | 0 |
| C höchstens 16 Blätter, n ≥ 40 bis etwa 2.000 | 0 |
| U und C je mindestens ein Viertel der Blätter, n ≥ 18 | 0 |

Bei einem Nachbartausch und n = 60 ist das Verhältnis 0,27 für |U| = 1, 0,24 bis 0,25 für kleines U und 0,17 für großes U.

**Bauart von V** (Raupe, eine Kirsche wandert ans andere Ende, `walking.py`, exakt, jeder Teilbaum U, n = 12 bis 40, k = 1, 2, 3 und am Rand): kein Verstoß. Am Rand ist das kleinste Verhältnis 0,15 bis 0,18. Bei festem kleinem k fällt es etwa wie 1/n (0,007 bei n = 40, k = 1), bleibt aber positiv.

**Bauart von N** (zwei Kirschen zwischen zwei großen Hälften): ein Nachbartausch, also in der Suche oben enthalten. Buschigkeit nützt hier nichts, weil sichtbare Teilbäume ihre volle Auskunft behalten.

## 3. Was nicht abgedeckt ist

- Ab n = 10 ist nichts für alle Paare vollständig, ab n = 18 nur ein einzelner Nachbartausch bei n = 18 und 21.
- Mehrere Umbauten mit mehr als 10 Blöcken sind nicht gerechnet. Die Suche ist dort dünn (n = 18: je Lauf 26.000 bis 109.000 Auswertungen) und landet nicht bei jedem Start beim selben kleinsten Wert.
- Alles in Abschnitt 2 außer `walking.py` und den Zweier-Blöcken ist Gleitkomma.

## 4. Genügt eine schwächere Fassung?

**Ja, als Aussage.** Für Fischers Vermutung braucht man K nur mit a = 0. T, S, n und k bleiben fest, während C wächst. Deshalb schadet es nicht, wenn K für andere n oder k falsch ist. k ≤ 4 ist auf anderem Weg behauptet (`../kleine-k/BEWEIS.md`, ohne Lean).

> **K₅ (vermutet).** K gilt für a = 0, k ≥ 5 und n ≥ 3k + 3.

Zwei Vorbehalte:
1. K₅ ist für C = alle Blätter wieder nur „≥ 0“. Für den Sieg von T muss man dort „> 0“ verlangen.
2. **Ein Beweis muss die Ausnahmen sehen.** Er muss benutzen, dass a = 0 und k ≥ 5 ist, sonst würde er auch A, B oder C beweisen. Ein Schritt, der k senkt oder a erhöht, führt in den Bereich, in dem K falsch ist. J★ macht genau so einen Schritt (a wird a + 1). Beides lässt sich also nicht einfach verbinden.

## 5. Empfehlung

K nicht mehr in der allgemeinen Form verwenden. K₅ ist nach diesen Zahlen noch offen und hat für große n Luft, mindestens etwa 7 % des Vorsprungs bei einem Nachbartausch. Ob sich ein Beweisversuch lohnt, hängt an Vorbehalt 2: Man bräuchte einen Schritt nur in C, bei festem k und a.

## 6. Wiederholen

```
cd teilbaum-gegensuche
python3 exact.py        # die Gegenbeispiele, 2 s, nur Standardbibliothek
bash run.sh             # alles, rund 7 min auf 4 Kernen, braucht g++
```
Ausgaben in `ergebnisse/`. „best“ in `blocks.txt` und `big_blocks.txt` ist K-Wert durch Summe der Beträge mal (n + 2a), nur das Vorzeichen und Vergleiche untereinander zählen. Suchen liefern je nach Rechner andere Umfänge.

**Sicherheitsfilter:** In Pull Request 150 hatte ein Filter die Beweisarbeit an K gestoppt. Bei dieser Gegensuche griff keiner.

**KI-Nutzung:** Text und Programme stammen von Claude Opus 5.6. **Quellen:** K aus `../teilbaum-fassung/`, die Bauart von V aus `../gegensuche-v-und-m/`, die von N aus `../rauschweg-gegensuche/`. Aus dem Repo von Pomirleanu wurde nichts benutzt.
