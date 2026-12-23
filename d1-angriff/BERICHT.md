# Angriff auf Vermutung D₁: Sie ist falsch

Stand 23.12.2026, Claude Opus 5.6, Rolle Gegenspieler, Runde 6. Kein Mathematiker hat geprüft. Alles hier ist Rechnung. Die Gegenbeispiele sind exakt gezählt, die Aussagen „hält“ sind nur Suche.

**Bezeichnungen** wie in `versuche/behauptung-d-mittel.md` (Pull Request 77). E(S) = Σ (l(x,S) − l(x,T)) über A_k(T). *Block*: größter gemeinsamer Teilbaum. *Umhängen*: einen Teil von S abschneiden und woanders ansetzen.
*Passende Stelle* für Block B: eine Kante, deren Blattaufteilung es in S − B und in T − B gibt. *Abstand*: Zahl der inneren Knoten bis zum richtigen Platz von B in T. *Wert* = bester Gewinn · n/|A_k(T)|. Zum Vergleich: Der knappste Nachbarbaum hat für große k den Wert 1/32 = 0,031.
Überall ist n = 3k + 3.

## 1. Ergebnis

| Regel: S ≠ T lässt sich echt verbessern durch … | Status |
|---|---|
| D₁: einen Block an eine passende Stelle im Abstand ≤ 1, ab k = 6 | **widerlegt durch Rechnung für jedes k von 6 bis 31**, exakt gezählt |
| einen Block an **irgendeine** passende Stelle, ab k = 6 | **widerlegt durch Rechnung für k = 9 bis 14**, exakt gezählt |
| einen Block an eine beliebige Stelle (Regel R, `umhaengen-suche/`) | hält in der Suche bis k = 16, kleinster Wert 0,0019 |
| Behauptung D: irgendein Umhängen | hält in der Suche bis k = 14, kleinster Wert 0,0092 |

**Für die Hauptvermutung ist nichts davon ein Gegenbeispiel.** Bei allen Paaren gewinnt T deutlich (E(S) > 0). **D selbst verletzt keines der Paare:** Bei allen 26 Paaren zu D₁ hilft schon ein Block im Abstand 2 deutlich (Wert 0,146 bis 0,218, exakt, `ergebnisse/exact_d1_radius2.txt`), bei den sechs Paaren aus Abschnitt 3 ein Block an einer nicht passenden Stelle (Wert 0,008 bis 0,020).
D₁ und die zweite Regel scheiden als Weg zu D aus. Der Effekt verschwindet auch nicht bei großem k: Der Wert liegt ab k = 10 zwischen −0,030 und −0,038.

## 2. Die Gegenbeispiele

Je ein Paar für k = 6 bis 31 steht in `gegenbeispiele_d1.txt` („k Größen T S“), die exakten Gewinne in `ergebnisse/exact_d1.txt`.

| (n, k) | Blöcke | E(S) | bester Gewinn Abstand 0 / 1 | Wert |
|---|---|---|---|---|
| (21, 6) | 11 | 30.728 | −48 / −304 | −0,002 |
| (24, 7) | 12 | 251.904 | −2.112 / −2.640 | −0,013 |
| (27, 8) | 12 | 1.829.952 | −9.088 / −20.896 | −0,008 |
| (30, 9) | 13 | 14.499.424 | −169.280 / −301.920 | −0,021 |
| (45, 14) | 18 | 359.018.162.304 | −5.607.913.856 / −7.554.634.624 | −0,038 |
| (96, 31) | 40 | rund 2,9·10²⁶ | beide < 0 | −0,035 |

Das kleinste:

    T = (0,(7,((8,4),(((10,(2,((3,6),9))),1),5))))
    S = (0,(6,(3,(7,(9,(2,(10,(1,(4,(8,5)))))))))),   Größen 2,1,1,2,2,2,2,2,2,2,3

Auch mit zwölf Blöcken aus je genau zwei Blättern gibt es eines bei (24, 7). Bei (21, 6) mit zehn Zweierblöcken und einem einzelnen Blatt fand die Suche über alle 98 Muster von T keines (kleinster Wert 0,003).

**Bauplan.** T ist eine lange Kette mit einem kleinen Baum an jedem Ende, zum Beispiel den Kirschen (0,7) und (3,6). In S sitzt das eine Ende auf der falschen Seite und ist mit dem anderen vermischt: (0,6), dann 7, dann 3. Die Kette dazwischen ist gleich.
Das ist das Muster „zwei vertauschte Kirschen“ aus dem dritten Paar dort. Einen einzelnen Block zurück zu seinem Partner zu hängen trennt ihn von dem anderen falsch sitzenden Block und kostet mehr, als es bringt. Eine längere Kette macht das nicht besser. So lässt sich jedes Beispiel von k auf k + 1 verlängern.
*Dass es für jedes k ≥ 6 so weitergeht, ist vermutet, nicht bewiesen.*

## 3. Wenn alle passenden Stellen erlaubt sind

Bei (30, 9) mit 13 Blöcken ist der beste Gewinn an passenden Stellen der Reihe nach −14.592, −48.384, −113.312, −587.968, −889.248, −1.630.272, −1.802.688, −154.528 und 0 (Abstand 0 bis 8). Null heißt: kein echter Gewinn. Echt negativ wie bei D₁ ist es hier also nicht.
Dieselbe Bauart gibt Paare für k = 10 bis 14 (`gegenbeispiele_jede_stelle.txt`, `ergebnisse/exact_any_common_place.txt`). Ein einzelner Block an einer *nicht* passenden Stelle bringt bei (30, 9) noch 66.768, das beste Umhängen eines größeren Teils 1.412.160.
**Man muss also Schritte zulassen, die S nicht erkennbar näher an T bringen, oder größere Teile bewegen.**

## 4. Regel R und Behauptung D

- **Regel R** (ein Block, beliebige Stelle). Von k = 7 bis 10 fällt der kleinste gefundene Wert: 0,0081, 0,0038, 0,0028, 0,0019. Danach steigt er wieder, auch wenn man weitere Blöcke erzwingt. Nicht widerlegt, aber als Ziel eines Beweises sehr knapp.
- **Behauptung D** (`d1_search` und `chain_search`, alle Umhängungen von S). Kein Paar mit Wert ≤ 0. Mit mehr Blöcken wird es knapper:

  | Blöcke | 11 | 12 | 13 | 15 | 16 | 17 |
  |---|---|---|---|---|---|---|
  | k | 6 | 7 | 10 | 11 | 13 | 14 |
  | kleinster Wert | 0,033 | 0,024 | 0,016 | 0,012 | 0,0092 | 0,0100 |

  D kann also deutlich knapper sein als der Vergleich mit dem knappsten Nachbarbaum (0,031). Ob der Wert für noch mehr Blöcke positiv bleibt, ist offen. Diese Suche ist ab 16 Blöcken dünn (rund 2.000 Paare je Schritt).
  Die knappsten Paare sehen wieder so aus: zwei gemischte Enden, dazwischen eine Kette. Das knappste steht in `knapp_fuer_d.txt`, exakt gezählt in `ergebnisse/exact_claim_d.txt`.
- **Viele gleiche kleine Umbauten** an allen Enden eines balancierten Baums (`many_ends.py`, bis 48 Blöcke, k = 31) sind harmlos: Schon der richtige Platz (Abstand 0) hilft, Wert 0,033 bis 0,107.

## 5. Kontrollen

- Alle Programme geben für die drei bekannten Paare bei k = 3, 4, 5 die Gewinne −2/14, −8/0 und −40/−40 aus der dortigen Tabelle. `d1_search` findet Paare für k = 4 und k = 5 auch selbst.
- Drei verschieden geschriebene Zählweisen, kein übernommener Code: `d1_search.cpp` (Fitch auf Bitebenen über alle Blockzustände), `verify_d1.py` (Sankoff über alle 2^n Merkmale, einzelne Blätter, auch Stellen im Inneren anderer Blöcke), `frontier.py` (Blöcke nacheinander hinzufügen, ganze Zahlen).
  Für die Paare der Tabelle mit k = 6, 7 und 8 stimmt `verify_d1.py` mit `frontier.py` überein. Ab k = 9 stützt sich die Zählung der Liste auf `frontier.py`. An sieben weiteren Paaren mit k = 8 bis 11 stimmt es mit `d1_search` überein. Alle Programme stammen von derselben Sitzung.
- Stellen im **Inneren** eines anderen Blocks zählt nur `verify_d1.py` mit (k = 6 bis 8, auch dort kein Gewinn). Für D₁ kommen davon nur Stellen in einem Block infrage, der mit B in T eine Kirsche bildet. `inside.py` zählt sie exakt, für jede Form dieses Blocks: Bei allen 26 Paaren schaden sie (`ergebnisse/exact_d1_inside.txt`). In Abschnitt 3 sind Stellen im Inneren anderer Blöcke nicht mitgezählt.
- `chain_search.cpp` rechnet in Gleitkomma und dient nur zum Finden.

## 6. Grenzen

- „Hält“ heißt: Gezielte Suche fand nichts. `chain_search` sieht nur Paare, die sich Block für Block mit wenigen offenen Kanten abarbeiten lassen, also vor allem kettenartige.
- Ob D₁ mit einer größeren festen Schranke für den Abstand ab größerem k gilt, ist durch Abschnitt 3 für k = 9 bis 14 beantwortet (nein), für größere k offen.

## 7. Wiederholen

```
cd d1-angriff
python3 frontier.py check 1 < gegenbeispiele_d1.txt            # alle Gegenbeispiele zu D1, exakt, etwa 20 s
python3 inside.py < gegenbeispiele_d1.txt                      # Stellen im Inneren von Blöcken, etwa 1 min
python3 frontier.py check 99 < gegenbeispiele_jede_stelle.txt  # Abschnitt 3
head -2 gegenbeispiele_d1.txt | python3 verify_d1.py           # Sankoff, wenige Sekunden
g++ -O3 -march=native -fopenmp -std=c++17 d1_search.cpp -o /tmp/d1        # braucht AVX-512
/tmp/d1 eval < known.txt;  /tmp/d1 joint 11 6 21 90 77 1 3     # Blöcke k n Sekunden Startwert Abstand größter Block
g++ -O3 -march=native -ffast-math -fopenmp -std=c++17 chain_search.cpp -o /tmp/cs
head -3 gegenbeispiele_d1.txt | tail -1 | /tmp/cs grow 20 300 4 1 1       # verlängern
```
