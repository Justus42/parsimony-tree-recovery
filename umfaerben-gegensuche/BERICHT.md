# Gemittelte Störung gegen Vorsprung: Die Blattfassung fällt, die Kirschenfassung hält der Suche stand

Stand 23.12.2026, Claude Opus 5.6, Gegenspieler in Runde 7. Kein Mathematiker hat geprüft, nichts steht in Lean, niemand hat gegengelesen. **Für P⁺ oder Fischers Vermutung ist hier nichts bewiesen und nichts widerlegt.**
Auftrag: die offene Frage aus `umfaerben-alle-ordnungen.md`, Abschnitt 3 (liegt zu diesem Zeitpunkt noch nicht auf `main`), angreifen, und dasselbe für den Rest Br aus Satz 2 in `../gemeinsame-kirsche/BERICHT.md` rechnen.

## 0. Kurz

| Frage | Ergebnis | Status |
|---|---|---|
| Gibt es ein festes C mit Σ_y W_y ≤ C·(Vorsprung auf Stufe k) für alle Paare T ≠ S und alle n ≥ 3k + 3? | **Nein.** Schon für einen einzigen Nachbartausch gibt es kein solches C (Satz 2) | behauptet (Handbeweis), dazu exakte Zahlen bis n = 3078 |
| Ist die Störung im Mittel über die Blätter höchstens ein Viertel des Vorsprungs? | **Nein.** Bei n = 18, k = 5 ist sie das **1,20-Fache** des Vorsprungs | exakt, zwei Programme mit verschiedenen Verfahren |
| Wird der Rest Br, gemittelt über die passenden Enden von T, beliebig negativ gegen den Vorsprung? | **Kein Hinweis darauf.** Kleinster Wert ab Ordnung 2: −11/34 ≈ −0,32 (n = 14). In Ordnung 1 kommt er in einer Familie der −1 beliebig nahe | Rechnung |
| Was sollte ein Beweiser angehen? | Die Ungleichung (E) in Abschnitt 5, nicht die Blattfassung | vermutet, offen |

**Bezeichnungen.** t = l(x,T), s = l(x,S). D_k = Σ_{x: t = k}(s − k) ist der Vorsprung auf Stufe k. W_y zählt über die Färbungen der Blätter außer y mit k − 1 Änderungen in T − y, wie oft T − y an der Stelle y entschieden und S − y unentschieden ist, minus umgekehrt. F, u, w wie in `../gemeinsame-kirsche/`, die *Ordnung* j ist der Koeffizient bei w^j. „Quotient“ heißt Σ_y W_y / D_k.

## 1. Der Quotient wächst mit n

Ein Nachbartausch ((A,B),(C,D)) → ((A,C),(B,D)), dabei A, B, D je eine Kirsche und C ein ausgewogener Baum mit 3·2^h Blättern, k = (n − 3)/3 (`interchange.py`, exakt):

| n | 9 | 18 | 54 | 102 | 198 | 390 | 774 | 1542 | 3078 |
|---|---|---|---|---|---|---|---|---|---|
| Quotient | 7 | 21,6 | 42,6 | 55,0 | 70,0 | 89,5 | 116,0 | 152,6 | 203,4 |
| Quotient / n | 0,78 | 1,20 | 0,79 | 0,54 | 0,35 | 0,23 | 0,15 | 0,10 | 0,07 |

Die bisher bekannten 16 Paare hatten höchstens 2,06.

**Nach Familien** (`families.py`, exakt; Suche `worst.cpp`; „Rand“ heißt k = ⌊(n − 3)/3⌋):

| Familie | Quotient am Rand | wächst mit n? |
|---|---|---|
| ein Nachbartausch, langer Block ausgewogen | 7 bis 203 | ja, ohne Grenze (Satz 2) |
| ein Nachbartausch neben einer langen gemeinsamen Raupe | 7 (n = 9), 28,4 (n = 39), 36,9 (n = 360) | flacht ab |
| ein Block wandert von einem Ende einer gemeinsamen Kette zum anderen | 0,9 bis 13,7 (n = 15 bis 120) | ja, langsam |
| viele kleine Umbauten: M Dreierblöcke aus Kirschen, jeder umgebaut | 9,8 (n = 12), 22,8 (n = 24), 50,4 (n = 144) | ja, langsam |
| viele kleine Umbauten aus einzelnen Blättern | 0 bis 1,9 (n bis 96) | kaum |
| keine gemeinsame Kante (Suche) | 0,96 · 1,84 · 2,36 · 2,59 (n = 9, 12, 15, 18) | in diesem Bereich ja, bleibt klein |
| freie Suche über T und S | 7 · 13,5 · 17,8 (n = 9, 12, 15) | die besten Funde sind Nachbartausche mit kleinen geraden Blöcken |

Zur letzten Zeile: Bei n = 18 fand die freie Suche nur 19,6, also weniger als die 21,6 der Familie. Die Suchwerte sind dort keine Höchstwerte.

**Der Grund für die großen Werte.** Zweierlei kommt zusammen. Der Vorsprung eines Nachbartauschs mit kleinen geraden Blöcken ist am Rand winzig (n = 9: 1, n = 12: 4). Und die Störung klingt mit dem Abstand vom Umbau zu langsam ab: Je Verzweigung bleiben fast ⅔ übrig, in einem ausgewogenen Baum verdoppelt sich aber die Zahl der Blätter.

## 2. Die Störung in gemeinsamen Teilbäumen, exakt

Seien z > 0, ρ = (1 + √(1+8z))/2, σ = 1 − ρ. Für einen Teilbaum mit m Blättern sei x_m das Gewicht (z hoch Änderungen, über alle Färbungen) von „sendet eine bestimmte Farbe“ und y_m das von „unentschieden“.

> **Lemma 1.** y_m + ρx_m = ρ^m und y_m + σx_m = σ^m, unabhängig von der Form.

*Beweis.* Für ein Blatt ist x = 1, y = 0. Beim Zusammenfügen ist x = x₁x₂ + x₁y₂ + y₁x₂ und y = y₁y₂ + 2z·x₁x₂. Aus ρ² = ρ + 2z folgt y + ρx = (y₁ + ρx₁)(y₂ + ρx₂), ebenso für σ. ∎

Sei B ein gemeinsamer Block von T und S, also ein Teilbaum mit gleicher Form in beiden. Von außen kommt an B das Nachrichtenpaar (a, b) aus T und S an, gewichtet mit z hoch Änderungen von T. Dabei sei p das Gewicht aller Paare (Farbe, unentschieden), q das von (unentschieden, Farbe), c das von (Farbe, andere Farbe). Setze

    g₊ = √z·p + q + (1 + √z)·c,     g₋ = √z·p − q − (1 − √z)·c.

> **Satz 1.** Für ein Blatt y in B seien B₁, …, B_r die Teilbäume, die auf dem Weg vom oberen Ende von B zu y abzweigen, mit m₁, …, m_r Blättern. Dann ist
>
>     W_y(z) = [ (1 − √z)·g₊·Π(y_{m_i} + √z·x_{m_i}) + (1 + √z)·g₋·Π(y_{m_i} − √z·x_{m_i}) ] / (2√z).

*Beweis.* Gleiche Nachrichten bleiben gleich, also zählen nur p, q, c. An einem abzweigenden Teilbaum mit Gewichten x, y wird nach den Fitch-Regeln
p' = y·p + x·q + x·c, q' = z·x·p + y·q + z·x·c, c' = y·c.
(Beispiel: Aus (A, unentschieden) wird bei Nachbar B in T „unentschieden“ mit einer Änderung und in S die Farbe B, das ist der Summand z·x·p in q'.) Einsetzen gibt g₊' = (y + √z·x)·g₊ und g₋' = (y − √z·x)·g₋. Am Blatt ist W_y = p − q, und (1 − √z)g₊ + (1 + √z)g₋ = 2√z(p − q). ∎

`product.py` vergleicht die Formel für alle 1296 Wahlen von vier Blöcken aus sechs Formen exakt mit der direkten Summe. Keine Abweichung.

## 3. Es gibt kein festes C

> **Satz 2.** Zu jedem C gibt es einen Nachbartausch T → S und ein k mit n ≥ 3k + 3 und Σ_y W_y > C·D_k. Das gilt sogar mit drei festen Blöcken, wenn der vierte ein ausgewogener Baum ist.

*Beweis.* Halte z mit ¼ < z < 1 fest. Der dritte Block habe 3·2^h Blätter und entstehe durch h-maliges Verdoppeln aus einem Baum mit drei Blättern. Konstanten K, c > 0 dürfen von z und den festen Blöcken abhängen, nicht von h.

1. *Vorsprung nach oben.* Bei einem Nachbartausch ist |s − t| ≤ 1. Also ist Δ(z) = Σ_x z^t(s − t) ≤ Σ_x z^t ≤ K·ρ^n nach Lemma 1.
2. *Störung nach unten.* Sei r = ρ − 1 = −σ. Aus Lemma 1 folgt x_m = (ρ^m − σ^m)/(ρ − σ), y_m = ρσ(σ^{m−1} − ρ^{m−1})/(ρ − σ) und damit y_m ± √z·x_m = ρ^m·(r ± √z)/(1 + 2r)·(1 + O((|σ|/ρ)^m)). (Aus r² + r = 2z folgt r ≠ √z für z < 1.) Auf dem Weg zu einem Blatt des dritten Blocks zweigen Teilbäume mit 3·2^{h−1}, …, 6, 3 und dann höchstens zwei kleine Teilbäume ab. Die Fehlerfaktoren haben ein Produkt, das gegen eine positive Zahl konvergiert. Am dritten Block ist g₊ > 0, weil p, q, c ≥ 0 nicht alle null sind, und g₊ ist mindestens c·ρ^{Zahl der übrigen Blätter}. Mit λ = (r + √z)/(1 + 2r) ist der erste Teil in Satz 1 also mindestens c·λ^h·ρ^n. Der zweite Teil ist höchstens K·λ₋^h·ρ^n mit einem λ₋ < λ, wegen |r − √z| < r + √z. Für große h ist W_y(z) ≥ c·λ^h·ρ^n für alle 3·2^h Blätter des dritten Blocks. Für die höchstens beschränkt vielen anderen Blätter ist |W_y(z)| ≤ K·ρ^n. Zusammen: Σ_y W_y(z) ≥ c·(2λ)^h·ρ^n − K·ρ^n.
3. *2λ > 1.* Das heißt 2r + 2√z > 1 + 2r, also z > ¼.
4. *Nur Stufen mit n ≥ 3k + 3 zählen.* Für 0 < z < 1 ist 2·z^{1/3} < ρ, denn ρ³ − 8z = ρ³ − 4ρ(ρ − 1) = ρ(ρ − 2)² > 0. Alle Stufen k > (n − 3)/3 zusammen tragen zu Δ(z) höchstens 2^n·z^{(n−2)/3} bei, zu z·Σ_y W_y(z) höchstens n·2^n·z^{(n−2)/3}. Beides ist o(ρ^n).
5. *Schluss.* Gälte Σ_y W_y ≤ C·D_k für alle k ≥ 2 mit n ≥ 3k + 3, so auch für k = 1, denn dort ist die linke Seite 0 und D_1 ≥ 0. Multiplizieren mit z^k und Summieren gibt z·c·(2λ)^h·ρ^n ≤ C·K·ρ^n + (weitere Glieder höchstens der Größe K'·ρ^n). Das ist für große h falsch. ∎

**Wie schnell.** Der Beweis gibt für jedes α < log₂(4/3) ≈ 0,415 Stufen mit Quotient ≥ c·n^α, denn für z → 1 geht 2λ gegen 4/3. `product.py` rechnet Σ_yW_y(z)/Δ(z) für fünf Werte von z: Die Zuwächse wachsen je Verdopplung um 1,0517 · 1,1852 · 1,2621 · 1,3134 · 1,3237, genau um 2λ. Direkt am Rand n = 3k + 3 wächst der Quotient zuletzt um 1,333 je Verdopplung. Dort ist das nur gerechnet, der Beweis nennt kein bestimmtes k.

**Was offen bleibt.** Σ_y W_y ≤ C·**n**·D_k ist nicht widerlegt, also ein beschränkter Mittelwert über die Blätter. Größter gefundener Mittelwert: 1,20. Für den Schritt, für den die Frage gestellt wurde, hilft das nicht: Nach der dortigen Skizze wäre höchstens ein Viertel bezahlbar, und das Weglassen eines Blatts führt am Rand aus n ≥ 3k + 3 hinaus.

## 4. Der Rest Br, gemittelt über die Enden von T

Br gibt es in Satz 2 des Berichts zu J∃ nur an *Enden* von T: Kirschen {i,j}, neben denen ein Blatt l oder eine zweite Kirsche hängt (dann ist l eines ihrer Blätter, hier das mit der kleineren Nummer). Gemittelt wird über die passenden Enden, also T−ij ≠ S−ij. Andere Kirschen fehlen in dieser Rechnung.

**Warum das Argument aus Abschnitt 3 hier nicht greift.** Liegt das Ende mit allen seinen Blättern in einem gemeinsamen Block von T und S, dann ist Br = 0, denn F(d) = F(d−2) + 2wF(d−3) gilt für jeden gemeinsamen Block mit d Blättern. Es zählen also nur Enden, an denen S etwas ändert, nicht die vielen Blätter weit weg davon.

**Ergebnis** (Verhältnis Mittel von Br_j zu F_j; `rest.cpp`, `low_rest.cpp`, `all_rest.cpp`):

| Ordnungen | Bereich | kleinster Mittelwert |
|---|---|---|
| 2 bis 36 | n = 9, 10 und 11, **alle** Paare (643 Mio.) | −0,235 · −0,136 · −0,246 |
| 2 bis 36 | n = 13, 14, 15, 16, 17, 18, Suche | −0,231 · **−0,324** · −0,236 · −0,299 · −0,201 · −0,270 |
| 2 | n = 17, 18, 20, 22, Suche | −0,201 · −0,224 · −0,133 · −0,137 (dünn gesucht) |
| 2 bis 36 | ohne gemeinsame Kante, n = 10, 12, 14, 16, Suche | 0 · +0,039 · 0 · −0,023 |
| 1 | n = 9, 10, 11, alle Paare; Suche bei n = 14, 17 | 0 · −1/6 · −2/7; −1/2 · −8/13 |

- **Der schlechteste Fall ab Ordnung 2** ist exakt −11/34 in Ordnung 2 (`check.py`, Sankoff und Brüche):
  T = (13,(4,(((8,5),((((0,9),(3,12)),(6,7)),(2,11))),(1,10)))), S = (13,(4,((((2,11),((5,8),(7,6))),((1,10),(3,12))),(0,9)))).
  F beginnt mit 6, 30, 34, 139, jedes der vier passenden Enden hat Br = 2, 13, −11, 41/2. Mit einer längeren gemeinsamen Kette am Blatt 4 wird der Mittelwert positiv (0,08 bei n = 16, 0,24 bei n = 38).
- **Ein Wachstum mit n ist ab Ordnung 2 nicht zu sehen**, bei n > 16 waren die Funde sogar milder. Die Suche dort ist dünn.
- **Hohe Ordnungen:** Bei drei schlechten Paaren (n = 9, 11, 13) liegt der Mittelwert in Ordnung 400 bei −0,249, −0,256, −0,254 und ändert sich kaum noch.
- **Ordnung 1:** T eine Raupe mit den Kirschen {0,1} und {2,3} an den Enden, in S hängt {2,3} am Blatt 0. Einziges passendes Ende ist {0,1}, dort ist Br₁ = −2(n − 9) und F₁ = 2(n − 4), exakt für n = 10, 12, 14, 16, mit Gleitkomma für n = 15, 20, 30, 40. Das Verhältnis −(n−9)/(n−4) geht gegen −1. Kleinere Werte fand die Suche nicht.
- **Ein einzelnes Ende** kann schlechter sein: −0,53 bei n = 11.
- **Jedes Paar hatte ein passendes Ende**, vollständig für n = 9, 10 und 11 und in allen Suchläufen. Bewiesen ist das nicht.

## 5. Empfehlung für Runde 8

**Die Blattfassung aufgeben.** Weder „Σ_y W_y ≤ C·Vorsprung“ noch „Mittel ≤ ¼·Vorsprung“ ist zu retten.

**Die Ungleichung, die übrig bleibt**, ohne Gegenbeispiel in allen Paaren mit n = 9 bis 11 (Ordnungen 1 bis 36) und in der Suche darüber:

> **(E)** Für jedes Paar T ≠ S mit mindestens neun gemeinsamen Blöcken ist, summiert über alle passenden Enden ((i,j),l) von T,
>
>     Σ [ 2·F(T,S) − F(T−ij, S−ij) − 2w·F(T−ijl, S−ijl) ] ⪰ 0.

Das heißt: Das Mittel von Br ist in jeder Ordnung mindestens −F. Ab Ordnung 2 ist viel Luft (gefunden −0,32), in Ordnung 1 ist der Faktor 2 der kleinstmögliche, denn dort kommt eine Familie der Grenze beliebig nahe. Will man Ordnung 1 getrennt erledigen (Pull Request 130, dort behauptet), darf man ab Ordnung 2 statt 2 auch 3/2 versuchen. *Nachtrag:* 3/2 ist inzwischen widerlegt, in derselben Familie ist das Verhältnis in Ordnung 3 bei n = 100 gleich −0,84 (`../jede-kirsche/BERICHT.md`, Abschnitt 7).

**Aus (E) folgt P⁺**, wenn jedes solche Paar ein passendes Ende hat: Induktion nach n, auf der rechten Seite stehen nur Vorsprünge kleinerer Paare, und F(T−ij, S−ij) hat nach Annahme positive Koeffizienten. Der Fall, dass das kleinere Paar (2,2,2,2) ist, und die Existenz des passenden Endes fehlen noch (Satz 1a im Bericht zu J∃ liefert nur eine passende Kirsche).

**Zwei Warnungen.**
1. *Die Zahl 2 ist für die Folgerung egal.* Jede feste Zahl täte es, ε < ¼ wird nur für J∃ gebraucht. Das heißt aber auch: (E) ist nicht deutlich schwächer als P⁺. Gewonnen ist eine Form, in der man über Enden mitteln darf und in der gemeinsame Blöcke exakt null beitragen.
2. *Eine Schranke „Br ≥ −C·F“ darf man nicht beweisen, indem man F > 0 für dasselbe Paar benutzt.* Benutzen darf man die kleineren Paare.

**Womit anfangen:** mit der Frage, ob jedes Paar ein passendes Ende hat (endlich viele Fälle wie in Satz 1a), und dann (E) in Ordnung 2 für alle n. Scheitert Ordnung 2, ist auch dieser Weg zu Ende. Ein neues Werkzeug dafür ist Satz 1: Er beschreibt exakt, wie eine Abweichung zwischen T und S durch gemeinsame Teilbäume läuft.

## 6. Kontrollen und Wiederholen

- `control.cpp` gibt für die 16 Paare aus `level.txt` (Bericht mit der Frage) dieselben Zahlen.
- `brute.py` zählt mit Sankoff über alle Färbungen, „unentschieden“ ist dort über zwei Längen definiert statt über Nachrichten: 26 Werte an acht Paaren, keine Abweichung von `nested.py` und `move.py`.
- `check.py` zählt die Zahlen für n = 18, das Paar mit −11/34, die Familie in Ordnung 1 und das bekannte Paar mit n = 11 (Br = 2, −2, 3 und 2, −3, 3) unabhängig nach.
- Die C++-Programme zählen Merkmale exakt und rechnen nur die Umrechnung in Ordnungen mit Gleitkommazahlen. Ordnungen über 36 sind nur an vier Paaren gerechnet. Alle Programme stammen aus derselben Sitzung.

```
cd umfaerben-gegensuche            # Python 3 mit numpy; g++ und eine CPU mit AVX-512 (vpopcntdq)
python3 check.py ; python3 brute.py ; python3 product.py ; python3 interchange.py ; python3 families.py    # je unter 1 min
./run.sh                           # alle Suchläufe, 4 min auf 4 Kernen (n = 11 vollständig zusätzlich 21 min: all_rest 11 0 4 bis 11 3 4), benutzt ../kirsche-gegensuche/trees.h
```
Die Suchläufe sind durch die Zeit begrenzt, eine Wiederholung kann etwas andere Paare finden. Ausgaben in `ergebnisse/`.

## 7. Was ein Prüfer besonders ansehen sollte

1. Satz 1: die Übergänge für p, q, c, besonders wo in T eine Änderung anfällt.
2. Satz 2, Schritt 4: dass die Stufen über (n − 3)/3 wirklich nicht zählen.
3. Satz 2, Schritt 2: die gleichmäßige untere Schranke für alle Blätter des großen Blocks.
4. Abschnitt 5: ob die Folgerung von (E) auf P⁺ außer den zwei genannten Lücken noch etwas braucht.
