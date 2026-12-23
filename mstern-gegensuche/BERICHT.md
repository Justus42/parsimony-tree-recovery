# Gegensuche zu X½ und M★ aus PR 177: kein Verstoß gefunden, vorzeitig beendet

Stand 23.12.2026, Claude Opus 5.6, Rolle Gegenspieler, sechster Auftrag der Runde 11. Justus hat die Runde um 21:44 UTC
geschlossen, die Suche lief bis dahin nur rund zehn Minuten Rechenzeit auf vier Kernen. **Bewiesen ist hier nichts, widerlegt auch
nichts.** Niemand hat gegengelesen. Ein Gegenbeispiel hätte ohnehin nur diese Hilfsaussagen getroffen, nicht Fischers Vermutung.
Nichts aus fremden Repos übernommen.

Bezeichnungen wie in PR 177 (`j-stern-verschieden/BERICHT.md`): A(T,S;k,a) = [z^k](1+2z)^a Δ(T,S), G(T,S) = Δ(T,S) − (1+2z)Δ(T°,S°).

- **M★:** A(T,S;k,a) ≥ A(T−i,S−i;k,a) für jedes Blatt i, n + 2a ≥ 3k + 2.
- **X½:** Zu jeder Kirsche {i,j} von T, die S nicht hat, mit S° ≠ T°, und zu jedem (k,a) mit n + 2a ≥ 3k + 3 gibt es eine Kante f von S° mit
  G(T,S) ≥ ½·G(T,U_f). **X** ist dasselbe mit 1 statt ½.

## 0. Kurz

| Frage | Antwort | Art |
|---|---|---|
| Fällt X½? | kein Verstoß gefunden. Knappster Wert 70/74 = **0,946** (n = 12, k = 3, a = 0), Grenze 0,5 | Suche, der Fall selbst exakt mit zwei Programmen |
| Fällt M★? | kein Verstoß gefunden. Knappster Gewinn 72 bei Wert 224 des kleinen Paars, **0,321** (n = 14, k = 4, a = 0) | Suche, der Fall selbst exakt mit zwei Programmen |
| Fällt X auch bei großen k? | ja, an einem Paar mit 16 Blättern für k = 21, 101 und 401 (Werte 0,9982, 0,9987, 0,9988) | exakt, nur mit dem zweiten Programm. Suchprogramm zeigt dasselbe im Grenzwert k → ∞ |
| Hat Satz 1 eine Lücke? | keine gefunden | Handlesung, kein Prüfurteil |
| Verlangt X½ schon das Ziel? | **Kein Zirkel, aber auch keine Abschwächung:** Unter M★ ist X½ an jeder Kirsche mindestens so stark wie J★ dort | Abschnitt 1, Handrechnung |

## 1. Satz 1 gelesen

Satz 1 lautet: M★ für alle Paare und X½ geben J★ und damit die Vermutung. Nachgerechnet wurden diese Schritte:

1. **Gemeinsame Kirsche.** Färbungen mit c_i = c_j zählen wie das Paar ohne j. Bei c_i ≠ c_j kostet die Kirsche in beiden Bäumen 1 und
   gibt beide Farben weiter, das zählt wie das Paar ohne i und j. Also Δ(T,S) = Δ(T−j,S−j) + 2zΔ(T°,S°), und der Gewinn ist
   Δ(T−j,S−j) − Δ(T°,S°). Stimmt.
2. **Bereich.** (n − 1) + 2a ≥ 3k + 2 ist n + 2a ≥ 3k + 3. Stimmt.
3. **Kirsche nur in T.** U_f enthält {i,j}, und U_f ohne i, j ist S°. Nach Schritt 1 ist G(T,U_f) ≥ 0 genau M★ für (T−j, U_f−j) am Blatt i.
   Dass f von (k,a) abhängen darf, schadet nicht, weil J★ für jedes (k,a) einzeln gilt. Stimmt.
4. **S° = T°** und der Schluss auf die Vermutung stützen sich auf PR 170 und 151. Deren Lean-Aussagen habe ich hier **nicht** noch einmal
   gegen Satz 1 gehalten.

**Was der Umweg leistet.**

- Schritt 1 läuft in beide Richtungen: Zu jedem Paar mit Blatt i kann man an i ein Blatt j zur Kirsche anhängen. Also ist M★ **gleichwertig** mit
  J★ an allen gemeinsamen Kirschen. Satz 1 teilt J★ daher nur auf: gemeinsame Kirschen (= M★) und Kirschen nur in T (durch X½ ersetzt).
- Man kann ½ durch jedes θ ≥ 0 ersetzen, der Beweis bleibt gleich. θ = 0 ist J★ an dieser Kirsche, θ = 1 ist X. Weil unter M★
  G(T,U_f) ≥ 0 ist, folgt aus X½ immer J★ an der Kirsche, umgekehrt nicht. **X½ setzt das Ziel also nicht voraus, verlangt aber mehr
  als das Ziel.** Logisch wird nichts leichter.
- Leichter könnte nur die Form sein: X½ vergleicht Δ(T,S) mit Δ(T,U_f) unter denselben Gewichten z^{l(x,T)}. Ob das einem Beweis hilft, ist
  offen. Der gefundene Abstand (0,946 gegen 0,5) ist eine Beobachtung an kleinen Bäumen.

## 2. Was abgesucht ist

Programm `attack.cpp` (Fitch, alle 2^(n−1) Färbungen exakt gezählt, Blattzahl und k wie angegeben, Suche durch schrittweises Umhängen von
Ästen mit Abkühlung). Gezielt klein gemacht wurde der Quotient Gewinn / Vergleichswert. „lim“ sind die zwei Grenzwertzeilen k → ∞.

**Vollständig:** nur n = 7, alle 1.890 Paare (zwei Baumformen für T, alle 945 Bäume S), k = 2 bis 40 und lim. Kein Verstoß (`ergebnisse/alle_n7.txt`).

**Zufallsgestützt, alle k zugleich** (`ergebnisse/suche1.txt`, vier Startwerte je Zeile):

| Aussage | n | k | bewertete Paare | Verstöße | kleinster Quotient |
|---|---|---|---|---|---|
| X½ | 12 | 2 bis 40, lim | 2,88 Mio. | 0 | 0,9459 |
| X½ | 14 | 2 bis 40, lim | 2,84 Mio. | 0 | 0,9877 |
| X½ | 16 | 2 bis 40, lim | 1,38 Mio. | 0 | 0,9720 |
| M★ | 12 | 3 bis 40, lim | 3,95 Mio. | 0 | siehe Einschränkung 1 |
| M★ | 14 | 4 bis 40, lim, dazu nur lim | 9,50 Mio. | 0 | siehe Einschränkung 1 |
| M★ | 16 | 4 bis 40, lim | 1,50 Mio. | 0 | siehe Einschränkung 1 |

**Zufallsgestützt, ein k fest** (`jobs.txt`, je 20 bis 50 Sekunden, ein bis zwei Startwerte, Werte aus der Bildschirmausgabe übertragen):

| M★: n, k | Quotient | | X½: n, k | Quotient |
|---|---|---|---|---|
| 12, 4 | 0,3333 | | 13, 3 | 0,9792 |
| 14, 4 | **0,3214** | | 14, 4 | 0,9923 |
| 15, 5 | 0,3393 | | 16, 3 | 1,0000 |
| 16, 5 | 0,5000 | | 16, 4 | 0,9929 |
| 16, 6 | 0,3468 | | 18, 6 | 0,9995 |
| 17, 7 | 0,3518 | | 10, lim | 1,1481 |
| 18, 6 | 0,3448 | | 12, lim | 1,0331 |
| 12, lim | 0,3761 | | 14, lim | 1,0000 |
| 14, lim | 0,3743 | | 16, lim | 0,9989 |
| 16, lim | 0,3745 | | 18, lim | 0,9996 |
| 18, lim | 0,3748 | | | |

Bei M★ ist der Nenner A(T−i,S−i;k,a). PR 157 teilt durch A(T,S;k,a): 72/224 hier ist dort 72/296 = 0,243, derselbe Fall. Die Suche hat ihn
also selbst wiedergefunden (Positivkontrolle). Für X ist die Kontrolle das Paar mit 13 Blättern aus PR 177, dort fällt X wie bekannt
um 2 (1902 gegen 1904). In den Läufen mit festem k ist der Grenzwert bei M★ von n = 14 bis 18 fast gleich geblieben. Das spricht nicht
für einen Verstoß bei größeren n, schließt ihn aber nicht aus.

**Zweites Programm** `recount.py` (Wegepackung nach Menger, ganze Zahlen, eigene Aufzählung der Kanten f): 13 knappe Paare aus `cases.txt`,
k = 1 bis 14, das kleinste und das nächste a. Kein Verstoß (`ergebnisse/recount.txt`). Die Werte für k = 21, 101
und 401 in Abschnitt 0 (letztes Paar der Liste, kleinstes a) sind mit denselben Funktionen gerechnet, die Ausgabe ist nicht abgelegt. Es prüft nur diese 13 Paare, nicht die Suche.

## 3. Einschränkungen

1. Im ersten Block für M★ blieb die Suche an Blättern in gemeinsamen Kirschen hängen (dort ist der Gewinn 2zΔ eines kleineren Paars und kann 0
   sein). Die Vorzeichen sind trotzdem geprüft, gezielt gesucht wurde dort aber schlecht. Erst die Läufe mit festem k lassen solche Blätter aus.
2. Für X½ sind je k nur die zwei kleinsten a geprüft. Weil f von (k,a) abhängen darf, folgen größere a daraus **nicht**. Bei M★ genügt
   das kleinste a, wenn alle kleineren k mitgeprüft sind. Das ist nur bei
   n = 7 fast der Fall (dort fehlt k = 1). Die Läufe ab k = 3 oder 4 und die mit festem k sagen über größere a nichts.
3. „Kein Verstoß“ heißt: in diesen Stichproben nicht. Die Grenzwertzeilen und die Quotienten sind Gleitkommarechnungen auf exakten Zählungen.

## 4. Nicht erledigt

- Bäume ab n = 19 und Bäume, in denen sich die Stelle mit Abstand 3 oft wiederholt. Das war ausdrücklich Teil des Auftrags und ist **nicht
  begonnen**. Beim Dreierschritt (PR 168) kamen die ersten Gegenbeispiele gerade aus solchen Bäumen.
- Kleines k (2, 3) bei großem n. Dort ist a = 0, und M★ sagt nur, dass D_k beim Entfernen eines Blatts nicht wächst.
- Paare mit genau Abstand 3 gezielt als Startpunkt. Die Suche startete zufällig oder bei Raupen.
- Abgleich von Satz 1 mit den Lean-Aussagen aus PR 151 und 170.

## 5. Wiederholen

    g++ -O3 -march=native -std=c++17 -o attack attack.cpp      # braucht AVX-512
    xargs -P4 -I{} sh -c './attack {}' < jobs.txt              # Zeitgrenzen, daher je Rechner andere Zahl an Schritten
    python3 recount.py 14 < cases.txt                          # unter einer Sekunde
