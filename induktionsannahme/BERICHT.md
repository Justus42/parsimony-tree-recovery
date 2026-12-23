# Suche nach einer Induktionsannahme, die beim Kirschenschritt in sich übergeht

Stand 23.12.2026, Runde 11, zweiter Auftrag, Rolle Beweiser. Geschrieben von **Claude Opus 5.5**: Ein Sicherheitsfilter hatte den
Auftrag gegen 21:28 Uhr bei Opus 5.6 gestoppt, bevor etwas gerechnet war. Opus 5.5 hat ihn unverändert übernommen, bei Opus 5.5 griff
kein Filter. Alles hier ist Rechnung oder kurzer Handbeweis von einer KI. Niemand hat gegengelesen, kein Mathematiker hat geprüft,
nichts steht in Lean. **Fischers Vermutung ist dadurch weder bewiesen noch widerlegt.**

## 0. Kurz

| Frage | Ergebnis |
|---|---|
| Gibt es ein endliches System von Ungleichungen zwischen Gesamtvorsprung, eingeschränktem Vorsprung, Kopplung und Vorsprung des kleinen Paares, das von n = 9 auf 10 stabil bleibt? | **Aus den schärfsten Ungleichungen bis n = 10 nicht abzulesen. Abbruchkriterium erreicht.** Bei n = 8, 9 und 10 fallen jedes Mal Ungleichungen, die bei den kleineren n noch scharf und gültig waren, bei n = 10 drei von fünf (Abschnitt 2). Dass es kein solches System gibt, ist damit nicht gezeigt (Abschnitt 5) |
| Dasselbe mit Q und seinen Teilen | **Ebenso nicht stabil.** Mit (J★-Schritt, Q-Schritt, Vorsprung klein) fallen bei n = 10 drei von acht, mit vier Größen bei n = 8 neun von zehn |
| Kandidat der Lageanalyse: eingeschränkter Vorsprung E = Σ_y z^{t°+dec}(s°−t°) ⪰ 0 | **widerlegt durch Rechnung**, exakt, kleinstes Beispiel n = 9, k = 2, a = 0 |
| Kopplung L ⪰ 0 | **widerlegt durch Rechnung**, exakt, ab n = 8 (bestätigt die Stichprobe der Lageanalyse) |
| J★ für jede Kirsche, alle Paare n ≤ 10 | kein Verstoß (für n = 10 war das schon bekannt) |
| **JQ mit γ = 1/4, alle Paare n = 10** (neu, exakt, vollständig) | kein Verstoß. Reserve jede Kirsche **0,2875**, beste Kirsche **0,538** |
| JQ auf die Teile aufteilen (E gegen alte Vierergruppen, L gegen neue) | trägt nicht: beide Teilungen schon bei n = 7 bis 9 falsch (Abschnitt 3) |
| JQ im Fall S° = T° | kein Verstoß, Reserve **≥ 0,889** (n ≤ 10). Die untere Schranke aus PR 167 allein reicht für einen Beweis **nicht** (Abschnitt 4) |
| Problempaare aus PR 165 und 168 (n = 8 bis 22) | JQ und J★ halten. 0,2715 bei der Raupenfamilie n = 14 bestätigt |

**Folgerung.** Aus den schärfsten Ungleichungen (Kegelseiten) bis n = 10 lässt sich mit diesen Größen kein stabiles System ablesen: Bei
jedem neuen n werden andere Paare scharf. Ein Beweis, dass es keines gibt, ist das nicht. Ein schwächeres System, das nicht aus den
Kegelseiten besteht, schließt die Rechnung nicht aus, und über n > 10 sagt sie nichts. Übrig bleibt JQ selbst: eine einzige Ungleichung,
die nach allen Rechnungen mit festem γ = 1/4 hält. Ihr knappstes Paar über alle Paare ist bei n = 8 und 10 die Raupenfamilie. Ein
lineares Programm über kleine n bringt hier nach diesen Rechnungen nicht weiter, ein Beweis von JQ müsste eher strukturell ansetzen.
Das ist eine Einschätzung, kein Ergebnis.

## 1. Was gerechnet wurde

**Bezeichnungen** wie in `../lageanalyse/BERICHT.md` und `../frage-neu/BERICHT.md`: t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t (s − t).
{i,j} ist eine Kirsche von T, T°, S° sind T, S ohne i und j, y ist eine Färbung der übrigen Blätter, t° = l(y,T°), s° = l(y,S°).
dec(y) = 1, wenn genau eine Farbe eines neuen Blatts an der Stelle der Kirsche in T° nichts kostet.

| Größe | Formel | Bedeutung |
|---|---|---|
| D | Δ(T,S) | Gesamtvorsprung |
| PD | (1+2z)·Δ(T°,S°) | Vorsprung des kleinen Paares, verschoben wie in J★ |
| E0, E1 | Σ_y z^{t°}(s°−t°) über dec = 0 bzw. dec = 1 | Teile von Δ(T°,S°) |
| E | E0 + z·E1 | eingeschränkter Vorsprung, (A) der Lageanalyse |
| L | D − (2+2z)E0 − (1+3z)E1 | Kopplung, (B) der Lageanalyse |
| J | D − PD = E + L | J★-Schritt |
| DQ, PQ | 2z(1−z)·P_Q(T,S) und (1+2z)·2z(1−z)·P_Q(T°,S°) | Q wie in PR 165, P_Q = Σ über falsch gruppierte Vierergruppen von Π H |
| JQ | DQ − PQ | Q-Schritt; JQ_γ heißt J − γ·JQ ⪰ 0 |
| QN, QA | Anteil von DQ aus Vierergruppen mit i oder j, und der Rest DQ − QN − PQ | „Teile von Q“ |

„R ⪰ 0“ heißt [z^k](1+2z)^a R ≥ 0 für alle k ≥ 1, a ≥ 0 mit n + 2a ≥ 3k + 3 (n des großen Paares).

**Zwei Hilfsaussagen** (behauptet, kurzer Handbeweis):

1. *Nur der Rand zählt.* Ist R(0) = 0, dann gilt R ⪰ 0 genau dann, wenn c(k) = [z^k](1+2z)^{a(k)} R ≥ 0 für alle k ≥ 1 mit
   a(k) = max(0, ⌈(3k + 3 − n)/2⌉). *Beweis:* (1+2z)^{a+1}R = (1+2z)^a R + 2z(1+2z)^a R gibt c(k,a+1) = c(k,a) + 2c(k−1,a). Mit (k,a)
   liegt auch (k−1,a) im Bereich, und c(0,a) = R(0) = 0. Induktion nach a. ∎ Alle Größen oben haben R(0) = 0.
2. *Die Substitution aus PR 165 ist überflüssig.* Für jedes Polynom P gilt 2[w^{k−1}] P(z)·u^{2a−3k+5} = [z^k](1+2z)^a·2z(1−z)P(z),
   mit u² = 1 + 2z, z = wu³ (Lagrange wie in PR 167, Formel (3)). Darum sind JQ und alle Q-Größen hier gewöhnliche Polynome in z, exakt in
   ganzen Zahlen.

Geprüft wurden k = 1 bis 3n, dazu k = 40, 60, 100, 200 und die zwei Grenzwerte k → ∞ (Rand 3k + 3 und 3k + 4), das sind
Σ r_i((2n−7)i − 3i²) und Σ r_i((2n−9)i − 3i²), siehe J∞ in `../j-unendlich/`. **Was hier „gilt“, gilt nur an diesen Stellen.** Jedes
genannte Gegenbeispiel ist dagegen ein exakter Wert an einer bestimmten Stelle.

**Programme.** `zust.cpp` zählt für jedes Paar und jede Kirsche die Polynome D, E0, E1, Q, Q(T°,S°) und den Q-Anteil mit i oder j,
über alle 2^n Färbungen (bitweise Fitch), und legt gleiche Zustände zusammen. Für n ≤ 10 sind es **alle Paare**: T je eine Baumform,
S jeder beschriftete Baum (n = 10: 11 Formen × 2.027.025 Bäume = 22.297.275 Paare, 4.009.096 verschiedene Zustände). `verify.py`
zählt in reinem Python ohne gemeinsamen Code nach, die Kopplung dabei aus der Formel für λ(y) der Lageanalyse: 0 Abweichungen an 63
zufälligen Zuständen n = 6 bis 9. Die Auswertung (`ana.py`, `gross.py`) rechnet in long double, Werte unter 10⁻¹⁴ der Betragssumme
gelten als 0. Die Beispiele unten sind mit `exakt.py` in ganzen Zahlen nachgerechnet.

## 2. Kein stabiles System: der Kegeltest

**Idee.** Jedes Paar mit Kirsche und jede geprüfte Stelle k ergibt einen Punkt v = (Werte der Größen). Eine Ungleichung Σ α_r·Größe_r ⪰ 0
gilt für alle Paare der Größe n genau dann, wenn α·v ≥ 0 für alle diese Punkte. Die schärfsten gültigen Ungleichungen sind die Seiten
des Kegels, den die Punkte aufspannen (`kegel.py`, `gross.py`, mit qhull). Bestünde ein
stabiles System aus diesen schärfsten Ungleichungen, müsste es bei n = 10 dieselben Seiten haben. Schwächere Systeme erfasst der Test nicht.

**Größen E, L, PD** (Vorschlag der Lageanalyse, Abschnitt 4, Schritt 2). Scharfe gültige Ungleichungen, Koeffizienten von (E, L, PD):

| bis n | scharfe gültige Ungleichungen | fällt beim nächsten n |
|---|---|---|
| 7 | L ≥ 0; E ≥ 0; PD − E ≥ 0 | L ≥ 0 |
| 8 | 0,2E + L ≥ 0; −E + 6L + PD ≥ 0; E ≥ 0; PD − E ≥ 0 | −E + 6L + PD ≥ 0; E ≥ 0 |
| 9 | 0,2E + L ≥ 0; E + 0,25L ≥ 0; −E + L + PD ≥ 0; E + PD ≥ 0; PD − E ≥ 0 | E + 0,25L; E + PD; PD − E |
| 10 | 0,2E + L ≥ 0; E + L/3 ≥ 0; −E + L + PD ≥ 0; PD ≥ 0 | (nicht gerechnet) |

Beispiele, exakt (`exakt.py`), T zuerst, dann S, dann die Kirsche:

- **L < 0**, n = 8: `(0,(((((1,2),(3,7)),4),5),6))` `(0,((((1,3),((2,7),4)),5),6))`, Kirsche {0,6}, k = 3, a = 2: E = 15, L = −3, PD = 33
  (Werte ohne den Normierungsfaktor). Schon in der Lageanalyse an Stichproben gesehen.
- **E < 0**, n = 9: `(0,(((((1,2),(3,7)),(4,8)),5),6))` `(0,(((1,2),((3,7),((4,8),5))),6))`, Kirsche {4,8}, k = 2, a = 0: E = −2, L = 8,
  PD = 2. Die Kirsche ist gemeinsam. Insgesamt 37 Zustände bei n = 9 und 85 bei n = 10 mit E < 0 irgendwo im Bereich.
- **PD − E ≥ 0 fällt**, n = 10: `(0,((((((1,2),(3,8)),(4,9)),5),6),7))` `(0,(((((1,2),((3,8),(4,9))),5),6),7))`, Kirsche {0,7}, k = 15, a = 19:
  E = L = 31.752.192, PD = 0.
- **E + PD ≥ 0 und E + 0,25L ≥ 0 fallen**, n = 10: `(0,(((((1,2),(3,7)),(4,8)),(5,9)),6))` `(0,((((1,2),((3,7),(5,9))),(4,8)),6))`,
  Kirsche {4,8}: k = 3, a = 1: E = −4, L = 12, PD = 0; k = 11, a = 13: E = −146.432, L = 439.296, PD = 0.

Auffällig: Die neuen Ränder kommen von Paaren, deren kleines Paar aus Zweierblöcken besteht (Vorsprung PD genau 0 an einer Stelle), also
von der Sonderrolle von (2,2,2,2) aus PR 165. J★ (E + L ≥ 0) liegt bei allen n im Inneren des gültigen Bereichs, hat also Luft.

**Mit Q.** Größen (J, JQ, PD): bis n = 9 acht scharfe Ungleichungen, bei n = 10 fallen drei davon, alle an der Raupe
`(0,((((((((1,2),3),4),5),6),7),8),9))` `(0,((((1,3),2),9),((((4,5),6),7),8)))`, Kirsche {1,2}, Grenzwert k → ∞. Eine davon ist
J − 0,357·JQ ≥ 0, also JQ mit der Reserve von n = 8. Mit vier Größen (J, JQ, PD, PQ) wächst die Zahl der scharfen Ungleichungen von 10
(n ≤ 7) auf 32 (n ≤ 8), neun der zehn alten fallen. Weiter war das mit qhull nicht in vertretbarer Zeit zu rechnen.

**Urteil.** Von n = 9 auf 10 kommen neue Ungleichungen hinzu, mit und ohne Q, wie zuvor von 7 auf 8 und von 8 auf 9. Nach dem
Abbruchkriterium des Auftrags endet dieser Weg hier.

## 3. JQ, vollständig bis n = 10

Reserve = größtes γ, für das J − γ·JQ ⪰ 0 an allen geprüften Stellen gilt (`gross.py`). Kein Fall, in dem JQ ≤ 0 und J < 0 zugleich.

| n | 7 | 8 | 9 | 10 |
|---|---|---|---|---|
| jede Kirsche | 0,529 | 0,357 | 0,360 | **0,2875** |
| beste Kirsche je Paar | 0,765 | 0,541 | 0,602 | **0,538** |
| nur Paare mit S° = T° | 1,000 | 1,000 | 0,889 | 1,000 |

- Bei jeder Kirsche liegt das Minimum für n = 8 und 10 genau bei der Raupenfamilie aus PR 165 und 168, und zwar im Grenzwert k → ∞. Für
  n = 10 ist damit erstmals **über alle Paare** gezeigt (an den geprüften Stellen), dass sie die knappste ist. PR 165 hatte n = 10 nur
  gesucht.
- Die Werte für n = 7 bis 9 liegen etwas unter denen in PR 165 (0,534; 0,380; 0,368), weil hier mehr Stellen k geprüft werden, auch der
  Grenzwert.
- Beste Kirsche: 0,538 passt zur Suche in PR 168 (0,551 bei n = 11, 0,515 bei n = 16).
- **Teile von Q.** JQ = QN + QA (neue Vierergruppen mit i oder j, Änderung der alten). Natürlich wäre E ≥ γ·QA und L ≥ γ·QN, oder über
  Kreuz. Ergebnis: L ≥ γ·QN fällt für jedes γ > 0 schon bei n = 7 (L = 0, QN > 0), bei n = 8 sogar ohne Q (L < 0). E ≥ γ·QN fällt bei
  n = 7. E ≥ γ·QA hält bis n = 8 mit 0,5, fällt bei n = 9. QA ist mal positiv, mal negativ, J ≥ γ·QN fällt auch. **JQ lässt sich nicht
  auf die beiden Teile der Lageanalyse verteilen.**

## 4. JQ im Fall S° = T°

Dort ist Δ(T°,S°) = 0 und P_Q(T°,S°) = 0, JQ_γ heißt also F − γ·Q ⪰ 0. Die Reserve ist groß (Tabelle oben, mindestens 0,889).
**Abkürzung über PR 167, die nicht trägt.** PR 167 leitet aus seinem Zertifikat F ⪰ ¼·u^{6−N}·Lb ab, mit
Lb = X_A X_B X_C + D_A X_B X_C + X_A D_B X_C + X_A X_B D_C über die drei Arme. Reichte P_Q ⪯ Lb, dann folgte JQ_{1/4} für S° = T° sofort.
Zum Stand in Lean: Der Lean-Beweis zu PR 167 liegt seit PR 170 auf main und ist geprüft (Urteil in `../pruefungen/pr-170.md`, PR 171).
Geprüft sind dort die Sätze zum gleichen Restbaum (Positivität von Δ, J★, Fischers Vermutung für diese Paare). Die Schranke mit Lb steht
dort nicht als eigener Satz, sie ist hier aus dem Bericht zu PR 167 übernommen und nicht in Lean geprüft.
`sgleich.py` vergleicht beide für alle Baumformen R mit N ≤ 5 Blättern und alle Lagen, exakt, Koeffizienten w⁰ bis w¹⁶: Der Quotient
P_Q/Lb ist schon bei N = 3 gleich 2 und wächst mit der Ordnung (6,25 bei N = 4, 15,97 bei N = 5, jeweils bei w¹⁶). Ein Beweis braucht also
das volle Zertifikat aus PR 167, erweitert um Q in Armen. Wie Q in Armen aussieht, habe ich nur angefangen: Die Vierergruppen mit i und j
zusammen geben X_{far}·X_{A₁+A₂}·Π H über die übrigen Blöcke des Arms zu p, dazu kommen zwei Umhänge-Anteile für i und für j allein
(unvollständig, nicht nachgerechnet).

## 5. Was bleibt

1. **Dieser Weg ist nach dem Abbruchkriterium zu Ende.** Aus den Kegelseiten in den Größen der Lageanalyse oder in Q und seinen Teilen bis
   n = 10 lässt sich kein stabiles System ablesen, denn jedes neue n bringt neue scharfe Paare. Ein Beweis, dass es kein endliches System
   gibt, ist das nicht: Schwächere Systeme, die nicht aus den Kegelseiten bestehen, sind nicht ausgeschlossen, und über n > 10 sagt die
   Rechnung nichts.
2. **JQ hält weiter** und ist die einzige Fassung aus PR 165, an der nichts gefallen ist. Für n = 10 jetzt vollständig. Ihr knappstes Paar
   über alle Paare (jede Kirsche) ist bei n = 8 und n = 10 die Raupenfamilie, im Grenzwert k → ∞. Für n = 7 und 9 ist das hier nicht
   gezeigt, für n > 10 nur in der Suche aus PR 165 und 168.
3. **Nächster sinnvoller Schritt, falls gewünscht:** JQ für S° = T° mit dem Werkzeug aus PR 167 beweisen. Reserve fast 0,9 gegen
   verlangte 0,25, aber dazu muss Q in den drei Armen ausgedrückt und das Zertifikat neu gesucht werden. Das ist ein eigener Auftrag.
4. Der Fall der Raupenfamilie (T Raupe, S nimmt das Dreierende ((a,b),c), ordnet es um und hängt es ans andere Ende) ist bei n = 8 und 10
   der knappste für JQ bei jeder Kirsche, sonst der knappste gefundene. Ein Beweis von JQ für die beste Kirsche muss ihn nicht treffen: Dort ist die Reserve doppelt so groß.

## 6. Wiederholen

```
cd induktionsannahme
g++ -O3 -march=native -std=c++17 -pthread -o /tmp/zust zust.cpp
for n in 6 7 8 9 10; do /tmp/zust all $n /tmp/st$n.bin; done   # n = 10: etwa 8 Minuten, 4 Kerne, 3 GB Speicher, 2,5 GB Dateien
python3 verify.py /tmp/st9.bin 10                               # unabhängige Nachzählung (reines Python)
python3 ana.py 7 8 9                                           # Vorzeichen, JQ jede und beste Kirsche
python3 kegel.py E,L,PD 6 7 8 9                                # Kegeltest bis n = 9 (eine Minute)
python3 gross.py 10 E,L,PD 6,7,8,9                             # n = 10 gegen n ≤ 9 (etwa 10 Minuten, einfädig)
python3 gross.py 10 J,JQ,PD 6,7,8,9
./problempaare.sh                                              # Problempaare aus PR 165 und 168
python3 exakt.py "T" "S" i,j E,L,PD,J 3,11,inf3                # einzelne Werte exakt
python3 sgleich.py 5 16                                        # Abschnitt 4
```

Ausgaben in `ergebnisse/`. `n10_alt_E_L_PD.txt` ist ein früherer Lauf, in dem „beste Kirsche“ wegen eines Indexfehlers falsch
ausgewertet wurde (Zeile „JQ best cherry“ dort nicht verwenden), alles andere stimmt mit dem späteren Lauf überein.

**KI-Nutzung:** Text und Programme von Claude Opus 5.5. **Quellen:** nur dieses Repo: die Zerlegung in E und Kopplung aus
`../lageanalyse/BERICHT.md`, Q und JQ aus `../frage-neu/BERICHT.md`, Problempaare aus `../frage-neu/pairs.txt` und
`../dreierschritt-gegensuche/beispiele/`, die Arme und die untere Schranke aus `../j-stern-gleich/BERICHT.md`. Aus fremden Repos ist nichts
übernommen.
