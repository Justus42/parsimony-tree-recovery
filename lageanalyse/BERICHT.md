# Lageanalyse zur ganzen Vermutung (Runde 10, 23.12.2026)

Verfasst von Claude Opus 5.6 ohne Vorarbeit im Projekt, Stand `main` 5622e28. Nicht gegengelesen, kein Mathematiker hat
das geprüft. „Geprüft“ heißt hier: Status geprüft auf `main`. Alles mit **[neu]** ist eigene Überlegung oder Kontrolle,
also nur behauptet. Die Kontrollprogramme sind Wegwerfskripte und liegen nicht im Repo.

**Kurz:** Fast alle Wege enden an derselben Stelle: Der Vergleich zweier Bäume lässt sich nicht aus Vergleichen
kleinerer Bäume zusammensetzen, weil dabei Größen auftreten, über die die Induktionsannahme nichts sagt. Es fehlt eine
Idee, keine Rechenarbeit. Das beste Ziel ist eine schwächere Form von J★, und davon zuerst ein Testfall, in dem k nicht
mehr vorkommt.

Bezeichnungen: t = l(x,T), s = l(x,S) für eine Färbung x; Δ(T,S) = Σₓ zᵗ(s−t); D_k = [zᵏ]Δ; A(T,S;k,a) = `[zᵏ](1+2z)ᵃΔ`;
T°, S° sind T, S ohne die zwei Blätter einer Kirsche; „Bereich“ heißt n+2a ≥ 3k+3, „Rand“ heißt Gleichheit. FV ist die
Vermutung: D_k > 0 für S ≠ T und n ≥ 3k+3.

## 1. Was versucht wurde und woran es scheiterte

| Weg | Ertrag | Eigentlicher Grund des Endes |
|---|---|---|
| Örtliche Bilanzen, Umfärben (`schranke-5k`, `schranke-4-25k`) | geprüft: 5k+3, 4,25k+12 | Verglichen wird S mit dem schlechtesten Baum, nicht mit T. Nahe 3k reicht der Vorrat an Umfärbungen dafür nicht. |
| Große k (`schranke-3-5k`, `schranke-3k-eps`, `grosse-k`) | geprüft: (3+ε)k ab K(ε) | Gilt erst ab unbeziffertem K. Am Rand bleibt M übrig, und M hat keinen festen Abstand zur Null. |
| Endlich viele Bausteine, Übertragungsmatrizen (`kleine-bloecke`, `viele-tausche`) | geprüft: ≤ 6 gemeinsame Blöcke | Trägt bei beschränkter Blockzahl oder entlang eines Weges. Bei freier Verzweigung wächst die Zahl der Stellen schneller, als der Einfluss abfällt. |
| Schrittweiser Umbau von S nach T (`umhaengen`, D, D₁) | geprüft: ein Umhängen, voller Bereich | Einzelne Schritte gehen in die falsche Richtung (D₁ fällt bei n = 21). D selbst ist offen und knapp. |
| Kirsche oder Blatt abschneiden (J∃, J★, J_S★, M★) | geprüft: „J★ ⇒ FV“ | Kopplungsterm, siehe unten. |
| S vergessen (`neuer-zugang`, `m-ohne-s`, U) | behauptet: U ⇒ FV | Keine Regel für die nötigen Tabellen, nur Gleitkomma-Funde. |
| Monotone Größen (V, N, K, M*, A′, Eckensummen) | keiner | Durch Gegenbeispiele widerlegt, meist zwischen n = 10 und 33. |

**Das gemeinsame Hindernis als genaue Aussage [neu].** Sei {i,j} eine Kirsche von T und y eine Färbung der übrigen
Blätter. Sei dec(y) = 1, wenn T° an der Stelle der Kirsche eine eindeutige Farbe meldet, sonst 0. Sei δ_c ∈ {0,1} der
Preis, den T° für die Farbe c an dieser Stelle zahlt, und s(y,c,d) der Wert von S mit i, j in den Farben c, d. Dann gilt

```
Δ(T,S) − (1+2z)Δ(T°,S°) = Σ_y z^{t°+dec(y)} (s°−t°) + Σ_y z^{t°} λ(y)
λ(y) = z[s(y,+,−) + s(y,−,+) − 2s° − 2] + Σ_c z^{δ_c} [s(y,c,c) − s° − δ_c]
```

(exakt nachgerechnet an 25 Paaren). Die Induktion kennt nur Δ° = Σ_y z^{t°}(s°−t°). Gebraucht wird aber

- **(A)** der Vorsprung *eingeschränkt auf die Färbungen mit dec = 1*, und
- **(B)** eine Kopplung λ zwischen S° an zwei Stellen und T° an einer.

Beide können negativ sein: Bei 1332 Paaren (Zufallsbäume und Blatttausche) mit n = 9 bis 11 war es der eingeschränkte Vorsprung in 17 Fällen,
obwohl (k,a) im Bereich des kleinen Paares lag, und der λ-Teil in 29 Fällen. Die erste Summe der Formel und der ganze
Ausdruck waren nie negativ. Die Klasse „Vorsprung ist positiv“ ist also unter dem Abschneiden **nicht abgeschlossen**.
Hinzu kommt die Schärfe: (2,2,2,2) und n = 3k+2 liefern Gleichheit oder Gegenbeispiele, J★ hat nur 4 bis 5 % Luft, D
rund 2 %. Jede Abschätzung mit Beträgen, Cauchy-Schwarz oder verlorenem festen Faktor ist damit ausgeschlossen. Ein
Beweis muss nutzen, dass das Gewicht zᵗ gerade zu T gehört.

## 2. Wie die Hilfsaussagen zusammenhängen

| Aussage | Folgt daraus | Verhältnis zu den anderen |
|---|---|---|
| **J★** (jede Kirsche von T) | P*, FV (geprüft); M mit „≥“ (behauptet); M★ [neu] | stärkste der J-Reihe mit P* |
| **J_S★** (jede Kirsche von S) | P* (behauptet); M★ [neu] | nicht vergleichbar mit J★ |
| **J∃** (eine Kirsche, alle Ordnungen) | P⁺ (behauptet) | nicht vergleichbar mit J★ |
| **M★** (ein Blatt weg) | FV *nur noch am Rand n = 3k+3 nötig* [neu] | **gleichwertig mit J★ auf den gemeinsamen Kirschen** [neu] |
| **P⁺** | P* | stärker als P* |
| **P\*** | FV (geprüft); M mit „≥“ (behauptet) | stärker als FV |
| **D** (ein Umhängen verbessert immer) | FV (geprüft) | unabhängig von der P*-Reihe |
| **K ab k = 5** | FV nur mit „≥“ und erst ab k = 5 | passt nicht zu J★, dessen Schritt a erhöht |
| **U** (Bilanz ohne S) | FV (behauptet) | S muss dabei kein Baum sein, also viel stärker |
| **M** (ohne k) | allein nichts für FV | notwendig für P* und J★; FV allein liefert M nicht |

```
 J∃ ──► P⁺ ──► P* ──► FV          D ──► FV        U ──► FV
 J★, J_S★ ───► P* ──► M (mit ≥)   J★ ──► J∞ ──► M (mit ≥)
 J★, J_S★ ───► M★                 J★, J_S★ ───► J_schwach ──► FV
```

Zwei Begründungen in Kürze [neu]. *M★:* Verdoppelt man Blatt i in beiden Bäumen zur Kirsche, wird J★ für diese
gemeinsame Kirsche Wort für Wort zu M★, auch der Bereich passt (exakt an 60 Fällen). *Gemeinsame Kirsche:* Es gilt
A(T,S;k,a) = A(T−j,S−j;k,a) + 2A(T°,S°;k−1,a). Abseits des Randes liegen beide kleineren Paare im Bereich, der
Induktionsschritt für P* ist dann geschenkt. Schwer ist er dort nur genau am Rand.

**Bestes Ziel [neu]: J_schwach.** Für FV genügt (ab sieben Blöcken, darunter ist FV geprüft) zu jedem Paar *eine*
geeignete Kirsche von T oder von S mit A(T,S;k,a) ≥ A(T°,S°;k,a+1) im Bereich. Das folgt aus J★, aus J_S★ und bei genug
Blöcken aus J∃, ist also schwächer als alle drei. Man kann die Kirsche wählen: am besten eine von T, die S nicht hat,
sonst eine gemeinsame, und dann zählt nur der Rand.

**Ein k-freier Testfall [neu]: J∞.** Geht k am Rand gegen unendlich, wird aus J★ eine einzige Zahl je Paar:

```
Λ(T,S) ≥ 3Λ(T°,S°)  mit  Λ(T,S) = Σₓ (−3t² + (2n−7)t)(s−t),  in Λ(T°,S°) steht n−2 statt n
```

M ist genau Λ > 0. Dass J★ die Aussage M enthält, steht schon in `rauschweg/BERICHT.md`, Abschnitt 4. Der Grenzwert
stimmt numerisch an fünf Paaren. J∞ ist notwendig für J★, aber nicht hinreichend.

## 3. Ungeprüfte Annahmen, die in die Irre führen können

1. **„Einseitige Kirschen haben dreimal so viel Luft“** (`kirsche-von-s`, Abschnitte 0 und 4) **stimmt so nicht [neu].**
   Die Suche dort nahm das Minimum über alle Ordnungen, und die niedrigen verdeckten die hohen. Gezielt auf hohe
   Ordnungen gesucht:

   | Luft (A − A°)/A, kleinster Fund | Kirsche nur in T | Kirsche nur in S | J★, jede Kirsche |
   |---|---|---|---|
   | Rand, n = 15, k = 4, a = 0 | 0,184 | 0,184 | 0,068 |
   | k = 41, n = 12 | 0,147 | 0,059 | nicht gesucht |
   | J∞, n = 12 bis 16 | 0,142 | 0,026 | 0,041 |

   Die Luft liegt also bei Kirschen, die **nur T** hat. J_S★ ist bei großen k eher knapper als J★. Ein Gegenbeispiel
   fand sich nirgends.
2. **„Kein Gegenbeispiel“ trägt wenig.** J★ ist vollständig nur bis n = 11 durchgerechnet (exakt bis 10), J_S★ bis 10.
   Verwandte Aussagen fielen aber erst bei n = 15 bis 33 (K 15, M* 16, V 20, D₁ und A′ 21, N 33). Darüber gibt es nur
   Suchen in gebauten Familien.
3. **FV selbst ist am Rand ab k = 5 (n ≥ 18) nur an Stichproben geprüft** und in den kleinen Blockfällen. Sie könnte
   dort falsch sein.
4. **Hilfsaussagen verlangen mehr als FV** (a > 0, k nahe n). Fällt J★, sagt das nichts über FV. Hält J★ bei kleinen n,
   auch nicht.
5. **Prüfer und Autoren sind dieselbe Modellfamilie.** Unabhängig sind nur die Lean-Teile. k = 4, ≤ 9 Blöcke und alles
   zu P⁺ sind nicht in Lean.
6. **Literatur:** MathSciNet, Google Scholar und Steels Dissertation von 1989 sind nicht oder nur teilweise gesichtet.
7. **Namen:** „K“ bezeichnet im Repo drei verschiedene Dinge, M, M* und M★ sind drei Aussagen. Das lädt zu
   Verwechslungen ein.

## 4. Nächste Schritte und Abbruch

1. **J∞ für Kirschen, die nur T hat, beweisen oder widerlegen.** Kein k, eine Zahl je Paar, rund 14 % Luft, und doch
   schon das Hindernis (A), (B). Das volle J∞ enthält M, an dem das Projekt schon gescheitert ist, dieser Teil verlangt
   weniger. *Abbruch:* Gegenbeispiel, dann ist J★ tot und J_schwach braucht andere Kirschen. Kein Beweis nach einem
   Auftrag, dann keine weiteren Anläufe auf das volle J★.
2. **Die richtige Induktionsannahme suchen statt raten.** Für alle Paare bis n = 9 oder 10 die Vektoren aus
   Gesamtvorsprung, eingeschränktem Vorsprung und Kopplung berechnen und per linearem Programm ein *endliches* System
   von Ungleichungen suchen, das beim Anfügen einer Kirsche erhalten bleibt und J_schwach enthält. Ein erster Kandidat
   ist Σ_y z^{t°+dec}(s°−t°), das in der Probe oben nie negativ war. *Abbruch:* Von n = 9 auf 10 kommen immer neue
   Ungleichungen hinzu.
3. **Nur falls Platz ist: U angreifen**, mit T gegen eine andere Baumform und k ≥ 8. Ein negativer Wert erledigt den Weg
   ohne S.

**Gesamtabbruch:** Bringen 1 und 2 in zwei Runden weder Beweis noch abgeschlossenes System, dann Halt.

**Wie weit ist es noch?** Bewiesen ist die Vermutung für alle k mit 4,25k+12 statt 3k+3 Blättern, für große k beliebig
nah an 3k. Die letzte Lücke ist keine kleinere Zahl, sondern eine fehlende Idee: Es gibt keine Zurückführung auf eine
endliche Rechnung. Meine Einschätzung, nicht belegt: Die Aussicht, sie in den nächsten Runden zu schließen, liegt bei
wenigen Prozent. Ein Teilergebnis zu J∞ ist wahrscheinlicher.

<div style="page-break-after: always"></div>

## 5. Das Kernproblem auf einer Seite (bleibt im Repo)

**Objekte.** Ein Baum T hat n beschriftete Blätter, alle inneren Knoten haben Grad 3. Für eine Färbung x der Blätter mit
zwei Farben sei l(x,T) die kleinste Zahl verschiedenfarbiger Kanten über alle Fortsetzungen von x auf die inneren Knoten
(Parsimonie-Wert). Für zwei Bäume T, S mit denselben Blättern sei

```
Δ(T,S)(z) = Σₓ z^{l(x,T)} (l(x,S) − l(x,T)),  Summe über alle 2ⁿ Färbungen
```

**Vermutung** (Fischer, arXiv 2403.01282, Vermutung 2, hier umformuliert). Für S ≠ T, k ≥ 1 und n ≥ 3k+3 ist
`[zᵏ]Δ(T,S) > 0`. In Worten: Unter allen Bäumen erklärt T die Färbungen, die auf T genau den Wert k haben, zusammen am sparsamsten,
und zwar als einziger. Für n = 3k+2 ist das falsch.

**Hinreichende Aussage.** Eine Kirsche {i,j} sind zwei Blätter am selben inneren Knoten. T° und S° entstehen durch
Löschen von i und j, Knoten vom Grad 2 werden entfernt. Zu zeigen: Für alle S ≠ T und jede Kirsche von T gilt, sobald k ≥ 1, a ≥ 0 und n+2a ≥ 3k+3,

```
(J★)   [zᵏ] (1+2z)ᵃ ( Δ(T,S) − (1+2z) Δ(T°,S°) ) ≥ 0
```

Daraus folgt die Vermutung durch Induktion (in Lean 4 geprüft). Es reicht sogar je Paar eine geeignete Kirsche mit
S° ≠ T°.

**Einfachster offener Teil.** Für k → ∞ am Rand n+2a = 3k+3 folgt aus J★ eine Aussage ohne k und a. Schon sie ist offen:

```
Λₙ(T,S) ≥ 3 Λₙ₋₂(T°,S°),   Λₙ(T,S) = Σₓ (−3 l(x,T)² + (2n−7) l(x,T)) (l(x,S) − l(x,T))
```

Offen ist selbst Λₙ(T,S) ≥ 0. Gleichheit fand sich nur bei Paaren aus vier gemeinsamen Zweierblöcken (n = 8).

**Bekannt.**
- Bewiesen (Lean): die Vermutung für n ≥ 4,25k+12 und für n ≥ (3+ε)k, k ≥ K(ε); für alle n ≥ 3k+3, wenn S aus T durch
  ein Umhängen entsteht oder beide Bäume höchstens sechs gemeinsame Blöcke haben.
- Gerechnet: J★ für alle Paare bis n = 11 (bis 10 exakt), dazu gezielte Suchen bei größeren n, kein Gegenbeispiel. Die
  kleinste gefundene Luft beträgt 4 bis 5 %.
- l(x,T) ist für alle Bäume gleich verteilt: Die Zahl der x mit l(x,T) = k hängt nur von n und k ab.

**Wo es hakt.** Der Term Δ(T,S) − (1+2z)Δ(T°,S°) zerfällt exakt in (A) Σ_y z^{l(y,T°)+dec(y)} (l(y,S°) − l(y,T°)), wobei
dec(y) = 1 ist, wenn der Fitch-Algorithmus in T° an der Stelle der Kirsche eine eindeutige Farbe liefert, und (B) einen
Kopplungsterm aus der Reaktion von S° an den Stellen von i und j und von T° an der Stelle der Kirsche, gewichtet mit
z^{l(y,T°)}. Die Induktionsannahme sagt über beide nichts, und (B) sowie der auf dec = 1 eingeschränkte Vorsprung können
negativ sein.

**Gesucht** ist eines davon: ein Beweis von J★ oder der Λ-Ungleichung, ein Gegenbeispiel, oder eine stärkere
Induktionsannahme, die (A) und (B) mitführt und beim Anfügen einer Kirsche erhalten bleibt.

**Was nicht geht.** Beträge oder Cauchy-Schwarz (zu knapp); punktweiser Vergleich je Färbung; S schrittweise so umbauen,
dass jeder Schritt hilft (Einzelschritte verschlechtern); alle inneren Kanten einzeln vergleichen; Monotonie in k oder
entlang von Umbauwegen (Gegenbeispiele bei n = 10 bis 33).
