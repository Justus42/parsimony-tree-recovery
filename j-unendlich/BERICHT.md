# Testfall J∞: ein Teil bewiesen (mit Rechner), der Rest offen, kein Gegenbeispiel

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10 (sechster Auftrag). **J∞ ist nicht bewiesen, J★ und die Vermutung auch nicht.** Alles hier ist nur behauptet: nichts gegengelesen, nichts in Lean, kein Mathematiker hat geprüft.
Auftrag und Bezeichnungen: `lageanalyse/BERICHT.md` (Pull Request 160), Abschnitte 2, 4 und 5.

T, S sind binäre Bäume auf denselben n Blättern, t = l(x,T), s = l(x,S), {i,j} ist eine Kirsche von T, die S **nicht** hat. T°, S° sind T, S ohne i und j.

    Λ(T,S) = Σ_x w_n(t)(s − t),   w_n(t) = −3t² + (2n−7)t,       J∞:  Λ(T,S) ≥ 3·Λ(T°,S°)

## 0. Kurz

| Frage | Antwort | Status |
|---|---|---|
| Folgt J∞ aus J★? | **ja**, die Herleitung stimmt | behauptet, kurze Handrechnung (Abschnitt 1) |
| Fall S° = T° (S entsteht, indem i und j einzeln woanders sitzen) | **J∞ gilt, sogar Λ(T,S) ≥ 2ⁿ/8, für jedes n** | behauptet, rechnergestützter Beweis (Abschnitt 3) |
| Fall S° ≠ T° | **offen**, Beweis nicht gelungen | Abschnitt 5 |
| Gegenbeispiel | **keins:** alle Paare mit 6 bis 10 Blättern exakt, gezielte Suche bis 17 Blätter | Rechnung (Abschnitt 2) |
| Ist dieser Testfall leichter als M? | **kaum:** Er liefert M für jedes Paar, bei dem T eine Kirsche hat, die S fehlt, sobald M für kleinere Paare gilt | behauptet, eine Zeile (Abschnitt 5) |

## 1. Die Herleitung aus J★ stimmt

Am Rand ist n + 2a = 3k + 3. Sei c_t = [z^{k−t}](1+2z)^a = C(a, k−t)·2^{k−t}. Dann ist

    c_t / c_{t+1} = 2(a−k+t+1)/(k−t) = 1 + (5 − n + 3t)/(k − t),   also   c_t = c_0·(1 + w_n(t)/(2k) + O(1/k²)),

denn Σ_{u<t} (n − 5 − 3u) = (n−5)t − 3t(t−1)/2 = w_n(t)/2. Weil Σ_x (s − t) = 0 ist, fällt der führende Teil weg: [z^k](1+2z)^a Δ(T,S) = c_0·Λ(T,S)/(2k) + O(c_0/k²).

Für den zweiten Teil wird z^{t°}(1+2z) ausgewertet: w_n(t) + 2w_n(t+1) = 3w_{n−2}(t) + 4n − 20. Die Konstante fällt wegen Σ_y (s° − t°) = 0 weg. Also wird aus [z^k](1+2z)^a(Δ(T,S) − (1+2z)Δ(T°,S°)) ≥ 0 für k → ∞ (k ≡ n+1 mod 2) genau J∞. Für S° = T° ist der zweite Teil null, die Herleitung gilt unverändert, J∞ heißt dann Λ(T,S) ≥ 0. ∎ (`check_general.py limit`)

Ein Verstoß gegen J∞ widerlegt also J★. Umgekehrt folgt aus J∞ nichts für ein bestimmtes k.

## 2. Suche nach einem Gegenbeispiel

*Luft* ist 1 − 3Λ(T°,S°)/Λ(T,S). Negativ hieße Gegenbeispiel.

| n | Umfang | Paare (T bis auf Umbenennung, mit markierter Kirsche) | Verstöße | kleinste Luft |
|---|---|---|---|---|
| 6, 7, 8 | alle | 180, 2.520, 56.700 | 0 | 0,368, 0,333, 0,192 |
| 9 | alle | 1.372.140 | 0 | 0,165 |
| 10 | alle | 43.513.470 | 0 | 0,150 |
| 11, 12, 13 | Suche | 12,6, 20,7, 11,7 Mio. Auswertungen | 0 | 0,153, 0,142, 0,145 |
| 14, 15, 16, 17 | Suche | 22,6, 11,0, 5,7, 2,5 Mio. | 0 | 0,142, 0,143, 0,142, 0,142 |

- `exhaustive.cpp` und `search.cpp` rechnen in ganzen Zahlen mit demselben Kern `jinf.h`. Positivkontrolle: Die Suche findet bei n = 8, 9, 10 genau die kleinsten Werte der vollständigen Rechnung. Sechs knappe Paare hat `check_general.py best` unabhängig nachgezählt.
- Die Luft bleibt ab n = 12 bei etwa 0,142 stehen. Das ist eine Beobachtung, kein Satz, und oberhalb von 17 Blättern wurde nicht gesucht.
- Mit **gemeinsamer** Kirsche ist es knapper (0,041 nach der Lageanalyse, 0 bei gemeinsamen Blöcken ab drei Blättern). Dieser Fall war nicht Teil des Auftrags.

## 3. Der Fall S° = T°

> **Satz 1 (behauptet, rechnergestützt).** Sei {i,j} eine Kirsche von T, aber nicht von S, und T − ij = S − ij. Dann ist Λ(T,S) ≥ 2ⁿ/8. Gleichheit kommt vor (n = 6).

**Schritt 1, exakte Formel.** Schreibe R = T° = S°, N = n − 2, y für eine Färbung der N Blätter, t° = l(y,R), t = t° + α, s = t° + β. Hier ist α ∈ {0,1} (eine Kirsche kostet höchstens eins mehr) und β ∈ {0,1,2}. Sei 𝓔 die Menge der x mit (α = 1, β = 0) oder (α = 0, β = 2). Dann gilt

    Δ(T,S) = (1 − z)·Σ_{x∈𝓔} z^{t°}      und      Λ(T,S) = Σ_{x∈𝓔} (6t° − 2n + 10).

*Beweis.* Die Längenverteilung ist für alle Bäume gleich, also Σ_x z^{t°}z^α = Σ_x z^{t°}z^β. Mit z^α = 1 + α(z−1) und z^β = 1 + β(z−1) + [β=2](z−1)² folgt Σ_x z^{t°}(β − α) = (1−z)Σ_x z^{t°}[β=2]. Weiter ist z^α(β − α) = (β − α) + (z−1)α(β−1), denn α² = α. Zusammen Δ = (1−z)Σ_x z^{t°}([β=2] − α(β−1)), und die Klammer ist genau dann 1, wenn x ∈ 𝓔, sonst 0. Der Übergang zu Λ ersetzt z^m durch w_n(m), aus z^{t°} − z^{t°+1} wird w_n(t°) − w_n(t°+1) = 6t° − 2n + 10. ∎

J∞ sagt hier also nur noch: **Auf 𝓔 ist t° im Mittel größer als (n − 5)/3 = N/3 − 1.** Der gewöhnliche Mittelwert von t° ist ungefähr N/3 − 2/9.

**Schritt 2, drei Arme.** i sitzt in S an einer Stelle q₁ von R, j an q₂, die Kirsche in T an p. Die Wege von q₁, q₂ und p treffen sich in einem Punkt. An jedem dieser drei Arme hängen Teilbäume, von denen nur die Blattzahl d zählt. Höchstens ein Arm ist leer. (Auch die Fälle „mehrere Stellen auf derselben Kante“ und „eine Stelle liegt auf dem Weg zwischen den anderen“ sind so erfasst, mit einem leeren Arm.) Jeder Arm wird zu einem Vektor aus Wahrscheinlichkeiten und ihren Ableitungen nach z bei z = 1, auf 8 Zuständen für q₁, q₂ und 14 für p. Dann ist

    Λ(T,S) = 12·2^N·Φ(Arm 1, Arm 2, Arm 3),   Φ = ½·2^{−N}·Σ_{x∈𝓔} (t° − N/3 + 1),

und Φ ist in jedem Arm linear. Ein weiterer Teilbaum der Größe d wirkt auf den Arm als lineare Abbildung A_d. Die A_d vertauschen miteinander (exakt geprüft).

**Schritt 3, nur Größen 1, 2, 3.** A_d hängt affin von (e, d·e) mit e = (−½)^d ab. Diese Punkte liegen für jedes d im Dreieck der Punkte zu d = 1, 2, 3. Also ist jeder Arm ein gewichtetes Mittel von Armen aus gleich vielen Teilbäumen der Größen 1, 2, 3, und es genügt, Φ dort zu prüfen.

**Schritt 4, lange Arme.** Sei c der gemeinsame Fixpunkt der A_d (der unendlich lange Arm) und v(D) der Vektor zum Arm D. Das Programm gibt einen Körper K mit endlich vielen Ecken an, für den A_d K ⊆ K gilt, und eine Zahl μ mit v(D) − c ∈ μK für alle Arme aus genau 20 Teilbäumen. Dann gilt v(D) ∈ c + μK auch für alle längeren Arme.

**Schritt 5, endliche Prüfung.** Φ ist in jedem Arm affin, sein Minimum liegt also an Ecken: Arme mit höchstens 19 Teilbäumen der Größen 1, 2, 3 und die Ecken von c + μK. Das sind 1634² · 1710 Tripel. Das Minimum ist 0,0416667 = 1/24 bei den Armen (2), (2), leer. Sobald ein Arm lang ist, ist Φ ≥ 0,074. Also Λ ≥ 12·2^{n−2}/24 = 2ⁿ/8. ∎

**Was exakt ist und was nicht.** Exakt in Brüchen: die Abbildungen, ihr Vertauschen, c, das Dreieck, A_d K ⊆ K und μ. In Gleitkomma: nur das Minimum über die Tripel, mit Rundungsfehler unter 10⁻¹¹ bei einem Abstand von 0,04. Dass das Minimum **genau** 1/24 ist, ist damit streng nur bis auf diesen Fehler gezeigt. Λ > 0 ist davon nicht berührt. Λ·8/2ⁿ = 1 am Beispiel ist exakt.

**Gegenprobe.** `check_formula.py` baut 120 zufällige Paare mit n = 6 bis 10, zählt Λ direkt nach der Definition und vergleicht mit der Formel aus Schritt 1 (Koeffizient für Koeffizient) und mit Φ aus Schritt 2. Alles stimmt. Der direkte Zähler benutzt nichts aus `certificate.py`.

**Was Satz 1 bringt.** Für diese Paare gilt M in der strengen Fassung. Ein neuer Fall der Vermutung für ein festes k ist das nicht. Die Formel aus Schritt 1 gilt aber für alle k: Für S° = T° sagt J★ genau [z^k](1+2z)^a(1−z)Σ_𝓔 z^{t°} ≥ 0. Das habe ich nicht weiterverfolgt, weil J★ ein anderer Thread bearbeitet.

## 4. Der allgemeine Fall: was bleibt übrig

Mit denselben Bezeichnungen (t = t° + α, s = s° + β, dec = 1, wenn R = T° an der Stelle p eine eindeutige Farbe hat) gilt exakt

    Λ(T,S) − 3Λ(T°,S°) = F₁ + F₂
    F₁ = Σ_y w_n(t°)·( (s° − t°) + Σ_{x über y} (β − α) )
    F₂ = Σ_y (2n − 10 − 6t°)·( dec·(s° − t°) + Σ_{x über y} α(β − 1) )

*Beweis.* Wie in Schritt 1: Σ_{x über y} z^α = 1 + 2z + z^{dec}, und z^{dec} = 1 + (z−1)dec. ∎ (330 Zufallspaare mit n = 7 bis 9 exakt, `check_general.py formula`)

- Für S° = T° lässt sich F₁ mit der gleichen Längenverteilung von T und S auflösen. Das ist der ganze Trick in Abschnitt 3.
- Für S° ≠ T° geht das nicht: In F₁ steht das Gewicht aus T°, aber β gehört zu S°. F₁ vergleicht T° mit einem S, in dem die Farben von i und j ausgewürfelt sind. Darüber sagt weder M noch eine Annahme für kleinere Paare etwas.
- F₁ allein ist manchmal negativ (23 von 330 Zufallspaaren), F₂ in dieser Stichprobe nie. Getrennt abschätzen geht also nicht.

## 5. Woran der Beweis für S° ≠ T° scheitert

1. **Er enthält M.** Gilt J∞ für eine Kirsche, die nur T hat, und ist Λ(T°,S°) ≥ 0, dann ist Λ(T,S) ≥ 0. Wer diesen Testfall beweist, beweist M für alle Paare, bei denen T eine Kirsche hat, die S fehlt, sofern M für kleinere Paare gilt. Übrig bliebe M nur für Paare, bei denen S alle Kirschen von T hat. Die Hoffnung der Lageanalyse, dieser Teil verlange deutlich weniger als M, trägt also kaum.
2. **Zwischenschritt „erst i und j in S zusammenhängen“ ist falsch.** Wäre S mit zusammengesetzter Kirsche nie schlechter für T als S selbst, bliebe nur der Fall gemeinsamer Kirschen. Aber:
   - j an i hängen oder i an j: falsch ab n = 11, Λ = 3132 gegen 3144 und 3144.
   - die Kirsche an die **beste** Stelle von S° setzen: hält in der Suche bis n = 13, bei n = 14 Gleichstand, falsch bei n = 15: Λ = 61192, der kleinste der 23 anderen Werte ist 61232.

   Beides mit zwei Programmen exakt gezählt (`check_general.py together`, dort stehen die Bäume; das zweite war eine nicht abgelegte Abwandlung von `search.cpp`, mit der die Beispiele gefunden wurden). Bei n = 13 war für J★ schon bekannt, dass der Schritt mit i oder j fällt (`../versuche/jede-kirsche.md`).
3. **Der Beweis aus Abschnitt 3 überträgt sich nicht.** Er lebt davon, dass T und S außerhalb von drei Wegen gleich sind. Sind T° und S° verschieden, gibt es keine endliche Zustandsmenge mehr.

## 6. Empfehlung

1. **Satz 1 prüfen lassen**, vor allem Schritt 2 (sind alle Lagen von p, q₁, q₂ erfasst?) und Schritt 4.
2. **J∞ für S° ≠ T° nicht weiter direkt angehen.** Nach Punkt 1 in Abschnitt 5 ist es fast so schwer wie M. Nach dem Abbruchkriterium der Lageanalyse spricht das auch gegen weitere direkte Anläufe auf das volle J★.
3. Die Formel aus Schritt 1 an den Thread zu J★ geben. Sie erledigt dort den Fall S° = T° vielleicht für alle k.

## 7. Wiederholen

```
cd j-unendlich                                  # Python 3 mit numpy und scipy
python3 certificate.py 20                       # Satz 1, etwa 20 s
python3 check_formula.py 1                      # Gegenprobe, etwa 1 min
python3 check_general.py                        # limit, best, formula, together, zusammen etwa 5 min
g++ -O3 -march=native -std=c++17 -o /tmp/exh exhaustive.cpp && /tmp/exh 9 0 1      # braucht AVX-512
g++ -O3 -march=native -std=c++17 -o /tmp/search search.cpp && /tmp/search 12 40 1 0
```

Ausgaben in `ergebnisse/`. In den Ausgaben der C++-Programme steht Λ/2, weil Blatt 0 eine feste Farbe hat. Suchen mit Zeitgrenze liefern je nach Rechner andere Umfänge. Die Werte für n = 11 bis 13 stammen aus Läufen, deren Ausgabe nicht abgelegt ist.

**KI-Nutzung:** Text, Beweise und Programme stammen von Claude Opus 5.6. **Quellen:** die genannten Ordner dieses Repos. Dass die Längenverteilung für alle Bäume gleich ist, steht bei Carter, Hendy, Penny, Székely, Wormald (1990), im Repo schon benutzt. Ob Satz 1 anderswo steht, wurde nicht gesucht. Aus fremden Repos wurde nichts benutzt.
