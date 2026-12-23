# J★ im Fall S° = T°: bewiesen für alle k (mit Rechner), sogar streng

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10 (siebter Auftrag). **Alles hier ist nur behauptet:** nichts gegengelesen, nichts in Lean, kein Mathematiker hat geprüft. **Fischers Vermutung im Ganzen ist nicht bewiesen, J★ auch nicht:** Der Fall S° ≠ T° bleibt offen.

> **Nachtrag vom 23.12.2026:** Der Satz und die Folgerung sind inzwischen **in Lean geprüft** (`../lean/Parsimony/SameRest.lean`, Pull Request 170, Urteil in `../pruefungen/pr-170.md`). Das gilt für die Lean-Sätze. Dieser Text hier hat kein eigenes Prüfurteil, der Vermerk „nur behauptet“ gilt für ihn weiter.
> **Ergänzung zu Abschnitt 5:** Ist kein Arm leer, fallen dort DXX, XDX und XXD ohne Begründung weg. Das ist erlaubt, weil D Stufe 0 hat, diese Summanden also nicht negativ sind.

T, S sind binäre Bäume auf denselben n Blättern, t = l(x,T), s = l(x,S), Δ(T,S) = Σ_x z^t (s − t). {i,j} ist eine Kirsche von T, die S **nicht** hat. T°, S° sind T, S ohne i und j.

> **Satz (behauptet, rechnergestützt).** Sei T° = S°. Dann ist für alle ganzen k ≥ 1, a ≥ 0 mit n + 2a ≥ 3k + 3
>
>     [z^k] (1+2z)^a Δ(T,S) > 0.

**Folgerung (a = 0).** T gewinnt gegen S für jedes k ≥ 1 mit n ≥ 3k + 3, also im ganzen Bereich von Fischers Vermutung. S ist dabei jeder Baum, der aus T entsteht, indem man die zwei Blätter einer Kirsche einzeln an andere Stellen setzt.

## 0. Antworten auf den Auftrag

| Frage | Antwort |
|---|---|
| J★ für S° = T°, alle k | **ja** (behauptet). Der zweite Teil von J★ ist hier null, denn Δ(T°,S°) = 0 |
| Streng? | **ja**, auch genau am Rand n + 2a = 3k + 3 |
| Mehr als „ein Umhängen“ und „höchstens sechs Blöcke“? | **ja.** Es sind zwei Umhängungen, und die Zahl der gemeinsamen Blöcke ist unbegrenzt. Beispiel mit n = 11 in Abschnitt 6 |
| Neues Paar (n, k), für das die Vermutung für alle Bäume gilt? | **nein**, der Satz erledigt eine Klasse von Baumpaaren |
| Gegenbeispiel? | keins. Alle Paare dieser Art mit 4 bis 14 Blättern direkt ausgezählt |

## 1. Umformung

**Formel.** R = T° = S° hat N = n − 2 Blätter, t° = l(y,R). Sei 𝓔 die Menge der Färbungen x mit (t − t°, s − t°) = (1, 0) oder (0, 2), und h(z) = ½ Σ_{x∈𝓔} z^{t°}. Dann ist

    Δ(T,S) = 2(1 − z) h(z).                                                            (1)

*Beweis.* α = t − t° ∈ {0,1}, β = s − t° ∈ {0,1,2}. Die Längenverteilung ist für alle Bäume gleich, also Σ z^{t°}z^α = Σ z^{t°}z^β. Mit z^α = 1 + α(z−1) und z^β = 1 + β(z−1) + [β=2](z−1)² folgt Σ z^{t°}(β − α) = (1−z)Σ z^{t°}[β=2]. Weiter ist z^α(β − α) = (β − α) + (z−1)α(β−1). Zusammen Δ = (1−z)Σ z^{t°}([β=2] − α(β−1)), und die Klammer ist 1 auf 𝓔 und sonst 0. ∎ (Dieselbe Rechnung steht in Pull Request 164, `j-unendlich/BERICHT.md`.)

**Substitution** (wie in `../viele-tausche/BEWEIS.md`): u² = 1 + 2z, z = w u³. Dann ist u eine Potenzreihe in w mit

    [w^m] u^r = (r/m!) Π_{i=1}^{m−1} (3m + r − 2i),   m ≥ 1,                             (2)

für r > 0 also lauter positive Koeffizienten. Mit **F = h·u^{6−N}/z** gilt

    [z^k](1+2z)^a Δ = 2 [w^{k−1}] F · u^{n+2a−3k−3}.                                     (3)

*Beweis.* Lagrange für z = wφ(z), φ = (1+2z)^{3/2}: [z^k] H φ^k = [w^k] H/(1 − zφ'/φ), und 1 − zφ'/φ = (1−z)/(1+2z). Man setzt H = 2(1−z) h u^{2a−3k}. ∎

„A ⪰ 0“ heißt ab jetzt: Alle Koeffizienten von A als Reihe in w sind ≥ 0. Wegen (3) genügt: **Alle Koeffizienten von F sind positiv.**

## 2. Drei Arme

i sitzt in S an einer Stelle q₁ von R, j an q₂, die Kirsche in T an p. Die drei Wege treffen sich in einer Ecke. Jeder der drei *Arme* ist eine Folge hängender Teilbäume (*Blöcke*), von denen nur die Größen d zählen, höchstens ein Arm ist leer. Liegen mehrere Stellen auf einer Kante oder liegt eine auf dem Weg zwischen den anderen, ist genau ein Arm leer.

Ein Arm D wird mit Fitchs Regel von außen nach innen durchlaufen. Das ist ein endlicher Automat. Seine Zustandspolynome lassen sich durch **fünf Größen** D, g, b, d, k ausdrücken (Polynome in z, Start am leeren Arm: D = 1, sonst 0):

| | weiterer Block der Größe 1 | weiterer Block der Größe 2 |
|---|---|---|
| D | z g | 2z D + z g |
| g | D | D + 2z g |
| b | g + b + d | (1+2z) b + g + d |
| d | z(b + k) | 2z d + z(b + k) |
| k | d + k | (1+2z) k + d |

(Lies: der neue Wert von b ist g + b + d. Der Name D für die erste Größe hat mit dem Arm nichts zu tun.) h ist in den drei Armen **trilinear in diesen fünf Größen**, mit 120 Koeffizientenpolynomen. (Der Arm zu p hat zunächst sechs Größen, zwei davon kommen in h aber nur als Summe D vor.) Dass die Tabelle für jeden Arm stimmt, folgt durch Induktion über die Blöcke: Das Programm prüft die Identität für einen weiteren Block und den leeren Arm.

**Nur Größen 1 und 2.** Ein Block geht linear über (X_d, Y_d) ein, und beide erfüllen f(d) = f(d−1) + 2z f(d−2) für d ≥ 2, mit f(0) = „Block fehlt“. Zweimal eingesetzt und normiert, f̂(d) = f(d) u^{−d}:

    f̂(d) = f̂(d−2) + 2w f̂(d−3)   für d ≥ 3.                                            (4)

Rechts stehen nur nichtnegative Vielfache kleinerer Fälle. Jede Aussage ⪰ 0, die linear in jedem Block ist und mit u^{−Größe} normiert ist, muss man also nur für Arme (1)^a(2)^b zeigen. Die Reihenfolge ist egal, weil die Schritte vertauschen (geprüft).

## 3. Was zu zeigen ist

Ein Ausdruck f (Linearkombination der fünf Größen, Koeffizienten Polynome in z) hat **Stufe p**, wenn u^{p−A} f(D) ⪰ 0 für **jeden** Arm D gilt, A = Gesamtgröße von D. Multiplikation mit z = wu³ senkt die Stufe um 3. Dazu kommen Faktoren, die eine nichtnegative Reihe geben:

- u^{−2}(1+2z) = 1 und u^{−1}(1+z) = (u + u^{−1})/2 ⪰ 0,
- u^r(1 − cz) ⪰ 0 für 0 < c < 1 und r = 3c/(1−c).

*Beweis.* Nach (2) ist der m-te Koeffizient von u + u^{−1} gleich (Π(3m+1−2i) − Π(3m−1−2i))/m! ≥ 0. Weiter ist 1 − cz = 1 + c/2 − (c/2)u². Die Produkte aus (2) zu r+2 und r haben den Quotienten (3m+r)/(m+r+2) ≤ 3, also genügt (1 + c/2) r ≥ (3c/2)(r+2), das heißt r(1−c) ≥ 3c. ∎

Zwei oder drei Arme lassen sich zu einem Arm zusammenlegen. Die fünf Größen des vereinigten Arms sind bilinear in denen der Teile (Formeln in `certificate.json`, Beleg wieder durch Induktion über die Blöcke).

**Zerlegung.** Mit X = b + d + g + k gilt die exakte Identität

    h = (z/4)·(XXX + DXX + XDX + XXD) + Σ_{r=1}^{142} c_r z^{j_r+1} m_r(z) · f_r f'_r f''_r,        (5)

c_r > 0 rational, j_r ≥ −1. Jeder Faktor f ist einer von 42 Ausdrücken, ausgewertet an einem Arm oder an zusammengelegten Armen (dann stehen weniger Faktoren da), jeder Summand ist über das Vertauschen der Arme zu q₁ und q₂ symmetrisiert, und die Stufen erfüllen Σp ≤ 6 + 3j_r + (Gutschrift von m_r). Haben alle 42 Ausdrücke ihre Stufe wirklich, dann ist jeder Summand in F = h u^{6−N}/z ⪰ 0.

## 4. Die 42 Stufen gelten für alle Arme

Das ist der eigentliche Punkt. Bequemer sind W = b − k, V = b + k und e = d/z. Dann ist V = V₁, e = V₀ in einer Familie V_s mit V_s ↦ u²V_s + 2zV_{s−1} + g·X_s bei einem Block der Größe 2. Eine Stufe fällt in drei Schritten, a = Zahl der Einerblöcke, b = Zahl der Zweierblöcke:

1. **Familie S, festes a von 0 bis 9.** 21 Ausdrücke mit Stufen. Hängt man einen Zweierblock an, ist jeder neue Wert eine nichtnegative Kombination der alten Ausdrücke mit passender Stufe. Gelten die Stufen also bei einem b₀(a), dann für alle b ≥ b₀(a). Hier ist b₀ = 16, 13, 11, 10, 9, 8, 7, 6, 5, 4.
2. **Die 42 Ausdrücke für a ≤ 7, dazu 23 „Kettenausdrücke“ für a = 8, 9, alle b.** Für b < b₀(a) direkt, ab b₀(a) durch denselben Induktionsschritt zusammen mit S.
3. **a ≥ 8.** Die 23 Kettenausdrücke sind unter zwei weiteren Einerblöcken abgeschlossen, gelten also von a = 8, 9 aus für alle a ≥ 8 und alle b. Die 42 Ausdrücke sind nichtnegative Kombinationen von ihnen. Der Kern ist ein Dreierzyklus: V₁+W, V₀−W, V₋₁+W−D/(2z), bei dem das Vorzeichen von W wechselt.

**Direkte Fälle, für alle Ordnungen zugleich.** Bei einem festen Arm ist u^E q(z) mit einem Polynom q zu prüfen. Nach (2) ist der k-te Koeffizient für k > g = grad q gleich P_k·R(k), mit P_k = Π_{l=1}^{k−1−g}(3k+E−2l)/k! und einem Polynom R vom Grad ≤ g. Das Programm prüft die ersten Koeffizienten einzeln und dann, dass R(k₀ + t) nur nichtnegative Koeffizienten in t hat. Das sind 4233 solche Prüfungen, alle mit ganzen Zahlen.

## 5. Streng

X ist auf einem Arm der Gesamtgröße A gleich X_A (Induktion), D ist 1 auf dem leeren Arm. Aus (5) folgt F ⪰ ¼·u^{6−N}·(XXX + DXX + XDX + XXD). Sei X̂_A = u^{2−A}X_A. Nach (4) ist X̂_1 = X̂_3 = u, X̂_2 = 1, und für A ≠ 2 sind alle Koeffizienten positiv, der konstante ist immer 1.

- **Ein Arm leer:** F ⪰ ¼ u² X̂_A X̂_B, alle Koeffizienten positiv.
- **Kein Arm leer, nicht alle Größen 2:** F ⪰ ¼ X̂_A X̂_B X̂_C, alle positiv.
- **Alle Größen 2:** Arme (2) oder (1,1), acht Fälle, direkt geprüft.

Mit (3) folgt der Satz, weil u^{n+2a−3k−3} konstanten Koeffizienten 1 und sonst Koeffizienten ≥ 0 hat. ∎

## 6. Ist das neu im Projekt?

- **Geprüft** (Lean) sind bisher Paare, die durch **ein** Umhängen entstehen, und Paare aus höchstens **sechs** gemeinsamen Blöcken.
- `example_beyond.py` gibt ein Paar mit n = 11: drei Arme aus je drei einzelnen Blättern. Alle 240 Bäume, die aus T durch ein Umhängen entstehen, sind aufgezählt, S ist nicht dabei. T und S haben keine gemeinsame Kirsche und keine gemeinsame innere Kante. Es gibt also 11 gemeinsame Blöcke, alle von Größe 1. Mit längeren Armen wächst die Zahl beliebig.
- Dieses Paar fällt auch nicht unter die **behaupteten** Klassen im ganzen Bereich, die ich nachgesehen habe: höchstens neun Blöcke (`../gemeinsamer-schnitt/`), Gruppen mit höchstens acht Armen (`../gruppen/`). Ohne gemeinsame innere Kante ist es eine einzige Gruppe mit elf Armen.
- Überschneidungen gibt es: Liegt q₁ oder q₂ neben p, ist es ein einziges Umhängen.
- Ob der Satz außerhalb des Projekts bekannt ist, wurde nicht gesucht.

**Nutzen für J★.** Der Fall S° = T° ist kein Hindernis mehr. Als Anfang einer Induktion über Kirschen reicht das nicht, weil im allgemeinen Schritt T° ≠ S° ist. Der Beweis überträgt sich nicht von selbst: Er lebt davon, dass T und S außerhalb von drei Wegen gleich sind.

## 7. Was ist exakt, was nicht

- `check_certificate.py` benutzt nur Python-Standardbibliothek, Brüche und ganze Zahlen, und glaubt dem Zertifikat nichts. Laufzeit etwa 3 Sekunden. Absichtlich verfälschte Zertifikate (12 Versuche) lehnt es ab.
- `build_certificate.py` sucht das Zertifikat mit linearen Programmen in Gleitkomma und löst die Koeffizienten danach exakt. Darauf muss sich niemand verlassen.
- `check_trees.cpp` benutzt weder Formel (1) noch Arme noch Zertifikat: alle Baumformen R, alle Lagen, Δ direkt über alle Färbungen gezählt, für 1 ≤ k ≤ 14 und alle a mit 3k+3 ≤ n+2a ≤ 3k+9. Kein Verstoß.
- `check_arms.py` vergleicht an 600 Zufallspaaren (n = 4 bis 10) Δ aus einer Zählung an echten Bäumen mit 2(1−z)h aus den Armen und prüft (3).
- Nur von Hand, also besonders lesenswert für einen Prüfer: Abschnitt 1, die Lagen in Abschnitt 2, (4), die Faktoren in Abschnitt 3 und die Logik der drei Schritte in Abschnitt 4.

## 8. Empfehlung

1. Frischen Prüfer ansetzen, am besten mit eigenem Prüfprogramm für `certificate.json`.
2. Danach Lean: Das Zertifikat ist klein (142 + rund 300 Zeilen Kombinationen), Formel (1) und (3) sind kurz. Der größte Aufwand dürfte der Übergang von Bäumen zu Armen sein.

## 9. Wiederholen

```
cd j-stern-gleich
python3 check_certificate.py                     # der Beweis, etwa 3 s, nur Standardbibliothek
python3 check_arms.py 1                          # Gegenprobe Arme gegen Bäume
g++ -O3 -march=native -std=c++17 -o /tmp/check_trees check_trees.cpp && /tmp/check_trees 12
python3 example_beyond.py                        # Beispiel aus Abschnitt 6
python3 build_certificate.py                     # Zertifikat neu suchen (numpy, scipy), etwa 1 min
```

Ausgaben in `ergebnisse/`.

**KI-Nutzung:** Text, Beweis und Programme stammen von Claude Opus 5.6. **Quellen:** die Substitution u² = 1 + 2z, z = wu³ und die Blockpolynome aus `../viele-tausche/` und `../umhaengen/`, Formel (1) aus Pull Request 164. Dass die Längenverteilung für alle Bäume gleich ist, steht bei Carter, Hendy, Penny, Székely, Wormald (1990). Aus fremden Repos wurde nichts benutzt.
