# Dreierumbauten ohne Abstand: gemeinsamer Träger und Störterm
24. Dezember 2026 – Dot; reine Prosa und exakte Rechnungen, keine Lean-Formalisation.

## Urteil

| Ergebnis | Belegart | Geltungsbereich |
|---|---|---|
| Universeller Preis minus expliziter Störterm, Gleichung (1) | bewiesen (Spezialisierung der bekannten Summenformel, nochmals hergeleitet) | Beliebig viele disjunkte pendant Dreierumbauten auf beliebigem gemeinsamem Träger |
| Exakter Verzweigungsoperator mit fünf Polynomen, Gleichung (2) | bewiesen | Beliebige Dichte und Verzweigung |
| Positivität von D_k | gerechnet | Dicht gepackte Träger bis 300 Dreier, n=900, k=299; weitere Formen, alle erlaubten k in ausgewählten Fällen |
| Bisherige stärkere Normierung P·u^(2−N) | widerlegt, exakte Rechnung | Schon außerhalb eines Armes mit N=11, drei Dreierumbauten |
| Zwei Einheiten zusätzlicher Blattspielraum im Quotientenvergleich, Gleichung (5) | vermutet, exakt getestet | 2055 kleine Typbäume, 240 Zufallsformen mit 10–33 Blättern und 12 dichte große Formen |
| D_k>0 ab n≥3k+3 für die ganze gefragte Klasse | offen | Der Induktionsschluss an einer beliebigen Verzweigung fehlt |

**Kein allgemeiner Ausschluss eines negativen Störterms gelungen.** Der Pilot reduziert das Problem auf eine einzige univariate Koeffizientenungleichung für ein gemeinsames definites Randzeichen; die Reduktion kostet weder einen festen Abstand noch einen Faktor pro Umbau. Die drei Kandidaten unten liefern keinen vollständigen Beweis. Ich beende den Pilot gemäß Abbruchregel.

## 0. Vorbestand und Klasse

Gelesen (main, nur lesend):
- [viele-tausche/BEWEIS.md](https://github.com/Justus42/parsimony-tree-recovery/blob/main/viele-tausche/BEWEIS.md), insbesondere §§1–5, 8 (Blob 02e0e0cb7c74b30f59b32fe8ae4fd745cbca87e2). Satz A benötigt zwei freie Ecken, Satz B an den Verzweigungen bzw. nicht einfachen Ereignissen 17; die Summenformel von Satz 3 gilt dagegen schon für eckenfremde Nachbartausche ohne Abstand.
- [gruppen/BEWEIS.md](https://github.com/Justus42/parsimony-tree-recovery/blob/main/gruppen/BEWEIS.md), insbesondere §§1, 3, 7, 9 (Blob a18d0207a41f3a08ea1b43d29a41fcdca6705ba9). Satz D reduziert den Abstand entlang eines Weges auf eine freie Ecke; Satz C erlaubt Gruppen bis acht Arme, aber verlangt eine bzw. bis 79 freie Ecken. Satz E bleibt bedingt. Diese Sätze decken den frei verzweigten, dicht mit Dreiern belegten Träger nicht vollständig ab.

Die genaue Klasse des Piloten: Gemeinsam ist ein ungewurzelter binärer Träger. An beliebigen, nicht unbedingt voneinander entfernten Trägerblättern sitzt ein pendant gewurzelter Dreier mit drei privaten Blattbeschriftungen. In T ist er ((a,b),c), in S ((a,c),b). Andere Trägerblätter können gewöhnliche Blätter oder beliebige gemeinsame Wurzelbäume sein. Mindestens ein Dreier ist geändert. Kein Überlappen der privaten Dreierblätter; überlappende oder ineinander verschachtelte Umbauten anderer Art sind nicht gemeint. Der Träger darf beliebig groß sein und an allen drei Armen einer Verzweigung unmittelbar geänderte Teilbäume tragen.

Notation: b = Anzahl der geänderten Dreier, n = Gesamtblattzahl, Δ(z)=Σ_x z^{l(x,T)}(l(x,S)−l(x,T)), D_k=[z^k]Δ. Beide Farben werden gezählt, nicht modulo Komplement. Die Variable b für die Anzahl steht nur im globalen Ausdruck; der lokale Polynomzustand b unten ist davon zu unterscheiden.

## 1. Bewiesen: universeller Preis und exakter Störterm

Fitch-Zustände 0,1,*={0,1}; am gemeinsamen binären Knoten wird der Schnitt der beiden Mengen gebildet, falls nichtleer, sonst die Vereinigung mit Kostenzuwachs 1. Der Randzustand enthält genau die möglichen optimalen Wurzelfarben.

Nummeriere die b geänderten Dreier beliebig. Sei S_j der Baum nach Änderung der ersten j Dreier (S_0=T). Beim j-ten Dreier entferne seine drei Blätter und betrachte den übrigen gewurzelten Baum U_j am früheren Anschluss. In U_j vergleicht man T mit S_{j−1}; der Bezugsscore bleibt immer der von T. Setze N=n−3. Sei P_j(z) die Zahl der Färbungen von U_j mit Randzustand 0 in beiden Bäumen, gewichtet mit z^(Fitch-Kosten in T).

Für die lokale Teleskopsumme ist nur das Zustandspaar (g,h) des Restes wichtig. Bei einem festen Mehrheitszeichen m im Dreier ändern zwei der drei nichtkonstanten Färbungen ihre Randmeldung:
- der Dreier meldet in T das Sternzeichen, in S_j das Mehrheitszeichen m;
- der andere meldet in T m und in S_j das Sternzeichen.
Beide haben interne Kosten 1. Sind h=m oder h=*, entsteht kein Scoreunterschied. Ist h das Gegenzeichen, ergeben sich +1 bzw. −1. Bei g=h sind die beiden T-Gewichte z bzw. z²; andernfalls sind sie gleich. Nach Komplementierung ist die Summe über beide möglichen Mehrheitszeichen 2z(1−z)P_j(z). Dies beweist die Teleskopidentität ohne Abstandsvoraussetzung. Es ist auch genau Satz 3 aus VT §4 mit X_a=X_b=X_c=X_1=1.

Die Randmarginale X_N(z) für ein bestimmtes definites Zeichen hängt nur von N ab. Es gilt X_0=0, X_1=X_2=1, X_{N+1}=X_N+2zX_{N−1}, Y_N=2zX_{N−1} für N≥1 (Y ist die Sternmarginale). Das folgt durch Fitch-Verknüpfung: X'=X_A X_B+X_A Y_B+Y_A X_B und Y'=2zX_A X_B+Y_A Y_B. Die beiden benötigten Additionsidentitäten folgen aus der X-Rekursion durch Induktion über eine Teilbaumgröße. Insbesondere

    X_N(z) = Σ_{r≥0} 2^r binom(N−1−r,r) z^r.

Definiere Q_j als Zahl bei (0,1), A_j bei (0,*), jeweils mit T-Gewicht. Dann P_j=X_N−Q_j−A_j.

**Exakte Zerlegung (1):**

    Δ(z) = 2z(1−z) [ b X_N(z) − E(z) ],
    E(z) = Σ_j (Q_j(z)+A_j(z)),   N=n−3.

Der erste Anteil ist der universelle Dreierpreis, der zweite die Störung. E hängt von der gewählten Teleskopordnung nur scheinbar ab: (1) zwingt dasselbe Polynom in jeder Ordnung. Es wird keine statistische Unabhängigkeit von Restbäumen vorausgesetzt. Für r=k−1 gilt

    D_k/2 = b (X_{N,r}−X_{N,r−1}) − (E_r−E_{r−1}),

negative Indizes bedeuten 0. Für r≥1 ist

    X_{N,r}/X_{N,r−1}
      = 2 (N−2r+1)(N−2r) / [r(N−r)] > 1   bei N≥3r+3.

Der reine Preis ist somit strikt positiv am gesamten Zielrand. Die Schwierigkeit ist die **Differenz** des Fehlers, nicht sein bloßer Gesamtbetrag. Insbesondere genügt nicht E_r≤b X_{N,r}, denn der reine Preis ist nahe dem Rand nur eine kleine Differenz großer Koeffizienten.

## 2. Bewiesen: freie Verzweigung ist ein bilinearer Operator

Für einen gewurzelten Außenteilbaum mit N Blättern sei M der nach dem T-Score gewichtete gemeinsame Randzustand (Zeilen T, Spalten bisheriges S, Reihenfolge 0,1,*):

    M = [ p q a ]
        [ q p a ]
        [ b b c ].

Komplementierung erklärt alle Gleichheiten. Die Anfangszustände (p,q,a,b,c) lauten:
- gemeinsames Blatt (1,0,0,0,0);
- unveränderter Dreier (1+2z,0,0,0,2z);
- geänderter Dreier (1+z,0,z,z,0).

Die acht Färbungen jedes Dreiers liefern genau diese fünf Einträge. Insbesondere sind geänderte Dreier nicht randneutral.

Für zwei Kinder (p,q,a,b,c) und (P,Q,A,B,C), bezeichne F(i,j) den Fitch-Schnitt bzw. die Vereinigung, ε(i,j) den Kostenzuwachs (0 oder 1). Für jede der 81 Kombinationen zweier gemeinsamer Zustände multipliziere die beiden Gewichte und z^{ε(i_T,j_T)}; addiere zum Zielzustand (F(i_T,j_T),F(i_S,j_S)). Das liefert exakt:

    p' = A b+A p+B a+B p+C p+P a+P b+P c+P p
    q' = A b+A q+B a+B q+C q+Q a+Q b+Q c+Q q
    a' = A a+A c+B p+B q+C a+P b+P q+Q b+Q p
    b' = z A p+z A q+B b+B c+C b+z P a+z P q+z Q a+z Q p
    c' = 2z A a+2 B b+C c+2z P p+2z Q q.             (2)

Die beiden T-Marginalen sind p+q+a=X_N und 2b+c=Y_N. Ein gemeinsamer größerer Block kann auf gewöhnliche gemeinsame Blätter zurückgeführt werden. Damit beschreibt (2) sämtliche erlaubten Außenteile, keine lineare Modellannahme. Speziell ergibt die erste Zeile p' zahlreiche nichtnegative Summanden in z; q und a sind aber nicht getrennt von p. Genau das erschwert die Monotonie ihrer Koeffizientendifferenzen.

## 3. Gerechnet: zunächst die Schwelle mit dicht gepackten Dreiern

Die Rekursion (2) wurde unabhängig von den vorhandenen Repo-Prüfern implementiert. Zusätzlich zählt ein zweiter Moment den S-Score unter der Gewichtung nach dem T-Score. Bei Verzweigung multiplizieren sich die Zählungen und die S-Momente werden mit der Produktregel plus dem S-Kostenzuwachs fortgeschrieben. Damit ergibt sich D_k direkt, ohne die Teleskopordnung wählen zu müssen.

Gezählt wird ganzzahlig: Basis 2^(n+20) für die z-Koeffizienten, mit genügend Abstand, da die gesamte Anzahl ≤2^n und die Summe der Scores ≤n·2^n. Es gibt also keine Überträge zwischen den Koeffizienten. Für alle getesteten Bäume ist Σ_k Anzahl_k=2^n separat geprüft. Das Einfügen einer gemeinsamen Wurzel in eine Trägerkante ändert keinen Parsimoniewert.

| Dreierzahl | n | k am Rand | Kette / balanciert / zufällig | Stellenzahl von D_k bei allen drei |
|---:|---:|---:|---|---:|
| 3 | 9 | 2 | >0 / >0 / >0 | 2 |
| 30 | 90 | 29 | >0 / >0 / >0 | 26 |
| 100 | 300 | 99 | >0 / >0 / >0 | 89 |
| 200 | 600 | 199 | >0 / >0 / >0 | 179 |
| 300 | 900 | 299 | >0 / >0 / >0 | 270 |

Die Tabellenwerte sind exakte ganze Zahlen, nicht Simulationen. „Zufällig“ bezeichnet nur die Auswahl der Trägerform, nicht die Berechnung. Es wurden zusätzlich 20 gemischte dichte Träger mit 100–119 Änderungen, gemeinsamen Dreiern und einzelnen Blättern am exakten Rand getestet. Bei 12 großen dichten Formen wurde nochmals jedes zulässige k geprüft.

Unabhängige Kontrolle durch vollständige 2^n-Färbungsenumeration und direkte Fitch-Rechnung: n=6,9,10,11,12,15 (sechs Paare). Dabei wurden alle 9 Randzustände, jeder T-Score, die S-Momente und die Teleskopidentität (1) verglichen. Beispiele: für n=9 und drei Dreier D_2=36; für n=12 und vier Dreier D_3=300; für n=15 und fünf Dreier D_4=2402. Außerhalb des Zielbereichs kommen negative D_k vor; der Prüfer erzwingt sie dort ausdrücklich nicht.

## 4. Drei Kandidaten für die Kontrolle des Störterms

### Kandidat 1: Koeffizientenpositivität nach der VT-Variablentransformation

Übernommen: u²=1+2wu³, z=wu³; u(0)=1. VT §2 leitet (auch direkt aus dem formalen Residuum nachrechenbar) her:

    D_k = 2 [w^{k−1}] Σ_j P_j(z(w)) u^(5−N) · u^(N−3k).       (3)

Bei n≥3k+3 ist N−3k≥0. Die Potenz u^e hat für ganzzahliges e≥0 nichtnegative Koeffizienten, für e>0 positive. Erster Kandidat war die stärkere bekannte Normierung u^(2−N) P_j, um direkt in die bisherigen Kugeln zu passen.

**Exakter Gegenbeleg:** Schreibe s für geänderten Dreier, l für gemeinsames Blatt. Am gewurzelten Außenteilbaum

    (s, ((l,l),(s,s)))   (N=11)

sind die Koeffizienten von p in z: (1,17,96,196,136,16). Die Reihe p u^(2−11) beginnt mit

    1 + 8w + (33/2)w² − 2w³ + (63/8)w⁴ + 40w⁵ + …

Die Zahl −2 ist exakt; das widerlegt die stärkere lokale Normierung, nicht Fischers Aussage. Dieser Außenteilbaum kann vorschriftsgemäß an einen weiteren (noch umzubauenden) Dreier angeschlossen werden. Der negative Ordnung-3-Koeffizient allein betrifft nicht die Zielschwelle für n=14.

**Abschwächung:** Für (3) reicht bereits u^(5−N)p≥0 koeffizientenweise. Wenn sie für jeden Außenteilbaum gälte, wäre D_k>0: Beim ersten Teleskopschritt ist P_1=X_N. Aus VT §3 oder aus der X-Rekursion X_N=u²X_{N−2}+2wu³X_{N−3} für N≥4 folgt die Koeffizientenpositivität von X_N u^(2−N) (Anfang X_1=u, X_2=1, X_3=u nach Normierung), multipliziert mit u³ also strikte Positivität in jeder Ordnung. Für den gewurzelten Teil reicht sogar u^(3−N)p≥0.

Gerechnet bis Ordnung 20: alle 2055 unbeschrifteten gewurzelten binären Typbäume mit 1–6 Endblöcken (Endblocktypen s,t,l, t=gemeinsamer Dreier), sowie 240 weitere Formen mit 10–33 Originalblättern. Beide abgeschwächten Normierungen halten in dieser Rechnung. **Vermutet**, kein allgemeiner Induktionsschluss.

Die Berechnung verwendet die exakte Lagrange-Formel

    [w^r]u^e = e/r! ∏_{i=1}^{r−1}(3r+e−2i),  r≥1.

Einschließlich negativer ganzzahliger e; konstant ist der Koeffizient 1.

### Kandidat 2: endlich erzeugte Verzweigungskugel für (2)

Versuch, die Störung ohne Abstand über endlich viele normierte lineare Formen im Fünferzustand abzuschließen. Die Wahl der Gewichte 0…5 war aus den kleinen Typbäumen motiviert. Für jede vorgeschlagene Form L·u^(W−N) wurde gefragt, ob die bilineare Zielseite als nichtnegative Summe von Produkten zweier Kinderformen und zugelassener positiver Reihenfaktoren darstellbar ist.

Geprüfte Multiplikatoren sind 1, z, 1+2z, 1+z und (e+3)−ez, soweit der kombinierte Normierungsexponent e die Koeffizientenpositivität des Faktors gestattet. Die nötige Positivität lässt sich über die Lagrangeformel kontrollieren, etwa (1+2z)u^(−2)=1, (1+z)u^(−1)=(u+u^(−1))/2. Die Suche ist eine lineare Identität in den 15 symmetrischen Produkten der fünf Zustandsvariablen und den z-Graden 0,1. Gefundene positive Darstellungen wurden als rationale Identitäten verifiziert.

Aus 37 Formen waren im ersten Suchdurchgang nur die normierte T-Sternmarginale und die Zielgröße p u^(5−N) darstellbar. Nach Entfernen der nicht abgeschlossenen Formen blieb im zweiten Durchgang für keine dieser beiden eine Darstellung. Das ist ein negativer **Suchbefund**, kein Satz über die Nichtexistenz einer Verzweigungskugel. (Das LP benutzt Gleitkommazahlen nur zur Zertifikatssuche; keine Infeasibilitätsmeldung dient als mathematischer Ausschluss.)

Eine Variante, statt linearer Ungleichungen endlich viele tatsächliche Randzustände als Kegelgeneratoren zu nehmen und fehlende Produkte hinzuzufügen, führte ebenfalls nicht zu einem stabilen kleinen System. Der Kegel wurde laufend größer und blieb nach dem begrenzten Suchlauf nicht abgeschlossen.

**Hängestelle:** Eine Abschätzung, die bloß zwei nacheinander verknüpfte Ereignisse längs eines Weges kontrolliert, kann nicht unmittelbar an (2) angelegt werden. An der freien Verzweigung treffen zwei gestörte Eingänge zusammen; insbesondere A·b in p' ist ein Produkt zweier unterschiedlicher Fehlertypen. Die fehlenden Formen müssen ohne zusätzliche freie Ecken den gesamten induktiven Kegel tragen. Kein entsprechendes Kegelzertifikat gefunden.

### Kandidat 3: direktes Koeffizientenverhältnis statt unendlicher Reihen

Schreibe p_j=[z^j]p. Eine zunächst naheliegende Differentialschranke wäre

    j p_j ≥ (N−2j+2−C)p_{j−1}                     (4)

mit C≤5, da sie im Zielbereich j≤(N−3)/3 die benötigte Monotonie liefert. Als **globale** Schranke für alle j ist (4) bereits ohne einen einzigen Umbau falsch. Bei N=60, j=26, reinem X_60 ist der erforderliche C=98/17>5. Dieser Index liegt außerhalb des Fischer-Bereichs; kein Gegenbeleg gegen eine dort begrenzte Differentialschranke.

Der günstigere, rein diskrete Kandidat ist folgender:

    p_j · X_{N−2,j−1} ≥ p_{j−1} · X_{N−2,j}.      (5)

Das ist eine relative/quotientielle Monotonie gegenüber dem Parsimoniepolynom eines Baums mit zwei Blättern weniger. Indizes, an denen X_{N−2,j−1}=0, sind irrelevant (wenn der folgende Koeffizient ebenfalls 0 ist, ist die Ungleichung leer).

Für j≤(N−3)/3 ist X_{N−2,j}/X_{N−2,j−1}>1. Daher folgt aus (5) p_j≥p_{j−1}, für den ersten unveränderten Außenteil sogar strikt. Somit würde (5) für alle Außenteile die gesuchte Aussage unmittelbar erledigen, auch ohne die Transformation (3). Das wäre ein **fester** Preis von zwei Blättern für die gesamte Störung, nicht von zwei pro Dreier.

Mit nur einem Blatt weniger ist die entsprechende Behauptung falsch: Bei U=(s,(s,s)), N=9, ist p=(1,13,43,45,8). Für j=2 ergibt sich 43·12=516 < 13·40=520 beim Vergleich X_8. Der Zweiblattverlust in (5) ist also in dieser Art globalen Vergleichs nicht durch eins ersetzbar.

**Gerechnet:** (5) hält in allen 2055 Typbäumen bis sechs Endblöcke, 240 gemischten Formen mit 10–33 Originalblättern und zwölf dicht gepackten großen Formen mit 30,100,200,300 Dreiern, jeweils über alle Koeffizienten, nicht nur den Fischer-Bereich. Kein Zeuge gegen (5) gefunden.

**Vermutet:** (5) oder die schwächere Monotonie p_j≥p_{j−1} für j≤(N−3)/3 könnte der passende Störterm sein. Dass (5) für die beiden Kinder gilt, genügt allein nicht als gefundener Induktionsbeweis: In (2) treten die Off-Diagonalpolynome ohne dieselbe Vergleichsform auf; z.B. kann q nur einen einzigen positiven Koeffizienten besitzen, während der zugehörige Baum beliebig viele unveränderte Endblöcke hat. Die Verhältniskontrolle für p kann nicht ohne neue gekoppelte Aussagen über q,a,b,c auf alle Summanden ausgedehnt werden.

## 5. Kleinste offene Aussage / Ende

Für die gesamte gewünschte Klasse genügt die folgende Aussage über **einen** gewurzelten Außenteilbaum (keine Aussage über die gemeinsame T/S-Scoreverteilung notwendig):

> Für jedes N und jeden über (2) aus l,t,s erzeugten Zustand gilt [z^j](1−z)p≥0 für 0≤j≤⌊N/3⌋−1.

Der erste, unveränderte Teleskopsummand liefert dann die strikte Positivität. Die stärkere Vergleichsaussage (5) ist ein konkreter, falsifizierbarer Vorschlag für einen Induktionsinvariant. Der Beweis über eine Verzweigung ist nach den drei Kandidaten nicht erbracht. Die Rechnungen bis n=900 stützen sie, ersetzen ihn aber nicht. Keine vierte Methode in diesem Pilot.

## Anhang: Reproduktion

Beigelegter Prüfer: reines Python 3 für alle mathematischen Zählungen. `pilot.py` führt die großen dichten Randtests aus; `verify.py` vergleicht unabhängig die vollständige Färbungsenumeration mit der Transferrechnung und (1); `check.py` prüft die exakten Gegenbeispiele und die beiden noch vermuteten Ungleichungen. `lp.py` ist die optionale Suchrechnung für Kandidat 2 (NumPy, SciPy, SymPy), getrennt von den exakten Zählungen. `run.sh` führt die drei exakten Teile aus und vergleicht ihre Ausgaben mit der beigelegten Referenz. Die optionale LP-Suche liefert keinen Unmöglichkeitsnachweis. Das Repository wurde nicht geändert.
