# Urteil: hält

**Der vorgelegte globale Beweis für $3n\ge25k+1$, $k\ge1$, auf unterschiedlichen ungewurzelten binären phylogenetischen Bäumen mit derselben beschrifteten Blattmenge trägt.** Ich habe keinen echten Fehler gefunden. Auch die Sonderfälle $k=1$, $k=2,\ n\ge9$ und $k=3,\ n\ge21$ sind durch die Argumente gedeckt. Der Lean-Teil hat allerdings eine ausdrücklich bedingte Reichweite: Er formalisiert die Folgerungen aus abstrakten Score- und Zähldaten; die Konstruktion dieser Daten für wirkliche Bäume steht in der Prosa.

| Prüfpunkt | Urteil | Belegart |
|---|---|---|
| Score-Verteilung und fehlender Split | hält | Herleitung geprüft |
| Lemma 1, Blattflips und alle drei Inzidenzgleichungen | hält | Herleitung geprüft |
| Sonderfall Score zwei, einschließlich strikter Ungleichung | hält | Herleitung geprüft |
| Verlustbilanz und Rekursion für $P_j$ | hält | Herleitung geprüft |
| Induktion $3n\ge25k+1$, Sonderfall Score drei und Folgerungen | hält | Herleitung geprüft |
| Lean: Bedeutung der Hypothesen | bedingt, keine vollständige Baumformalisierung | Quelltext gelesen, kein neuer Lean-Lauf |
| Eigener endlicher Test | siehe Abschnitt 4 | nachgerechnet |

**Quelle:** [paper.tex](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/docs/paper.tex), Commit `a657f5fb2612fcbbbffa93258edf7d03aa18b4d6`, Blob `886ed7b2968df65cdde223199f87f899fc2ae499`. Zeilenangaben beziehen sich auf die TeX-Datei, nicht auf GitHubs HTML. Weitere Quellen sind ausschließlich Lean-Dateien desselben Pakets und Commits. Gegenlese, keine Erweiterung des Satzes und keine Änderung am Repository.

## 1. Der Baumteil: Lemma 1 und seine Eingänge

### 1.1 Score-Verteilung (§1, Z. 34–40)

**Hält.** Die Fitch-Menge an der Wurzel einer Komponente ist genau die Menge der Wurzelfarben, die den unbeschränkten minimalen Score realisieren. Mit fest vorgegebener Farbe auf der anderen Seite der Anschlusskante ist der Mehrpreis null, falls diese Farbe in der Fitch-Menge liegt, und sonst genau eins. Für die untere Schranke null bzw. eins genügt die Ganzzahligkeit des Scores, für die obere eine optimale Komponentenfärbung mit gegebenenfalls einem Wechsel auf der Anschlusskante. Dieses Argument begründet zugleich induktiv die Fitch-Regel beim Zusammensetzen zweier Komponenten.

Für die Zählpolynome $X$ (eine fest gewählte Singleton-Farbe) und $Y$ (zweideutig) prüft man beim Verbinden:

- Singleton gleichen Typs: $X_1X_2$ je festem Farbtyp.
- Singleton und Stern: $X_1Y_2+Y_1X_2$ je Farbtyp.
- Beide Sterne sowie gegenüberliegende Singletons: $Y_1Y_2+2zX_1X_2$ als Sternbeitrag.

Damit ist das Paar die Darstellung eines Elements der assoziativen Algebra $\mathbb Z[z,w]/(w^2-w-2z)$, ein Blatt ist $w$ und jeder gewurzelte binäre Baum auf $n$ Blättern liefert $w^n$. Das künstliche Wurzeln durch Unterteilung einer Kante ändert das Minimum nicht. Der Gesamtzählwert $2X+Y$ ist also für alle Bäume derselben Blattzahl gleich, **koeffizientenweise**, nicht nur bei einer Auswertung. Dies legitimiert die Gleichheit der Shortfall-Summen für jede Schwelle.

Ein Score-1-Charakter beschreibt einen Kantensplit. Verschiedene binäre beschriftete Bäume haben unterschiedliche Splitmengen; die Anzahl ihrer Kanten ist identisch. Jede fehlende Splitfärbung ist in beiden Farbklassen mindestens zweielementig, denn alle trivialen Splits sind gemeinsam. Somit ist $M$ nichtleer. Dies bedarf keiner Annahme über NNI-Nachbarschaft.

### 1.2 Einzelblatt-Umfärbung (§2, Z. 44–54)

**Hält.** Zwei Blattfärbungen, die sich nur an Blatt $i$ unterscheiden, haben minimale Scores, deren Differenz in $\{-1,0,1\}$ liegt: durch Umdrehen des Blatts in einer optimalen Erweiterung ändert sich genau eine Kante, und dasselbe Argument in Gegenrichtung gibt die zweite Schranke.

Schneidet man die Blattkante, so haben die verbleibende Komponente einen minimalen Score $v_0$ und eine optimale Wurzelfarbmenge $F$. Bei Blattfarbe $a$ lautet der gesamte Score $v_0+\mathbf1_{a\notin F}$. Daher gilt bei Wechsel zu $b\ne a$ exakt:

| Fitch-Nachricht von der Gegenseite | Score-Änderung |
|---|---:|
| $\{a\}$ | +1 |
| $\{b\}$ | −1 |
| $\{a,b\}$ | 0 |

Das benutzt nicht die unzulässige Annahme, dass eine beliebig gewählte optimale globale Färbung unter dem Flip optimal bleibt. Gezählt wird über das tatsächliche Minimum der getrennten Komponente.

### 1.3 Die Inzidenzen (§2, Z. 55–64)

**Hält.** An einem inneren Knoten sei die eingehende Dreifachnachricht $aaa$, $aab$, $aa*$, $a**$, $01*$ oder $***$, jeweils bis auf Vertauschung. Zur Kontrolle der gezählten Richtungen verwende ich „eingehend $x$, ausgehend $y$“ auf derselben Kante. Die ausgehende Nachricht wird aus den anderen beiden eingehenden berechnet.

Bei festem $a$ sind die Beiträge an inneren Knoten:

| Typ | eingehend $a$, ausgehend $*$ | eingehend $*$, ausgehend $a$ |
|---|---:|---:|
| $aa*$ ($B_a$) | 0 | 1 |
| $aab$ ($C_a$) | 2 | 0 |
| $a**$ ($E_a$) | 1 | 2 |
| übrige Typen | 0 | 0 |

Bei inneren Kanten gleicht sich die Zahl der einen Orientierung mit der umgekehrten am jeweils anderen Ende aus. Eine neutrale Blattkante mit Blattfarbe $a$ trägt am inneren Endpunkt zur ersten Spalte bei. Folglich

$$z_a+B_a+2E_a=2C_a+E_a.$$

Für eingehend $b$, ausgehend $a$ zählen genau die Typen $aab$ und $01*$ jeweils einmal. Jede innere opponierte Kante trägt genau einmal zu dieser gerichteten Zählung bei; am Rand kommen die $d_b$ abnehmenden Blätter der Farbe $b$ hinzu. Das ergibt $C_a+D=h+d_b$; bei Farbtausch $C_b+D=h+d_a$.

Auch die Wurzelbilanz stimmt. Man wurzelt auf einer Blattkante. Für jeden inneren Knoten ist die Summe aus Verschmelzungspreis seiner beiden Kinder und Oppositionsanzeige seiner Elternkante gleich eins für $aab$ (beide Farbvarianten) und $01*$, null sonst. Das ist unabhängig davon, welche seiner drei Inzidenzen Elternkante ist: bei $aab$ fällt der Preis entweder an der Kinderfusion oder der Elternkante an; bei $01*$ ebenfalls. Die Anzahl gewurzelter Verschmelzungen, einschließlich der abschließenden Fusion am künstlichen Wurzelpunkt, ist der Score $v$; die Elternoppositionen zählen zusätzlich genau $h$ innere opponierte Kanten. Die Opposition der gewählten Blattkante wird durch die abschließende Wurzelfusion bereits berücksichtigt und darf nicht doppelt gezählt werden. Daher $v+h=C_0+C_1+D$.

Subtraktion liefert

$$C_a=v-d_a,\qquad 2v-z_a-2d_a=B_a+E_a\ge0.$$

Die Richtungen und die Blatt-Randterme sind also korrekt. Insbesondere trifft die Schranke nicht nur eine bestimmte Wurzelung oder einen speziellen Baumtyp.

### 1.4 Striktheit und Gleichheitsrand (§2, Z. 65)

**Hält.** Eine steigende a-Blattkante trägt in beiden Richtungen die Farbe $a$. An einem inneren Endpunkt einer solchen Kante sind die eingehenden Nachrichten entweder $aaa$ oder $aa*$, weil nur diese Fälle die lokale Voraussetzung erfüllen. Bei $aaa$ setzt sich die beidseitige a-Komponente über alle drei Kanten fort. Wäre kein $aa*$ erreichbar, wäre die maximale zusammenhängende beidseitige a-Komponente abgeschlossen unter allen Nachbarkanten an inneren Knoten und enthielte aufgrund der Zusammenhangseigenschaft des Baums alle Blätter. Alle Blätter hätten Farbe $a$, im Widerspruch zu $v>0$. Also ist $B_a>0$, wenn $u_a>0$. Die Behauptung ist damit nicht bloß eine plausibel erscheinende lokale Tabellenbeobachtung; der globale Rand folgt aus Zusammenhang und Nichtkonstanz.

Summiert man beide Farben, erhält man $z+2d\le4v$, somit $d\le2v$ und $u-d=n-z-2d\ge n-4v$. Bei $n>4v$ gibt es wenigstens ein steigendes Blatt, sodass die Summe strikt ist. Im Fall $v=2,n\ge9,u\le2$ folgt aus der ganzzahligen strikten Schranke $u\ge n-8+d+1$ exakt $n=9,d=0,u=2$. Die Summe der beiden Farbdefizite ist dann eins. Eine Farbe hat Defizit null, keine steigenden und keine sinkenden Blätter und genau vier neutrale Blätter; die andere Farbe hat folglich fünf. Alle Sonderbedingungen des Lemmas stimmen. Für konstante Charaktere erhöht jeder Flip den Score auf eins.

## 2. Die Summation über Blattflips

### 2.1 Score zwei (§3, Z. 70–88)

**Hält.** Setze $P_j=\sum_{t=j}(s-t)_+$. Die Verteilungsgleichheit bei Schwelle zwei begrenzt die Gegner mit $t=2,s=1$ durch $|M|$; tatsächlich genügt hier die Gleichheit der Anzahl der Score-1-Charaktere und dass Score null auf beiden Bäumen genau die Konstanten sind. Der Nachweis $P_2>|M|$ reicht somit aus.

Ein Charakter $y$ mit $t(y)=2$ hat höchstens zwei Nachbarn aus $M$: Hätten zwei verschiedene Flipblätter im Ausgangscharakter dieselbe Farbe, würden die beiden nach dem Flip erhaltenen nichttrivialen $T$-Splits alle vier Schnittzellen besitzen. Die zwei Flipblätter realisieren die beiden ungleichen Zellen, und die gleichen Zellen sind nichtleer, weil beide Splits nichttrivial sind. Das widerspricht der Kompatibilität der Kantensplits eines Baums. Zwei zulässige verschiedene Richtungen brauchen daher verschiedene Ausgangsfarben und geben Farbgewichte mit Abstand 2. Unter der Zusatzbedingung, dass alle markierten Charaktere bei neun Blättern Gewichte vier oder fünf haben, kann es nur einen solchen Nachbarn geben.

Kontrolle der dreiteiligen Ladung aus Z. 75–78:

- Bei $s(x)=2$ hebt der Bonus die negativen $s$-Schritte auf und der zweite Ladungsterm ist null. Die Summe ist die Anzahl $u$ der steigenden $s$-Flips. Nach Lemma 1 ist sie mindestens zwei, mit Gleichheit nur bei neun Blättern und den Gewichten vier/fünf.
- Bei $s(x)\ge3$ gibt es wenigstens $n-3\ge6$ steigende $t$-Flips: hier ist $t=1$ und die strikte Drift liefert $u_t-d_t\ge n-3$. Die Summe ist daher mindestens $n-4s+6(s-2)=n+2s-12\ge3$.
- Ein markierter Ausgangspunkt kann nicht durch einen Einzelflip konstant werden. Gleichschicht-Flips lassen sich durch Differenzen von $(s-2)_+$ begrenzen, **einschließlich der Rückrichtung von unmarkierten Punkten**. Bei $s(x)=2,s(y)<2$ kompensiert der Bonus exakt die Abnahme. Für einen unmarkierten Ausgangspunkt in der Schicht ist das Potential null; die Differenz ist also nichtnegativ. Die Potentialdifferenzen heben sich in der vollständigen gerichteten Summe auf.
- In der Zielschicht $t(y)=2$ beträgt die Ladung höchstens $(s(y)-2)_+$, selbst wenn der Bonus aktiv ist. Der Zielpunkt bekommt Beiträge von höchstens zwei markierten Nachbarn; im balancierten Fall höchstens einem.

Somit $2|M|\le\text{Ladung}\le2P_2$. Wäre $P_2\le |M|$, müssten alle markierten Punkte den minimalen Ausgangsbetrag zwei haben, also alle balanciert sein. Dann liefert die verschärfte Zielmultiplizität $2|M|\le P_2\le |M|$, unmöglich. Die Striktheit ist nicht aus einer schwachen Ungleichung erschlichen.

### 2.2 Verlustbilanz (§4, Z. 91–95)

**Hält.** Definiere $Q_k(x)=(k-t(x))_+-(k-s(x))_+$. Dessen Gesamtsumme ist null. Auf $t<k$ hat $Q_k(x)$ als obere Schranke $(s-t)_+$, auch wenn $Q_k$ selbst negativ ist. Auf $t\ge k$ ist $Q_k$ nichtpositiv; die Abzüge auf $t=k$ können daher insgesamt nicht mehr als die positiven Beiträge früherer Schichten betragen. Genau diese Abzüge sind der negative Anteil im Scoreabstand $G_k$. Somit gilt $G_k\ge P_k-\sum_{j<k}P_j$ ohne Zusatzannahme über das Verhältnis der beiden Bäume.

### 2.3 Rekursion (Lemma 2, Z. 97–119)

**Hält.** Für einen Ausgangspunkt mit $t=j,s=j+g,g\ge1$ berechne ich die Ladung wie im Manuskript. Der Faktor $g-1$ ist nichtnegativ; die Anzahl steigender $t$-Flips ist mindestens $n-4j$ (auch wenn diese untere Schranke negativ ist). Die ausgehende Summe ist daher mindestens

$$ n-4(j+g)+(g-1)(n-4j)=(n-4j-4)g.$$

Die drei Zieltypen sind vollständig, da ein Einzelflip $t$ höchstens um eins ändert:

1. $t(y)=j$: Ladung höchstens der Potentialdifferenz von $(s-j)_+$. Der Quellpunkt kann auch unmarkiert sein; dort ist das Potential null. Summation über die Flip-Involution ergibt keinen positiven Nettoanteil.
2. $t(y)=j+1$: Ladung höchstens $(s(y)-(j+1))_+$. Jede eintreffende Kante entspricht einer sinkenden $t$-Rückrichtung. Deren Anzahl ist nach Lemma 1 maximal $2(j+1)$. Gesamter Beitrag höchstens $2(j+1)P_{j+1}$.
3. $t(y)=j-1$: Eine positive Ladung ist genau eine Einheit und verlangt $s(y)=s(x)+1$; damit ist der Zielüberschuss $r=s(y)-(j-1)=g+2\ge3$. Es handelt sich rückwärts um sinkende $s$-Flips, also gibt es höchstens $2s(y)=2(j-1+r)$ davon. Die behauptete Abschätzung gegen $2(j+2)r/3$ ist äquivalent zu $(j-1)(r-3)\ge0$ und gilt für jedes $j\ge1$. Gesamtbeitrag höchstens $2(j+2)P_{j-1}/3$.

Durch Summation und Multiplikation mit 3 folgt genau

$$3(n-4j-4)P_j\le6(j+1)P_{j+1}+2(j+2)P_{j-1}.$$

Insbesondere werden keine Zielcharaktere fälschlich als nur einmal erreichbar behandelt. Die beiden Multiplikativitätsfaktoren stammen aus unterschiedlichen, jeweils korrekt gerichteten Flipbudgets. Die Auslöschung in der mittleren Schicht braucht die Summe über sämtliche gerichteten Kanten, nicht bloß über positive Ausgangscharaktere.

### 2.4 Schlussinduktion (Z. 121–130)

**Hält.** Die Basis ist $P_0=0,P_1>0$. Induktiv aus $P_j\ge2P_{j-1}$ erhält man

$$6(j+1)P_{j+1}\ge[3n-13j-14]P_j.$$

Für $j<k$ folgt aus $3n\ge25k+1$ die Schranke $3n\ge25j+26$ und damit $3n-13j-14\ge12(j+1)$. Also $P_{j+1}\ge2P_j$; Positivität und die strikte Summe über frühere Schichten propagieren aus der Basis. Die Verlustbilanz liefert $G_k>0$.

Für $k=3,n\ge21$ ergeben die Schritte bei $j=1,2$ die konkreten Ungleichungen $4P_2\ge13P_1>0$ und $18P_3\ge27P_2-8P_1>18(P_1+P_2)$, da $9P_2-26P_1\ge(117/4-26)P_1>0$. Auch die Folgerungen für die quadratische Fischer-Schwelle und $n\ge20k$ stimmen: bei $k=2,3$ erzwingt die jeweilige Schwelle mindestens 11 bzw. 22 Blätter; für $k\ge4$ ergibt der Vergleich der Radikanden die Untergrenze $n\ge12k-14$, und $3(12k-14)\ge25k+1$ ist bereits bei $k=4$ erfüllt. Score null kann keine Bäume unterscheiden, ist nicht Teil der Behauptung.

## 3. Was Lean voraussetzt und was es tatsächlich formuliert

[Model.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/GlobalFlips/Model.lean) (Blob `254a4219a5d0a8e774fe1e9060d983f638039a44`) definiert keine konkreten phylogenetischen Bäume. Die Typen $X$ und die Scorefunktionen sind abstrakt. $F_i$ ist eine Permutation der Charaktermenge, $w$ ein ganzzahliges Farbgewicht.

| Eingang | Vorausgesetzt (nicht als allgemeine Baumaussage bewiesen) |
|---|---|
| `Side.total`, `.stars`, `.boundary` | Aufteilung der Farbklasse in steigende, fallende, neutrale Blätter; die Stern-Inzidenzgleichung; bei steigenden Blättern positiver Randterm $b+e$. |
| `Counts.size`, `.colour`, `.plus`, `.minus` | Anbindung der beiden Farbklassen an Blattzahl, Farbgewicht und tatsächliche Flip-Anzahlen. |
| `Counts.first`, `.second`, `.root` | Beide gerichteten Oppositionsbilanzen und die globale Wurzelbilanz. |
| `TreeData.pos`, `.lip` | Nichtnegative Scores und Änderung um höchstens eins. |
| `TreeData.counts` | Für jeden Charakter positiven Scores existieren solche Zähldaten mit allen obigen Eigenschaften. Das ist **die entscheidende Schnittstelle** zur Baumkombinatorik. |
| `TreeData.constant` | Jede Blattoperation auf einem Score-0-Charakter erhöht den Score um genau eins. |
| `Input.inv` | Jede Flip-Permutation ist involutiv. |
| `Input.left`, `.right` | Die beiden `TreeData`-Pakete für $t$ und $s$. |
| `Input.base` | Score null auf $T$ impliziert Score null auf $S$. |
| `Input.split` | Ein Score-1-Charakter auf $T$ hat Score mindestens zwei auf $S$. |
| `Input.equal` | Identische Shortfall-Summen bei allen ganzzahligen Schwellen. |
| `Input.separation` | Verschiedene Fliprichtungen von Score zwei zu markierten Score-1-Charakteren erzeugen Gewichte mit Abstand zwei. |

Die feinere letzte Bedingung lässt sich in `Local.lean`, Satz `fromSplits`, aus einer abstrakten binären Blattfärbung mit wirklichen Einzelblattflips, Kompatibilität der Score-1-Splits und Nichttrivialität der markierten Splits ableiten. Diese Identifikation der Baum-Splits wird also ihrerseits als Eingabe benötigt.

[Defs.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/GlobalFlips/Defs.lean) fasst für die allgemeine Schranke die gröberen Axiome `Profile` und `Pair` zusammen: Positivität, Lipschitz, Kappe $d\le2v$, Driftschranke, Involution, Basis, fehlender Split, Shortfall-Gleichheit. Die Striktheit nach Farbklasse und `separation` werden für den allgemeinen linearen Bereich nicht benötigt. [Drift.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/GlobalFlips/Drift.lean) führt `TreeData` auf diese Profile zurück. `Local.lean` kontrolliert die endliche Fitch-Tabelle und die Assoziativität des Multiplikationsgesetzes an einem ganzzahligen Parameter; daraus konstruiert der Code jedoch nicht die Score-Zählpolynome aller Bäume.

[Flow.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/GlobalFlips/Flow.lean), `Sum.lean` und [Margin.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/GlobalFlips/Margin.lean) formulieren die Ladungsabschätzungen, Transportsummation, Rekursion und Induktion. `globalBound` hat als Hypothese ausdrücklich `H : Pair F t s`, $k\ge1$ und $25k+1\le3n$. [Solution.lean](https://github.com/vltanh/phylogenetics-open-questions/blob/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/fischer2025-correctness.2-global-flips/lean/palomar/GlobalFlips/Solution.lean) leitet die Challenge-Deklarationen an diese Bibliotheksresultate weiter. `Challenge.lean` enthält die vorgesehenen offenen Beweisplätze; diese sind von der Lösungsdatei zu unterscheiden.

**Bewertung:** kein versteckter Zirkel. Die graphischen Hypothesen sind aber für eine echte End-to-End-Lean-Formalisierung noch als Sätze zu beweisen. In diesem Auftrag habe ich genau diese Prosabrücke in §§1–2 kontrolliert. Ich habe keinen Lean-Kernel neu laufen lassen und behaupte deshalb keinen eigenen erfolgreichen Build. Der korrekte Befund lautet: mathematischer Beweis trägt nach dieser Gegenlese; Lean formalisiert die Folgerungen aus den genannten Eingängen.

## 4. Eigener endlicher Test

Unabhängiger Node.js-Code im Anhang. Er verwendet **keine Fitch-Bitset-Regel des fremden Prüfers**, sondern die Min-Kosten-Dynamik mit explizit fixierter innerer Farbe null bzw. eins. Die Baumaufzählung beginnt mit drei Blättern, unterteilt jede mögliche Kante und fügt das nächste beschriftete Blatt an. Sie ist vollständig und ohne Duplikate: Entfernen des zuletzt hinzugefügten Blatts und Unterdrücken des entstandenen Knotens vom Grad zwei bestimmt eindeutig den Vorgänger und die Einfügekante. Für jeden unbeschrifteten Typ wird ein Generator gewählt (kanonische verschachtelte Kodierung, Minimum über alle Blattwurzeln); durch die gemeinsame Umbenennung der Blätter genügt es, diesen gegen alle beschrifteten Konkurrenten zu prüfen. Gezählt werden beide Komplementcharaktere; ein Scoreabstand 2 entspricht 1 bei Auswahl genau eines Komplementvertreters.

Geprüft werden für jeden getesteten Baum alle Charaktere, alle Flips in beiden Farben, Lemma 1 einschließlich seiner strikten Schranke und des Gleichheitsrandes, die gesamte Score-Verteilung, alle $P_j$- und $G_j$-Ungleichungen, der allgemeine Schluss in seinem gültigen Bereich sowie der Score-2-Sonderfall. Für 17 Blätter werden zusätzlich vier deterministisch erzeugte Bäume in sämtlichen zwölf gerichteten unterschiedlichen Paaren mit allen $2^{17}$ Charakteren verglichen; damit wird insbesondere der allgemeine Bereich tatsächlich auch für $k=2$ erreicht. Die kleinen vollständigen Aufzählungen prüfen dagegen primär Lemma 1, die Rekursion unabhängig von der Größenschwelle und den Sonderfall Score zwei. Sie ersetzen nicht den Beweis für beliebig große Bäume.

### 4.1 Ergebnis des tatsächlich ausgeführten Laufs

| n | beschriftete Bäume | Generatortypen | verschiedene gerichtete Vergleichspaare | Rekursionen geprüft | kleinster Abstand $G_2$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 1 | 2 | 4 | −2 |
| 5 | 15 | 1 | 14 | 28 | −4 |
| 6 | 105 | 2 | 208 | 624 | −4 |
| 7 | 945 | 2 | 1.888 | 5.664 | −2 |
| 8 | 10.395 | 4 | 41.576 | 166.304 | −2 |
| 9 | 135.135 | 6 | 810.804 | 3.243.216 | +2 |
| 17 (Stichprobe) | 4 | 4 getestete Generatoren | 12 | 96 | +1.054 |

**854.504 Baumvergleichspaare, 3.415.936 Rekursionsprüfungen, kein Widerspruch.** Der negative gap bei acht Blättern ist eine Kontrolle außerhalb der positiven Score-2-Schwelle, kein Gegenbeispiel zur Behauptung des Papers; die Werte −2 bei acht und +2 bei neun entsprechen genau −1 und +1 unter der Komplement-Normierung des Originalberichts. Der geringste Rekursions-Sicherheitsabstand für $j=1$ bei acht Blättern ist 0: dort trifft die Ungleichung tatsächlich Gleichheit. Vollständiger Lauf: 27,520 s, Exitcode 0.

### 4.2 Reproduzierbares Programm

Den folgenden Code als `check.js` speichern und mit `node check.js` ausführen. Er benötigt keine weiteren Dateien.

```js
// Standalone Node.js; generated independently of the reviewed repository.
function* trees(n, m=n) {
  if(m===3){yield [[0,n],[1,n],[2,n]];return}
  for(const old of trees(n,m-1)){
    const v=n+m-3;
    for(let i=0;i<old.length;i++){
      const [a,b]=old[i];
      yield [...old.slice(0,i),...old.slice(i+1),[a,v],[b,v],[m-1,v]];
    }
  }
}
function graph(edges,n){
  const adj=Array.from({length:2*n-2},()=>[]);
  for(const [a,b] of edges){adj[a].push(b);adj[b].push(a)}
  return adj;
}
function shape(edges,n){
  const adj=graph(edges,n);
  function enc(v,p){return v<n?'L':'('+adj[v].filter(w=>w!==p).map(w=>enc(w,v)).sort().join('')+')'}
  return Array.from({length:n},(_,i)=>enc(adj[i][0],i)).sort()[0];
}
function scores(edges,n){
  const adj=graph(edges,n),order=[],children=[];
  function traverse(v,p){
    children[v]=adj[v].filter(w=>w!==p);
    for(const c of children[v])traverse(c,v);
    if(v>=n)order.push(v);
  }
  traverse(n,-1);
  const a=new Int16Array(2*n-2),b=new Int16Array(2*n-2);
  const out=new Int16Array(2**n);
  for(let x=0;x<out.length;x++){
    for(let i=0;i<n;i++){a[i]=(x>>i&1)?n+1:0;b[i]=(x>>i&1)?0:n+1}
    for(const v of order){
      let s=0,t=0;
      for(const c of children[v]){s+=Math.min(a[c],1+b[c]);t+=Math.min(1+a[c],b[c])}
      a[v]=s;b[v]=t;
    }
    out[x]=Math.min(a[n],b[n]);
  }
  return out;
}
function checkDrift(v,n){
  for(let x=0;x<v.length;x++){
    let u=[0,0],d=[0,0],z=[0,0];
    for(let i=0;i<n;i++){
      const D=v[x^(1<<i)]-v[x],c=x>>i&1;
      if(D===1)u[c]++;else if(D===-1)d[c]++;else if(D===0)z[c]++;else throw Error("lip");
    }
    if(v[x]===0){if(u[0]+u[1]!==n)throw Error("constant");continue}
    for(let c=0;c<2;c++)if(z[c]+2*d[c]+Number(u[c]>0)>2*v[x])throw Error("Lemma 1");
    if(d[0]+d[1]>2*v[x] || u[0]+u[1]-d[0]-d[1]<n-4*v[x]+Number(n>4*v[x]))throw Error("total drift");
    if(v[x]===2 && n>=9 && u[0]+u[1]<=2 && !(n===9 && [4,5].includes(u[1]+d[1]+z[1])))throw Error("balance");
  }
}
function checkPair(t,s,n,stats){
  let P=Array(n+2).fill(0),G=P.slice(),ht=P.slice(),hs=P.slice(),neq=false;
  for(let x=0;x<t.length;x++){
    const g=s[x]-t[x];P[t[x]]+=Math.max(g,0);G[t[x]]+=g;ht[t[x]]++;hs[s[x]]++;neq||=g!==0;
  }
  if(ht.some((v,i)=>v!==hs[i]))throw Error("distribution");
  if(!neq)return;
  stats.pairs++;
  let p=0;
  for(let j=0;j<=Math.floor(n/2);j++){
    if(G[j]<P[j]-p)throw Error("loss");
    if(j>=1){
      let margin=6*(j+1)*P[j+1]+2*(j+2)*P[j-1]-3*(n-4*j-4)*P[j];
      if(margin<0)throw Error("recurrence");
      stats.rec++;if(j===1)stats.minR1=Math.min(stats.minR1,margin);
      if(3*n>=25*j+1 && G[j]<=0)throw Error("global");
    }
    p+=P[j];
  }
  stats.minG2=Math.min(stats.minG2,G[2]);
  if(n>=9 && G[2]<=0)throw Error("score two");
}
function stats(){return {pairs:0,rec:0,minR1:Infinity,minG2:Infinity}}
function run(n,stride){
  const reps=new Map();
  let cnt=0;
  for(const e of trees(n)){const key=shape(e,n);if(!reps.has(key))reps.set(key,scores(e,n));cnt++}
  let idx=0,tested=0,st=stats();
  for(const e of trees(n)){
    if(idx++%stride)continue;
    const s=scores(e,n);checkDrift(s,n);tested++;
    for(const t of reps.values())checkPair(t,s,n,st);
  }
  console.log(JSON.stringify({n,allTrees:cnt,shapes:reps.size,tested,...st}));
}
for(let n=4;n<=8;n++)run(n,1);
run(9,1);
function seeded(n,seed){
  let e=[[0,n],[1,n],[2,n]],x=seed;
  for(let i=3;i<n;i++){
    x=(Math.imul(x,1664525)+1013904223)>>>0;
    const k=x%e.length,[a,b]=e[k],v=n+i-2;
    e.splice(k,1,[a,v],[b,v],[i,v]);
  }
  return e;
}
{
 const n=17,S=[1,2,3,4].map(z=>scores(seeded(n,z),n)),st=stats();
 for(const a of S){checkDrift(a,n);for(const b of S)checkPair(a,b,n,st)}
 console.log(JSON.stringify({n,trees:4,...st}));
}

```

### 4.3 Originalausgabe des eigenen Prüfers

```text
{"n":4,"allTrees":3,"shapes":1,"tested":3,"pairs":2,"rec":4,"minR1":24,"minG2":-2}
{"n":5,"allTrees":15,"shapes":1,"tested":15,"pairs":14,"rec":28,"minR1":18,"minG2":-4}
{"n":6,"allTrees":105,"shapes":2,"tested":105,"pairs":208,"rec":624,"minR1":12,"minG2":-4}
{"n":7,"allTrees":945,"shapes":2,"tested":945,"pairs":1888,"rec":5664,"minR1":6,"minG2":-2}
{"n":8,"allTrees":10395,"shapes":4,"tested":10395,"pairs":41576,"rec":166304,"minR1":0,"minG2":-2}
{"n":9,"allTrees":135135,"shapes":6,"tested":135135,"pairs":810804,"rec":3243216,"minR1":42,"minG2":2}
{"n":17,"trees":4,"pairs":12,"rec":96,"minR1":11226,"minG2":1054}

```

## Schluss

Der globale Satz ist nach dieser Gegenlese mathematisch tragfähig. Die Einschränkung liegt im Formalisierungsumfang, nicht in einem gefundenen Gegenbeispiel zur Rekursion oder im Umfärbungsschritt. Keine Weiterentwicklung, kein anderes Beweispaket geprüft.
