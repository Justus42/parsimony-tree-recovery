# Verschobene Fassung und S-freie Klasse: tragen sie einen Beweis für alle n ≥ 3k + 3?

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. **Status: behauptet, nicht geprüft.** Kein Mathematiker hat das gelesen.
**Die Vermutung ist damit für kein neues Paar (n, k) bewiesen.** Der Bericht setzt `../neuer-zugang/BERICHT.md`, Abschnitt 5 und 6, fort.

## 1. Kurzfassung

Gewählt wurde zuerst die verschobene Fassung: s(x) = l(x ⊕ v, S) mit einem festen Merkmal v. Grund: Eine zweifarbige Kirsche von T ist eine einfarbige, um ein Blatt verschoben. Die Verschiebung schien also genau die Lücke der Kirscheninduktion zu treffen.

| Aussage | Art |
|---|---|
| Kein Gegenbeispiel zur verschobenen Fassung, auch nicht im Grenzfall sehr großer Bäume | gerechnet, Stichproben |
| Ihre Symmetrie liefert keinen Beweis. Der knappste Fall ist gerade v = 0, also die Vermutung selbst. Echte Verschiebungen haben deutlich mehr Abstand | gerechnet, dazu Begründung in Abschnitt 4 |
| Exakte Rekursion an einer gemeinsamen Kirsche von T und S, für jedes v (Satz 1) | Handbeweis |
| Für S = T und v = ein ganzer Ast gilt die verschobene Fassung für alle k ≥ 1, n ≥ 3k + 3 (Satz 2) | Handbeweis |
| Für S = T und jedes andere v ist sie offen | vermutet |
| Die S-freie Klasse braucht bei n = 24, k = 7 mehr als die Verteilungen nach Weglassen **eines** Blatts | gerechnet |

**Antwort auf den Auftrag:** Über die Verschiebung geht es so nicht. Eine Kirsche, die T hat und S nicht, bleibt ungelöst (Abschnitt 4).

## 2. Bezeichnungen

t(x) = l(x,T). N_k(n) ist die Zahl der Merkmale mit k Änderungen auf n Blättern. x ⊕ v heißt: Die Blätter in v werden umgefärbt.

    D_k(T,S,v) = Σ_{t(x)=k} (l(x ⊕ v, S) − k),    Φ_v(z) = Σ_x z^{t(x)} (l(x ⊕ v, S) − t(x)) = Σ_k D_k z^k.

v = 0 ist die Vermutung. v und sein Farbtausch geben dasselbe. „v ≠ 0“ heißt hier: v ist weder leer noch ganz.
X_a(z) = Σ_j C(a−1−j, j)(2z)^j zählt die Färbungen eines gewurzelten Baums mit a Blättern, deren Fitch-Zustand an der Wurzel genau {0} ist, nach Änderungen. Es gilt X_1 = X_2 = 1, X_{a+1} = X_a + 2z·X_{a−1}, unabhängig von der Baumform (bekannt, `../grosse-k/BERICHT.md`).

## 3. Was bewiesen ist (Handbeweise, ungeprüft)

**Satz 1 (gemeinsame Kirsche).** T und S haben beide die Kirsche {i, j}. T', S' entstehen durch Weglassen von j, T'', S'' durch Weglassen von i und j. v'' ist v ohne i und j. (v'', b) ist die Verschiebung auf den n − 1 Blättern, bei der i den Wert b hat.

* Ist v_i = v_j = b, dann Φ_v(T,S) = Φ_{(v'',b)}(T',S') + 2z·Φ_{v''}(T'',S'').
* Ist v_i ≠ v_j, dann

      Φ_v(T,S) = ½·[Φ_{(v'',0)}(T',S') + Φ_{(v'',1)}(T',S')] + 2z·Φ_{v''}(T'',S'') + (1 − z)·R(z),
      R(z) = ½·Σ_y z^{l(y,T'')} (1 + [α(y) = ∗])(1 + [β(y) = ∗]).

  y läuft über die Merkmale auf den übrigen n − 2 Blättern. α(y) ist der Fitch-Zustand von T'' an der Stelle, wo die Kirsche hängt, β(y) der von S'' für y ⊕ v''. ∗ heißt: beide Farben gleich gut.

*Beweis.* Eine zweifarbige Kirsche kostet eine Änderung und lässt an ihrer Wurzel beide Farben offen, der Rest zählt also wie T''. Eine einfarbige Kirsche zählt wie ein einzelnes Blatt.
Bei v_i = v_j bleibt eine einfarbige Kirsche einfarbig und eine zweifarbige zweifarbig. Das gibt die erste Formel.
Bei v_i ≠ v_j tauschen beide Sorten. Setze l = l(y,T''), l* = l(y ⊕ v'', S''), δ = l* − l. Hat die einfarbige Kirsche Farbe c, ist t = l + [α = c̄], und nach der Verschiebung ist die Länge 1 + l*.
Eine zweifarbige hat t = l + 1, danach steht eine Farbe c da, und die Länge ist l* + [β = c̄]. Der Beitrag von y zu Φ_v, geteilt durch z^l, ist also

    Σ_c z^{[α=c̄]}(1 + δ − [α = c̄]) + z·Σ_c (δ + [β = c̄] − 1).

Der Beitrag von y zu ½·[…] ist, ebenso geteilt, Σ_c z^{[α=c̄]}(δ + ½[β ≠ ∗] − [α = c̄]), der zu 2zΦ_{v''} ist 2zδ. Es bleibt als Unterschied

    Σ_c z^{[α=c̄]}(1 − ½[β ≠ ∗]) + z([β ≠ ∗] − 2).

Für α = ∗ ist das (1 − z)(2 − [β ≠ ∗]), sonst (1 + z)(1 − ½[β ≠ ∗]) − 2z(1 − ½[β ≠ ∗]) = (1 − z)(1 − ½[β ≠ ∗]). Wegen 1 − ½[β ≠ ∗] = ½(1 + [β = ∗]) ist das (1 − z)·½(1 + [α = ∗])(1 + [β = ∗]). ∎
(Kontrolle: `recursion.py`, 300 zufällige T, S, v mit 5 bis 8 Blättern, exakt.)

**Satz 2 (ein ganzer Ast umgefärbt, S = T).** v sei die Blattmenge auf einer Seite einer Kante von T, mit a Blättern, b = n − a ≥ 1. Dann gilt für jede Form von T

    Φ_v(z) = 2(1 − z)·X_a(z)·X_b(z),

und D_k(T,T,v) > 0 für alle k ≥ 1 mit n ≥ 3k + 3.

*Beweis der Formel.* t(x) ist die Summe der Änderungen auf beiden Seiten, plus 1, wenn die Zustände an den beiden Enden der Kante feste, verschiedene Farben sind. Das Umfärben einer Seite tauscht dort {0} und {1} und ändert ihre eigene Zahl nicht. Aus „gleich“ wird „verschieden“ (+1) und umgekehrt (−1), ist ein Ende ∗, ändert sich nichts.
Es gibt je 2·X_a·X_b (nach inneren Änderungen gezählt) gleiche und verschiedene Paare, die verschiedenen haben eine Änderung mehr. Also Φ_v = 2X_aX_b − 2z·X_aX_b.

*Beweis des Vorzeichens.* Mit c_k = [z^k] X_aX_b ist D_k = 2(c_k − c_{k−1}). Zu zeigen ist c_k > c_{k−1}. X_a hat nur reelle negative Nullstellen: X_a(z) = Π_{1≤j<a/2}(1 + 8z·cos²(πj/a)). Also ist c_k bis auf einen Faktor die Verteilung einer Summe unabhängiger Ja-nein-Größen.
Nach dem Satz von Darroch (Fassung in Tang, Tang, arXiv:1908.10024) gilt für ihren Mittelwert μ: Ist μ ≥ k (k ganz), dann liegen alle Gipfel bei mindestens k, also c_{k−1} < c_k. Aus der geschlossenen Form von X_a folgt

    X_a'(1)/X_a(1) = a/3 − 4/9 − ε_a,   ε_a = (a/3)·(−1)^a/(2^a − (−1)^a),

also μ = n/3 − 8/9 − ε_a − ε_b. Wegen k ≤ n/3 − 1 genügt ε_a + ε_b ≤ 1/9.
Es ist ε_1 = ε_3 = −1/9, ε_a < 0 für ungerade a, ε_2 = 2/9, ε_4 = 4/45, ε_6 = 2/63, und für gerade a ≥ 8 ist ε_a ≤ 8/765. Das genügt für alle a, b ≠ 2 außer (4,4) und (4,6). Dort ist μ = 1,6 bei k ≤ 1 und μ > 2,3 bei k ≤ 2, also auch μ ≥ k.
Sei a = 2, m = n − 2 = b ≥ 3k + 1. Dann ist c_k/c_{k−1} = 2(m−2k+1)(m−2k)/(k(m−k)). Größer als 1 heißt h(m) = 2m² − (9k−2)m + 9k² − 4k > 0. Es ist h(3k+1) = 5k + 4 > 0, und h wächst für m ≥ 3k + 1. ∎
(Kontrolle: Formel für alle Baumformen mit 6 bis 13 Blättern, alle Äste und alle k exakt bestätigt, `ergebnisse/s_gleich_t.txt`. Den Wortlaut von Darrochs Satz kenne ich nur aus einer Suchzusammenfassung der genannten Übersicht, ein Prüfer sollte ihn nachlesen.)

*Bemerkung.* Für ein Blatt gibt das D_k = 2N_k(n−1) − N_k(n), für eine Kirsche D_k = 2N_k(n−2) − N_k(n−1).

**Offen: S = T und beliebiges v ≠ 0.** Für alle Formen mit 6 bis 13 Blättern, alle v und alle k mit n ≥ 3k + 2 ist der kleinste Wert der einer umgefärbten Kirsche, c(n,k) = 2N_k(n−2) − N_k(n−1) (exakt gezählt).
Satz 1 vererbt diese Schranke, solange i, j gleich verschoben sind, denn c(n,k) = c(n−1,k) + 2c(n−2,k−1). Er vererbt sie aber nicht bis zum Rand n = 3k + 2, weil T' dann auf n = 3k + 1 liegt, und dort ist sie falsch (n = 7, k = 2). Diese Randlinie fehlt.

## 4. Warum die Symmetrie der Verschiebung nicht hilft

1. **v = 0 ist der knappste Fall.** Für große k entscheidet, ob e = Q'(1)/Q(1) − (n−5)/3 über 0 liegt, mit Q = Φ_v/(1 − z) (für v = 0 ist das die „Ungleichung ohne k“ aus `../ohne-glattheit/BEWEIS.md`).
   Gerechnet wurde e für T und S aus denselben 4, 5 oder 6 Teilen (Blatt, Kirsche, sehr großer Ast) mit vielen Mustern v. Ohne Verschiebung ist das Minimum 2/9, beim bekannten knappsten Nachbarbaum. Mit echter Verschiebung lag es nie unter 0,387.
   Für S = T fand eine Suche bis n = 60 (Muster bis n = 240) nichts unter etwa 0,38.
   Die verschobene Fassung ist also nicht schärfer als die Vermutung, sondern enthält sie als schwersten Fall. Wer über v mittelt, mittelt über leichtere Fälle.
2. **Man kann auch nicht zeigen, dass v = 0 je Paar das Minimum ist.** Das ist falsch: Bei zufälligen Paaren gibt es oft ein v mit kleinerem Wert als bei v = 0 (n = 9: etwa 9 % der gezogenen Paare). Diese Werte blieben positiv, das kleinste mit v ≠ 0 war 20, 36, 110, 660 bei (9,2), (10,2), (12,3), (15,4) gegen 2, 6, 8, 40 bei v = 0.
3. **Auch die Fourier-Zerlegung hilft nicht.** Dafür müssten die Beiträge aller Frequenzen dasselbe Vorzeichen haben. Schon für S = T haben sie das nicht (n = 9, k = 2: je nach Form 41 bis 112 von 255 mit falschem Vorzeichen, `ergebnisse/fourier.txt`).
4. **Die Lücke der Kirscheninduktion bleibt.** Satz 1 braucht die Kirsche in beiden Bäumen. Hat S sie nicht, wird aus l(x,S) bei gleich gefärbten i, j eine Funktion auf n − 1 Blättern, die zu keinem Baum gehört. Sie entsteht durch eine lineare Umrechnung der Merkmale, und für solche gilt die Aussage nicht (`../versuche/neuer-zugang.md`, Zeile 1).
   Außerdem liegt T' am Rand bei n − 1 = 3k + 2, wo die Vermutung falsch sein kann.

## 5. S-freie Klasse bei n = 24, k = 7

Kleinster Überschuss, wenn man über S nur die genannten Eigenschaften benutzt. T besteht aus lauter Kirschen (`sfree_orbits.py`, (c), (d), (d2) wie in `../neuer-zugang/BERICHT.md`, ohne (m)).

| T | (c) | dazu (d), ein Blatt weglassen | dazu (d2), zwei Blätter weglassen |
|---|---|---|---|
| n = 12, k = 3, drei Viererblöcke | −1,35 | −0,10 | 0,00 |
| n = 18, k = 5, `bal18` | −80,1 (früherer Bericht) | −6,06 | **+0,0026** |
| n = 24, k = 7, drei Achterblöcke | −8082 | −483 | kein Ergebnis (nach 27 Minuten abgebrochen) |

Die Werte für n = 18 stimmen mit dem früheren, gegengelesenen Bericht überein, das ist die Kontrolle des neuen Programms. Es arbeitet nur mit Vertretern der Symmetrieklassen und kommt deshalb bis n = 24.
Negative Zahlen heißen nur: Diese Eigenschaften reichen nicht. Es ist kein Gegenbeispiel zur Vermutung.
Belegt ist damit: „Ein Blatt weglassen“ genügt bei n = 24 nicht. **Ob „zwei Blätter weglassen“ dort genügt, ist offen**, die Rechnung wurde nicht fertig.
Eine Induktion innerhalb der Klasse müsste die Liste der Eigenschaften also mindestens so weit mitführen, wie es n verlangt. Ob die Liste mit n wirklich immer weiter wächst (Hauptsorge aus dem früheren Bericht), ist weder gezeigt noch widerlegt.
Die Kirscheninduktion selbst habe ich in der S-freien Klasse nicht zu Ende gebracht: Für die obere Schranke bei zweifarbigen Kirschen fand sich kein Ansatz, der ohne eine gemeinsame Kirsche auskommt.

## 6. Empfehlung

Die verschobene Fassung nicht weiter als Beweisweg verfolgen. Als Aussage bleibt sie plausibel und offen.
Für alle k bleibt nach meinem Eindruck die Ungleichung ohne k der aussichtsreichere Punkt, weil dort weder der Rand n − 1 = 3k + 2 noch eine wachsende Liste von Eigenschaften stört. Satz 1 bei z = 1 gibt für sie eine einfache Rekursion an gemeinsamen Kirschen, sagt aber nichts über Kirschen, die nur T hat.

## 7. Wiederholen

    python3 recursion.py                      # Satz 1
    python3 all_shifts.py                     # S = T, alle Formen, alle v, Satz 2 (2 Minuten)
    python3 all_shifts.py 9 25 1              # zufällige Paare, alle v
    python3 limit_pairs.py 5 60               # Grenzfall großer Bäume
    python3 fourier_signs.py                  # Abschnitt 4, Punkt 3
    python3 shift.py 30 60 ; python3 mean.py 30 60 1
    python3 sfree_orbits.py n24 7 deck 900    # Abschnitt 5 (10 Minuten)

Alle Suchen sind Stichproben, Gleitkomma sind nur `mean.py`, `limit_pairs.py` und die LP-Werte. Nicht gesucht wurde, ob Satz 1 oder 2 schon in der Literatur steht.
