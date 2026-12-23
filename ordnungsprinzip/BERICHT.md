# Lässt sich das Ordnungsprinzip V beweisen? Nicht ohne M, und die abgeschwächte Fassung ist P⁺ selbst

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 8. **V ist nicht bewiesen, P⁺ und die Vermutung auch nicht.** Der Weg über V wird hier aufgegeben. Nichts steht in Lean, nichts ist gegengelesen, kein Mathematiker hat geprüft.
Auftrag: V aus `../ideen-andere-gebiete/BERICHT.md` für alle n und alle K beweisen, oder eine Fassung mit größerem Exponenten, die für Satz 1 dort genügt.

## 0. Kurz

| | Aussage | Status |
|---|---|---|
| Satz A | Gilt M (mit „>“), dann ist „V(e) für irgendeinen Exponenten e“ **gleichwertig zu P⁺** | behauptet (Handbeweis) |
| Satz B | V(e) erzwingt eine Ungleichung vom Typ M: Schwerpunkt von r ≥ (n−8)/3 − n³/(3e²) | behauptet (Handbeweis) |
| Satz C | Aus (R) und Log-Konkavität allein folgt V(e) für kein e | behauptet (Gegenbeispiel, keine Baumpaare) |
| Lemma D | r_1 ≤ (2n − 7)·r_0, also V(e) an der Stelle K = 0 für e ≥ n + 1 | behauptet (Handbeweis) |
| r_1 ≤ 2(n − 5)·r_0 | | offen |

**Folgerung.** Die Aufteilung „V plus M“ macht das Problem nicht leichter:
- Die Abschwächung, die für Satz 1 genügt, ist bei gegebenem M nichts anderes als P⁺.
- Die scharfe Fassung ist mehr als P⁺ und enthält schon fast M. Wer V für alle K beweist, hat nebenbei gezeigt, dass der Schwerpunkt höchstens um einen winzigen Betrag unter (n−8)/3 liegt. Genau das ist im Repo offen.

Als Beweisweg empfehle ich V nicht mehr. *Nachtrag:* **V ist inzwischen widerlegt**, Gegenbeispiel mit n = 20, mit Exponent 2n ab n = 28 (`../gegensuche-v-und-m/BERICHT.md`, vom Schriftführer mit eigenem Programm nachgezählt). Satz A, B, C und Lemma D unten sind davon nicht betroffen.

**Bezeichnungen** wie in `../ideen-andere-gebiete/BERICHT.md`: R = Σ r_j z^j, F = R·u^{8−n} = Σ F_K w^K, u² = 1 + 2wu³. Für e ≥ n − 2 sei b_K(e) = [w^K]u^e > 0 und G_K = F_K/b_K(e). **V(e)** heißt G_0 ≥ G_1 ≥ G_2 ≥ …, V ist V(n − 2). n ≥ 8, T ≠ S.
y = j − (n−8)/3 ist die Stelle von r_j, gemessen ab dem Sollwert. E_r[·] ist das Mittel mit Gewichten r_j/R(1). **M** heißt E_r[y] > 0.

## 1. Was V(e) für große K sagt

> **Lemma 1.** Mit C_e = e²/6 + 2e/3 + n/2 − 95/24 gilt G_K = L + L_1/K + O(1/K²), wobei
>
>     L = c·E_r[y],    L_1 = c·E_r[ y·(C_e − (3/2)·(y + 1/6)²) ],    c = 3^{(10−n−e)/2}·R(1)/e > 0.

*Beweis.* Mit a = 3j + 8 − n = 3y und der Produktformel für [w^K]u^e ist für K > j

    [w^{K−j}]u^a / [w^K]u^e = (a/e)·2^{−j}·K!/(K−j)! · Γ((3K+8−n)/2)·Γ((K+e+2)/2) / ( Γ((3K+e)/2)·Γ((K+10−n+2j)/2) ).

Es ist Γ(x+α)/Γ(x) = x^α·(1 + α(α−1)/(2x) + O(x^{−2})) und K!/(K−j)! = K^j·(1 − j(j−1)/(2K) + …). Die Potenzen von K heben sich weg. Übrig bleibt (a/e)·3^{(8−n−e)/2}·(1 + c_j/K + …) mit, h = n/2,

    c_j = −j(j−1)/2 − (j+5−h)(j+4−h) + [(4−h)(3−h) − (e/2)(e/2 − 1)]/3 + (e/2 + 1)(e/2).

Das ist eine nach unten geöffnete Parabel in j mit Leitkoeffizient −3/2, Scheitel bei j = (n − 8,5)/3, also y = −1/6, und Scheitelwert C_e. Summieren über die endlich vielen j. ∎

V(e) heißt insbesondere G_K ≥ L für alle K. Also folgt L_1 ≥ 0:

    **(∞)**   C_e·E_r[y] ≥ (3/2)·E_r[ y·(y + 1/6)² ].

Links steht M, rechts ein drittes Moment. (∞) enthält k und K nicht mehr.

## 2. Satz B: V enthält M bis auf einen kleinen Fehler

> **Satz B.** Aus V(e), e ≥ n − 2, n ≥ 8, folgt E_r[y] ≥ −n³/(3e²). Für e = n² ist das E_r[y] ≥ −1/(3n).

*Beweis.* j läuft von 0 bis höchstens n/2 − 2, denn die Summe aller s − t ist 0. Also ist y ≥ −(n−8)/3 und |y + 1/6| ≤ n/3. Rechts in (∞) sind nur Glieder mit y < 0 negativ, und jedes ist mindestens −(n/3)·(n/3)². Also C_e·E_r[y] ≥ −(3/2)·n³/27 = −n³/18. Wegen C_e ≥ e²/6 folgt die Behauptung. ∎

**Für e = n − 2** gibt diese grobe Rechnung wenig (−n/3). Mit der wahren Breite der Verteilung wird es scharf: Das dritte Moment ist dann von der Ordnung n statt n³, C_e von der Ordnung n²/6. Für binomiale Formen r_j = C(N,j)x^j mit N = n/2 − 2 habe ich (∞) ausgerechnet: Dort verlangt V sogar ungefähr E_r[y] ≥ 0,0157 (n = 20), 0,0037 (n = 40), 0,0009 (n = 80), also **mehr** als M. Das ist eine Rechnung an Modellformen, keine Aussage über Baumpaare.

**Warum das den Weg schließt.** Ich habe im Repo keine Schranke für den Schwerpunkt gefunden, die für alle Paare so nah an (n−8)/3 herankommt. Der Weg in `../versuche/kappa.md` gäbe höchstens n/3 − C mit C ≥ 8. V ist also kein Hilfssatz, den man vor M beweisen könnte.

## 3. Satz A: Die abgeschwächte Fassung ist P⁺

> **Lemma 2.** Für K ≥ 0 wächst b_{K+1}(e)/b_K(e) streng mit e > 0 und geht gegen ∞.

*Beweis.* K = 0: Der Quotient ist e. Für K ≥ 1 ist er Π_{l=0}^{K−1}(e+K+3+2l) / ((K+1)·Π_{l=0}^{K−2}(e+K+2+2l)), wächst also wie e/(K+1). Die logarithmische Ableitung ist mit a = e + K + 2

    1/(e+3K+1) − Σ_{l=0}^{K−2} 1/((a+2l)(a+2l+1)).

Wegen 1/(x(x+1)) < ½·(1/(x − ½) − 1/(x + 3/2)) lässt sich die Summe teleskopisch abschätzen, sie ist höchstens (K−1)/((a − ½)(a + 2K − 5/2)). Mit X = e + 3K + 1 ist zu zeigen (K−1)X < (e+K+3/2)(X − 5/2), also (e + 5/2)·X > (5/2)(e + K + 3/2). Das stimmt, weil X ≥ e + K + 3/2 ist. ∎

> **Satz A.** Für ein Paar gelte M. Dann sind gleichwertig: (i) P⁺, (ii) V(e) für mindestens ein e ≥ n − 2.

*Beweis.* (ii) ⇒ (i) ist Satz 1 in `../ideen-andere-gebiete/`. (i) ⇒ (ii): Nach M ist E_r[y] > 0, und C_e → ∞. Also gibt es e_1 ≡ n (mod 2) mit L_1 > 0. Für solche e_1 ist G_K ein Quotient zweier Polynome in K, deshalb ist G_K − G_{K+1} = L_1/K² + O(1/K³), und G fällt ab einem K_0. Weil alle F_K > 0 sind, heißt G_K ≥ G_{K+1} dasselbe wie F_{K+1}/F_K ≤ b_{K+1}(e)/b_K(e). Nach Lemma 2 bleibt das für K ≥ K_0 bei jedem e ≥ e_1 richtig, und für die endlich vielen K < K_0 stimmt es, sobald e groß genug ist. ∎

Der Exponent hängt dabei vom Paar ab. Eine Fassung mit fester Vorschrift wie e = 2n oder e = n² liegt zwischen P⁺ und V.

## 4. Satz C: Wachstumsschranken nach oben reichen nicht

Der Plan war: (R), also (j+1)r_{j+1} ≤ 2(n−5−j)r_j, durch Zählen mit den Kanten von T beweisen (Subadditivität von s, Ungleichungen vom Typ Han), und daraus V.

> **Satz C.** Zu jedem n ≥ 12 gibt es r ≥ 0, das (R) mit Gleichheit erfüllt und log-konkav ist, aber V(e) für **kein** e ≥ n − 2 erfüllt.

*Beweis.* r_0 = 1, r_1 = 2(n−5), sonst 0. (R) gilt für j = 0 mit Gleichheit, danach steht links 0. Beide Stellen haben y ≤ −1/3, und −(n−8)/3 ≤ y. Also ist (3/2)(y+1/6)² ≤ n²/6 ≤ e²/6 + 2e/3 < C_e, denn e²/6 + 2e/3 ≥ ((n−2)² + 4(n−2))/6 = (n² − 4)/6, und in C_e kommt n/2 − 95/24 > 2/3 dazu. Jeder Summand in L_1 ist negativ, (∞) verletzt. ∎

Solche r kommen nicht von Baumpaaren. Der Satz sagt nur: Ein Beweis, der allein obere Schranken für das Wachstum benutzt, kann V nicht geben. Er muss auch zeigen, dass die r_j lange genug wachsen, und das ist M.

## 5. Lemma D: der erste Schritt

> **Lemma D.** Für T ≠ S mit n ≥ 6 ist r_1 ≤ (2n − 7)·r_0.

*Beweis.* Merkmale bis auf Farbtausch sind Aufteilungen der Blätter. Die mit t = 1 sind die 2n − 3 Kanten von T. W ist 0 bei Blattkanten und sonst ≥ 0. Also r_0 = Σ_f W(f) über innere Kanten und r_1 = r_0 + Σ_{t(x)=2} W(x). Jedes x mit t(x) = 2 ist Summe zweier Kanten f, g. Man wähle eine solche Darstellung. s ist subadditiv, also W(x) = s(x) − 2 ≤ W(f) + W(g). Eine innere Kante f hat vier Nachbarkanten, und f plus Nachbar ist wieder eine Kante, hat also t = 1. Es bleiben 2n − 4 − 4 = 2n − 8 mögliche Partner. Also Σ_{t(x)=2} W(x) ≤ (2n − 8)·r_0. ∎

F_1 = r_1 + (8 − n)r_0, also ist das V(e) bei K = 0 für e ≥ n + 1. Für die scharfe Fassung e = n − 2 fehlt ein Verlust von 3·r_0. Er kommt von Merkmalen mit zwei Darstellungen und von solchen mit W < 0. Weil der Weg zu allen K nach Abschnitt 2 bis 4 versperrt ist, habe ich das nicht weiter verfolgt.

## 6. Was das für die nächste Runde heißt

- M ist der Engpass. Jeder Weg über die Form der Folge F_K, der alle K erfasst, muss M mitliefern.
- Ist M mit „>“ da, bleibt P⁺ für mittlere K. Dafür ist V nur eine andere Schreibweise.
- Das inzwischen gefundene Gegenbeispiel zu V ist kein Gegenbeispiel zu P⁺.

## 7. Nachrechnen

```
python3 check.py     # etwa 10 s, Standardbibliothek, benutzt ../ideen-andere-gebiete/core.py
```

Geprüft werden: Lemma 2 exakt für K, e < 60; das 1/K-Glied aus Lemma 1 (Gleitkomma, K = 4.000 und 8.000, Abweichung unter 10⁻⁴); Lemma D samt Partnerzahl an 200 Zufallspaaren mit 6 bis 10 Blättern; die Umformung in Satz B an 20.000 beliebigen Vektoren; das Beispiel aus Satz C; die Zahlen zu den binomialen Formen. Ausgabe in `ergebnisse/check.txt`.

**Quellen.** Die Asymptotik der Γ-Funktion ist Standard. Ob die Sätze anderswo stehen, wurde nicht gesucht.
