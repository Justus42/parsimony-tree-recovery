# Welche Eigenschaft echter Bäume rettet J★?

Stand: 25.12.2026. Folgeauftrag zu PR 196. Programme und Ausgaben in `fremdberichte/2026-12-25-neon-baumeigenschaft/`.

## 1. Ergebnis

**Teilerfolg mit klarer Grenze (Abbruch nach Schritt 3/4):**
1. Das $K_1$-Gegenbeispiel bei $n = 6, k = 3, a = 3$ (Wert $-4$) wird bereits durch eine einzige elementare lineare Ungleichung **(E1)** $G(0,1)+G(1,0)\le 2G(*,*)+2$ zerstört. Die exakte konvexe Hülle der 14 gültigen 2D-Flächenmuster (`PAT` aus `holes2.py`) in den 9 Wort-Erwartungswerten besteht neben 1D-Monotonie aus genau **drei** linearen Ungleichungsfamilien **(F1), (F2), (F3)** — **ohne** neue LP-Variablen gegenüber $K_1$.
2. Die Klasse $K_{1.5} := K_1 + \text{(F1)} + \text{(F2)} + \text{(F3)}$ belegt alle 70 J★-Fälle bei $n = 6, 7, 8$ exakt (hier genügt bereits $K_1+\text{(F1)}+\text{(F2)}$), rettet die Vermutung bei **12 Kirschen ($n = 24, k = 7$, `T12x2`) sogar allein durch (F2)** von $-31.943$ auf exakte Dualschranke $-0{,}0022 > -1$ (38 s), und belegt J★ auf beiden 9-Kirschen-Bäumen `S9x2` und `BAL9x2` ($n = 18, k = 5$) exakt in $< 1$ min.
3. **Warum es nicht allgemein trägt:** Auf der **9-Blatt-Raupe bei $k = 2, a = 0$** (Einzelblätter am Rand $n = 3k+3$) fällt $K_1+\text{(F1)}+\text{(F2)}$ auf $-1{,}242$ und selbst volles $K_{1.5}$ im LP auf $-0{,}750 < 0$ (exakt gerechnet). Im Dualen (Weg a) bricht das kirchenlokale Muster exakt ab $n = 8$; ein allgemeines Muster in $n$ existiert für $K_{1.5}$ nicht. **Entscheidend (Frage 4):** Weder (F1)–(F3) noch die 14 Muster `PAT` von $K_2$ benutzen, dass $S$ ein Baum ist — alle gelten per Schnitt-Submodularität für beliebige Graphen mit Endblättern. Einzige echte Baumeigenschaft in $K_1$, $K_{1.5}$ und $K_2$ bleiben Steels Teilmengenverteilungen $N_j(|R|)$.

## 2. Schritt 1: Das $K_1$-Gegenbeispiel ($n = 6, k = 3, a = 3$) und die 2D-Erwartungswert-Hülle

Auf der 6-Blatt-Raupe $T = (((((0,1),2),3),4),5)$ mit Kirsche $\{0,1\}$ liefert $K_1$ bei $(k,a)=(3,3)$ exakt **$-4$** auf dem Viertel-Gitter $\frac{1}{4}\mathbb{Z}_{\ge 0}$ (`step1_k1_n6.py`, alle 57 Teilmengenverteilungen und alle Submodularitäts-Quadrate exakt in `Fraction` geprüft). Auf den vier Wörtern der Bahn von $\text{**1010}$ (Löcher auf $\{0,1\}$) gilt $\mathbb{E}[G(*,*)]=\frac{3}{2}$ und $\mathbb{E}[G(0,1)]=\mathbb{E}[G(1,0)]=\frac{11}{4}$. Dies verletzt um $+\frac{1}{2}$ die für alle echten Bäume gültige **heterochrome Doppelloch-Schranke**:
$$\text{(E1)} \qquad l(x^\circ, 0, 1; S) + l(x^\circ, 1, 0; S) \le 2\,l(x^\circ, *, *; S) + 2.$$
*(Grund für die $K_1$-Lücke:* Die 1D-Kantenregeln geben zusammen nur $G(0,1)+G(1,0)\le 2G(*,*)+3$.)

**Exakte Hülle von `PAT` in $\mathbb{R}^9$ (`step3_exact_identities.py`):** Mit $\Delta_p(a):=G(a,*)-G(*,*)$, $\Delta_q(b):=G(*,b)-G(*,*)$ und $\Delta_{pq}(a,b):=G(a,b)-G(*,*)$ ($a\in\{0,1\}$, $\bar{a}=1-a$) besitzt `PAT` neben vier 1D-Monotonien genau drei nichttriviale Facettenfamilien:
- **(F1) Gemischte Doppelloch-Schranke** (4 Facetten; Summe zweier Symmetrien ist (E1); verletzt auf $\text{**1010}$ um $+\frac{1}{4}$): $\Delta_{pq}(a,\bar{a}) \le 1 + \Delta_p(a) - \Delta_q(a)$ samt Blattausch.
- **(F2) Homochrome Loch-Submodularität** (2 Facetten): $\Delta_{pq}(a,a) \le \Delta_p(a) + \Delta_q(a)$.
- **(F3) Heterochrome Loch-Supermodularität** (2 Facetten): $\Delta_{pq}(a,\bar{a}) \ge \Delta_p(a) + \Delta_q(\bar{a})$.

*(F2)+(F3) faktorisieren die Submodularität über die 1D-Ränder: $\Delta_{pq}(0,0)+\Delta_{pq}(1,1) \le \sum_a(\Delta_p(a)+\Delta_q(a)) \le \Delta_{pq}(0,1)+\Delta_{pq}(1,0)$.*

**Kurze Beweise (bewiesen, gelten für jeden Graphen $S$ mit Endblättern $i,j$):**
- **(E1):** Halte eine optimale Färbung $c^*$ von $S^\circ=S\setminus\{i,j\}$ fest. Bei einer Kirsche $\{i,j\}$ in $S$ kosten $(0,1)$ und $(1,0)$ je $\le 1$; sonst summieren sich die Endkantenkosten an $u_i,u_j$ zu $(\mathbf{1}[c^*(u_i)\neq 0]+\mathbf{1}[c^*(u_i)\neq 1])+(\mathbf{1}[c^*(u_j)\neq 1]+\mathbf{1}[c^*(u_j)\neq 0])=2$. $\square$
- **(F2) & (F3):** Optimale Fortsetzungen $f_1,f_2$ von $(0,*),(*,0)$ bzw. $f,g$ von $(0,1),(*,*)$ (mit freier Farbe an Lochblättern) liefern über $f_1\wedge f_2, f_1\vee f_2$ (bzw. $f\wedge g, f\vee g$) Fortsetzungen von $(0,0),(*,*)$ (bzw. $(0,*),(*,1)$); Schnitt-Submodularität ergibt (F2) und (F3). $\square$
- **(F1):** Seien $f,g$ optimal für $(0,*),(*,*)$ auf $S^\circ$. Ist $f(u_j)=1$ oder $g(u_j)=0$, gilt (F1) trivial; sonst setzen $f\wedge g$ (ohne $i$) $(*,0)$ ohne Zusatzkosten und $f\vee g$ $(0,1)$ mit höchstens $+1$ an $(u_i,i)$ fort, und Schnitt-Submodularität auf $S^\circ$ gibt (F1). $\square$

## 3. Schritt 2: Vollständige Prüfung für $n = 6, 7, 8$ (`step2_k1_f123.py`)

Alle Baumformen, alle nicht-äquivalenten Kirschen, alle $k = 1,\dots,n-1$ mit kleinstem $a \ge 0$ ($n+2a\ge 3k+3$), exakte ganzzahlige Dualschranke:

| Klasse | $n=6$ (10 Fälle) | $n=7$ (18 Fälle) | $n=8$ (42 Fälle) | Gegenprobe $(8,2,0)$ |
|---|---|---|---|---|
| $K_1 + \text{(E1)}$ | 0 ($\ge -3{,}4\cdot 10^{-9}$) | 0 ($\ge -8{,}8\cdot 10^{-8}$) | **3 Verstöße** (Raupe, $k=3,5,7$: bis $-161{,}1$) | – |
| **$K_1 + \text{(F1)} + \text{(F2)}$** | **0** ($\ge -4{,}7\cdot 10^{-9}$) | **0** ($\ge -7{,}0\cdot 10^{-8}$) | **0** ($\ge -7{,}3\cdot 10^{-4} > -1$) | **$-2$** (exakt) |

## 4. Schritt 3 (Weg a): Duale Gewichte auf Raupen ($n = 6, 7, 8, 9$)

- **Wirkung von (E1)/(F1) (bewiesen):** Nach Abzug von $\lambda \sum_x (G(x)-t(x))$ tragen Vollwörter mit $t(x)>k$ das Gewicht $-\lambda<0$. Auf heterochromen Kirschenwörtern ist $t(0,1)+t(1,0)=2t(*,*)+2$ scharf; (E1) schließt genau die $+1$-Lücke von $K_1$.
- **Exakte Dualbelege bis $n = 7$ (`step3_exact_identities.py`):** Für $k=1,a=0$ gilt auf allen $T,n$ geschlossen $D_1(T,G)-D_1(T^\circ,G^\circ)=\sum_{e\in E(T^\circ)}2(G(x_e)-G(x_e^\circ))+2(G(x_i)-1)+2(G(x_j)-1)+2(G(x_{ij})-1)\ge 0$. Für Raupe $n=6,k=3,a=3$ ergibt sich eine exakte 4-zeilige Ganzzahl-Identität aus $6\,\mathrm{mean}(X)-18\,\mathrm{mean}(X\setminus\{0,1\})$, 1D-Monotonie (Gewicht 6), $1\le G\le\mathrm{cap}$ und **(E1)** auf $\text{**1010}$ (Gewicht 5).
- **Struktureller Bruchpunkt ab $n = 8$:** Sobald $n-2\ge 2k+2$ ($n\ge 8$ für $k=2$), existieren $x^\circ$ mit $t(x^\circ)\ge k+1$, wo alle vier Erweiterungen negativ gewichtet sind; auf $G(0,0)+G(1,1)$ erreicht $T$ höchstens $2t^\circ+1$, ein allgemeines $S$ aber $2G^\circ+2$. Entsprechend kippt das 4-Teilmengen-LP ab $n=8$ ($0$ bei $n=6,7$; $-5{,}333$ bei $n=8,k=2$; $-16{,}0$ bei $n=8,k=3$).
- **Versagen bei $n = 9$ (`step3_duals_caterpillar.py`, `step3_n9_f123.py`):** Schon bei $n=8,k=2,a=1$ werden 24 Teilmengenverteilungen mit nichtlinearen Stufengewichten $y_R(j)$ aktiv; bei $n=8,k=3,a=2$ fällt Kodimension $\le 2$ ($-0{,}482$). Auf der 9-Blatt-Raupe ($k=2,a=0$, alle Kodimensionen) fällt $K_1+\text{(F1)}+\text{(F2)}$ auf **$-1{,}242$** und selbst volles $K_{1.5}$ auf **$-0{,}750 < 0$**. Ab $n=9$ braucht $K_2$ daher zwingend **stufenweise** 2D-Flächenkopplungen.

## 5. Schritt 4: Viele Kirschen ($n = 24, k = 7$) und die vier Fragen aus `8-skeptiker.md`

| Testfall (`test_t12x2.py`, `step4_many_cherries.py`, `step3_n9_f123.py`) | $K_1$ | $K_1+\text{(E1)}$ | $K_1+\text{(F1)}$ | $K_1+\text{(F2)}$ | $K_1+\text{(F1)}+\text{(F2)}$ | $K_{1.5}$ |
|---|---|---|---|---|---|---|
| Vermutung `T12x2` ($n=24, k=7$, 12 Kirschen) | $-31.943$ | $-22.913$ | $-14.792$ | **$-0{,}0022$** | **$-0{,}0001$** | **$-0{,}0008$** |
| J★ `M8c` ($n=15, k=4$, Kirsche $\{0,1\}$) | $-2{,}143$ | – | – | – | **$-0{,}0000$** | (folgt) |
| J★ `S9x2` ($n=18, k=5$, 9 Kirschen) | $-338{,}6$ | – | – | $-36{,}18$ | $-4{,}191$ | **$-0{,}0000$** |
| J★ `BAL9x2` ($n=18, k=5$, 9 Kirschen) | $-327{,}1$ | – | – | – | – | **$-0{,}0000$** |
| J★ Raupe ($n=9, k=2, a=0$, Einzelblätter) | $-3{,}182$ | – | – | – | $-1{,}242$ | $-0{,}750$ |

*(Fette Werte $\ge -0{,}01$: exakte ganzzahlige Dualschranke belegt $\ge 0$ für ganzzahlige $G$ ohne LP-Verstoß.)*

1. *Luft bei großem $n$:* Minimum bei $G=t$ ist $0$ (kein Schlupf); kirchenlokales Muster bricht bei $n=8$, $K_{1.5}$ fällt bei $n=9$ Einzelblättern.
2. *Bei $n=3k+2$:* Korrektes Versagen ($-2$ bei $n=8,k=2,a=0$).
3. *Viele Kirschen:* Bei gemeinsamen Kirschen-Blöcken stark (`T12x2` durch (F2) allein gerettet; `S9x2`/`BAL9x2` J★ durch $K_{1.5}$ exakt belegt in $< 1$ min); ohne gemeinsame Blöcke fällt $K_{1.5}$ schon bei $n=9$.
4. *Baumstruktur von $S$:* Weder (E1), (F1)–(F3) noch die 14 Muster `PAT` von $K_2$ nutzen, dass $S$ ein Baum ist (sie gelten für beliebige Graphen mit Endblättern). Einzige Baumeigenschaft bleiben Steels Verteilungen $N_j(|R|)$.

## 6. Trennung: Bewiesen / Exakt gerechnet / Gleitkomma / Vermutet

- **Bewiesen:** (E1), (F1)–(F3) für alle Bäume (und Graphen mit Endblättern); Faktorisierung der Submodularität; geschlossener Dualbeweis für $k=1,a=0$; 4-zeilige Ganzzahl-Identität für $n=6,k=3,a=3$; Bruchpunkt $n-2\ge 2k+2$.
- **Exakt gerechnet:** `Fraction`-Gegenbeispiel $-4$ (`step1_k1_n6.py`); 12 Facetten von `PAT` und $n=6$-Identität (`step3_exact_identities.py`); alle 70 J★-Fälle $n=6,7,8$ und Gegenprobe $-2$ (`step2_k1_f123.py`); exakte Dualschranken für `T12x2`, `M8c`, `S9x2`, `BAL9x2` und Raupe $n=9$ (`test_t12x2.py`, `step4_many_cherries.py`, `step3_n9_f123.py`).
- **Gleitkomma:** HiGHS-Primalwerte, Kodimensions- und 4-Teilmengen-Tests (`step3_duals_caterpillar.py`, Abschnitt 3 von `step3_exact_identities.py`).
- **Vermutet (offen):** J★, Vermutung F in $K_2$ (über $K_{1.5}$ ab $n=9$ bzw. $>12$ Blöcke) und Fischers Vermutung.
