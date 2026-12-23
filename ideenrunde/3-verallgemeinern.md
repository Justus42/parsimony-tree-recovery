# Ideenrunde, Punkt 3: die Aussage verallgemeinern

Status: höchstens **vermutet**. Abschnitt A entstand nur aus `lageanalyse/BERICHT.md`, Abschnitt 5, vor jedem Blick in
`versuche/` oder andere Berichte.

Bezeichnung: `D_k(T,S) = Σ_{x: l(x,T)=k} (l(x,S) − k) = [zᵏ]Δ(T,S)`, `N_k = #{x : l(x,T)=k}`, `μ` = Mittelwert von l
über alle Färbungen, ungefähr n/3 − 2/9.

## A. Eigene Ideen vor dem Lesen

**Beobachtung vorweg.** Die Vermutung sagt: Der bedingte Mittelwert von l(x,S) bei l(x,T) = k ist größer als k, solange
k knapp unter μ liegt. Das ist „Rückkehr zum Mittelwert“. Die aufsummierte Fassung Σ_{j≤k} D_j ≥ 0 folgt schon
aus der gleichen Verteilung von l(·,T) und l(·,S) (Umordnungsungleichung). Schwer ist nur die einzelne Schicht.

### V1. Mehr als zwei Farben
- Kernaussage: dieselbe Ungleichung für r Farben. Zerlegt nach der Zahl m der benutzten Farben:
  `D_k^r = Σ_m (r)_m D_{k,m}` mit (r)_m = r(r−1)…(r−m+1), D_{k,m} über Zerlegungen der Blätter in genau m Klassen.
- Warum: Für m = k+1 ist die Färbung auf T ohne Mehrfachänderung, und l(x,S) ≥ m−1 = k gilt immer. Also ist D_{k,k+1} ≥ 0
  trivial, und für r → ∞ ist die Aussage leicht. Schwer ist m = 2. Hoffnung: Abstieg von m = k+1 nach m = 2.
- Folgt Fischer? Ja aus „alle m ≥ 2“ oder „alle r ≥ 2“, nein aus „r groß“.
- Test: D_{k,m} für kleine n vollständig, Vorzeichen und Schwelle in n. J★ für r = 3, 4.

### V2. Bäume mit Vorzeichen (verschobene Färbungen)
- Kernaussage: Für jedes s ∈ {0,1}ⁿ gilt Σ_{l(x,T)=k} (l(x+s,S) − k) ≥ 0 für n ≥ 3k+3, auch für S = T.
- Warum: Im Mittel über s ist das N_k(μ−k) > 0, also trivial. Die Klasse ist beim Abschneiden einer Kirsche
  abgeschlossen, und Fourier zerlegt sie in unabhängige Teile. Haben Fourierkoeffizienten von l(·,T) und
  l(·,S) stets gleiche Vorzeichen, ist s = 0 der schlimmste Fall.
- Folgt Fischer? Ja, s = 0 (bis auf die Strenge).
- Test: alle s für kleine n, dann Fouriervorzeichen, S = T mit einem gekippten Blatt für n bis 33 rekursiv.

### V3. Alle Bäume zugleich (Kernmatrix)
- Kernaussage: Die Matrix Φ(T,S) = Σ_{l(x,T)=k} (μ − l(x,S)) über alle Bäume hat einen positiv semidefiniten
  symmetrischen Teil.
- Warum: Die Diagonale ist konstant N_k(μ−k). Aus Semidefinitheit folgt sofort (Φ(T,S)+Φ(S,T))/2 ≤ Diagonale, ohne jede
  Induktion.
- Folgt Fischer? Nur die symmetrische Fassung D_k(T,S)+D_k(S,T) ≥ 0. Für Fischer fehlt der schiefe Teil.
- Test: Eigenwerte für n = 6, 7, 8, dann zufällige Baummengen bei größerem n.

### V4. Gewichtete Blätter
- Kernaussage: Jedes Blatt i darf mit Gewicht τ_i ≥ 0 „frei“ sein (beide Farben erlaubt). Δ wird dann multiaffin in τ:
  Δ^τ = Σ_A Π_{i∈A} τ_i · Δ(T ohne A, S ohne A). Ein gemeinsamer Zweierblock ist τ = 2z.
- Warum: Die Faktoren (1+2z)ᵃ und die Teilbäume aus J★ werden zu Ableitungen derselben Funktion, die Induktion läuft über τ
  statt über Bäume.
- Folgt Fischer? Ja, τ = 0. Zu klären ist, welche Schwelle bei τ ≠ 0 gilt, denn Weglassen verkleinert n.
- Test: kleinste zulässige Schwelle für τ = cz mit verschiedenen c.

### V5. Gewichtete Kanten in S, Wälder
- Kernaussage: Kanten von S haben Kosten c_e ∈ [0,1]. l ist konkav in c, also ist der schlimmste Fall ein Wald (Kosten 0
  oder 1). Behauptung: Σ_{l(x,T)=k} (l(x,S_c) − E l(·,S_c) + μ − k) ≥ 0.
- Warum: Ein Wald ist eine Summe kleiner Bäume; Induktion über die Zahl der Schnitte statt über Kirschen.
- Folgt Fischer? Ja, c = 1.
- Test: alle Wälder aus S für kleine n, Startfall „alles zerschnitten“ ist trivial.

### V6. S durch eine beliebige Funktion ersetzen
- Kernaussage: Welche Eigenschaften von l(·,S) braucht man? Kandidat: ganzzahlig, ändert sich je umgefärbtem Blatt höchstens um 1,
  unverändert beim Farbtausch, gleiche Verteilung wie l(·,T).
- Warum: Reichen diese Eigenschaften, verschwindet der zweite Baum. Reichen sie nicht, zeigt das Gegenbeispiel,
  welche Baumeigenschaft ein Beweis benutzen muss.
- Folgt Fischer? Ja.
- Test: ganzzahliges oder lineares Programm bei n = 6; einfacher Kandidat: h(x) = l(x+s,T) (das ist V2 mit S = T).
