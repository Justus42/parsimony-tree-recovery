# Ideenrunde, Thema 2: eine größere Klasse, die beim Abschneiden erhalten bleibt

Status: Ideensammlung, höchstens **vermutet**.

## Teil 1. Eigene Ideen, geschrieben vor dem Öffnen von STATUS.md, versuche/ und anderen Berichten

Gelesen war nur Abschnitt 5 der Lageanalyse (und die Threadliste im Projektgedächtnis). Dieser Teil bleibt unverändert.

**Sprache.** Ein Blatt ist 0, 1 oder ein **Loch** `*` (Blatt fehlt, Zustand {0,1}). Die Fitch-Regel ist dann eine kommutative,
nicht assoziative Algebra mit Einselement `*`: e₀e₀ = e₀, e₁e₁ = e₁, e₀e₁ = z·`*`. Mit s = e₀+e₁, d = e₀−e₁:
s² = s+2z, sd = d, d² = s−2z. Bäume sind Klammerungen. Der Faktor 1+2z aus J★ ist (s·s)·d = (1+2z)d.

### I1. Mehrfache Differenzen (Löcher an mehreren Kirschen zugleich)
- Kern: J★ ist „Kirsche minus (1+2z) mal Doppelloch“. Diesen Operator D_c auf mehrere disjunkte Kirschen c von T zugleich anwenden
  und D_c₁ … D_c_m Δ(T,S) ≥ 0 für jedes m fordern (wie bei vollständig monotonen Folgen).
- Umgeht das Hindernis: Das ist gerade die gesuchte Aussage über (A)+(B). Die Aussage der Ordnung m folgt aus der
  Ordnung m+1 und kleineren Bäumen. Die Klasse ist also abgeschlossen, und nur die höchste Ordnung bleibt zu zeigen.
- Test: zweite Differenz für alle Paare kleiner n und alle zwei Kirschen von T.

### I2. Abstrakte Parsimonie-Systeme (S ist kein Baum mehr)
- Kern: S durch eine Funktion G auf {0,1,`*`}ⁿ ersetzen, die nur örtliche Regeln erfüllt: Farbtausch, G(`*`) = min(G(0),G(1)),
  |G(0)−G(1)| ≤ 1, richtiger Mittelwert auf jeder Teilmenge der Blätter, dazu Submodularität. Frage: Ist
  Σ_{l(x,T)=k} G(x) ≥ k·N_k auch in dieser Klasse?
- Umgeht das Hindernis: Löcher einsetzen führt nie aus der Klasse heraus, und die Aussage ist linear in G. Ist sie wahr, liefert
  die lineare Optimierung einen Beweis als Summe örtlicher Ungleichungen.
- Test: lineares Programm für jedes T bei n = 6, k = 1 und n = 9, k = 2.

### I3. Guthaben an Anschlussstellen (amortisierte Fassung)
- Kern: Paare mit je einer markierten Kante p in T und q in S. Statt l(S)−l(T) die Größe l(S)−l(T)+φ(Zustand p, Zustand q)
  betrachten, φ mit fünf Werten (gleich, verschieden, nur p frei, nur q frei, beide frei).
- Umgeht das Hindernis: φ trägt genau die Information über dec und die Reaktion von S, die der Induktionsannahme fehlt.
- Test: LP, ob ein φ ≠ 0 alle markierten Paare mit kleinem n nichtnegativ macht und J★ impliziert.

### I4. Polarisierte Fassung von Λ
- Kern: Mit L = l − Mittelwert ist Λ ≥ 0 gleichwertig zu 3(E[L_T²L_S] − E[L_T³]) ≤ (17/3)(E[L_T²] − E[L_T L_S]) (nachzurechnen).
  L_T² durch L_T·L_U mit einem dritten Baum U ersetzen: Tripel statt Paare.
- Umgeht das Hindernis: Die Form ist linear in jedem der drei Bäume, jeder darf einzeln umgebaut werden.
- Test: alle Tripel bei kleinem n.

### I5. Pfadlängen statt Bäume (Fourier-Stufe 2)
- Kern: Der Anteil von Δ aus Paaren von Blättern hängt bei S nur von den Pfadlängen ab. Klasse: alle symmetrischen Matrizen mit
  Kraft-Gleichung Σ_j 2^{−d(i,j)} = const (Polytop der balancierten minimalen Evolution).
- Umgeht das Hindernis: konvexe Klasse, Abschneiden ist eine lineare Abbildung, der analoge Satz ist dort bekannt.
- Test: Vorzeichen der Stufe 2 und des Rests getrennt.

**Eigene Erwartung vor dem Test:** I1 und I2 am ehesten, I3 geht vermutlich in I1 auf, I4 und I5 fallen vermutlich.
