# Drei Ideen von Dot (ChatGPT): alle gefallen

Stand 23.12.2026. Fremder Bericht: `../fremdberichte/2026-12-23-dot-drei-angriffe.md`. Die drei Gegenbeispiele hat der Schriftführer mit
eigenem Programm exakt nachgerechnet (`../fremdberichte/nachrechnung_dot.py`), alle Zahlen stimmen. Alles andere daraus ist behauptet (Dot).
Kein Gegenbeispiel zu Fischers Vermutung, T gewinnt in allen drei Fällen.

Bezeichnungen: t = l(x,T), s = l(x,S), D_k = Σ_{t=k}(s − t), H_k = D_0 + … + D_k, H(z) = Σ H_k zᵏ.

1. **Binomialkegel:** H(z)/z ist eine Summe von zʲ(1+2z)^{b−j} mit b = ⌊n/2⌋ − 2 und Gewichten ≥ 0. **Widerlegt durch Rechnung**, n = 10, schon für
   Nachbarbäume: Blöcke (4,2,1,3), T = 01|23, S = 02|13, H = 2z + 12z² + 16z³, Gewichte 2, 0, −8, 0.
2. **Normierung am Blätterschlupf:** D_k geteilt durch (Zahl der Merkmale der Stufe k)·(n − 3k − 2) fällt im Bereich nicht mit k. **Widerlegt durch
   Rechnung**, n = 25, k = 7: Nachbarbäume mit Blöcken (4,2,2,17), 3/754 bei k = 7 gegen 1837/456960 bei k = 6.
3. **Getrennte Schwellenflüsse:** H_k = (A_k + B_k)/2 mit A_k = Σ_{t ≤ k < s}(2s − 2k − 1) und B_k = Σ_{s ≤ k < t}(2k + 1 − 2s), und beide wachsen
   im Bereich **einzeln**. **Widerlegt durch Rechnung**, n = 192, k = 63: 24 Kopien eines Blocks aus 8 Blättern, in T und S verschieden angeordnet. A fällt um
   7,6 % von D_63, B gleicht es aus.
   *Grund (Dot):* Bei vielen örtlichen Änderungen streut s − t breit. Steigt die Schwelle, verliert A dort, wo B gewinnt. Nur die Summe hat ein Vorzeichen.

**Lehre:** Idee 3 hielt nach Dots Angabe in über 12.000 Paarvergleichen mit 10 bis 33 Blättern (nicht nachgerechnet) und fiel erst mit vielen Kopien kleiner, verschieden
angeordneter Blöcke. Neue Ungleichungen gehören deshalb auch an solchen Bäumen getestet.

**Nicht verwechseln:** A_k + B_k ist das Doppelte des Gesamtgewichts R_k aus dem Paarfluss (`../ideenrunde/1-umfaerben.md`). Der Paarfluss
verlangt nur, dass das ganze Gewicht nach oben passt, nicht jeder Teil für sich. Idee 3 widerlegt ihn also nicht.
