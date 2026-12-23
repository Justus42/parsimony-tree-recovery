# Ideenrunde, Thema 1: Mehrere Blätter zugleich umfärben

Status: vermutet, nichts hier ist geprüft.

## Teil A: Ideen vor dem Lesen von `versuche/`

Geschrieben am 23.12.2026, gelesen war nur `lageanalyse/BERICHT.md`, Abschnitt 5 (und CLAUDE.md, die automatisch geladen wird).

**Grundbaustein (Fitch-Bahnen).** Wurzele T an einer Kante. Ein Vereinigungsknoten ist ein Knoten, an dem der Fitch-Algorithmus
{0} und {1} zu {0,1} vereinigt. Ihre Zahl ist l(x,T). Kehrt man alle Blätter unter einem solchen Knoten um, bleiben alle
Vereinigungsknoten und l(x,T) erhalten. Die Schicht {l(·,T) = k} zerfällt so in Nebenklassen linearer Räume der Dimension k
(mit globaler Umkehr k oder k+1), je eine pro zulässiger Knotenmenge U. Je Vereinigungsknoten entsteht ein zweifarbiges Paar von Blattgruppen,
die Gruppen spannen knotendisjunkte Teilbäume auf. Das ist die Menger-Packung von T, und umgefärbt werden ganze Gruppen.

**Idee 1: Mittel je Bahn.** Für jede Bahn O in der Schicht k ist das Mittel von l(·,S) über O mindestens k, eventuell erst
nach Mittelung über alle Wurzeln. Umgeht: kein Vergleich je Färbung, die Klasse hängt nur von T ab. Test: alle Bahnen, kleine n.
Eigener Verdacht: falsch bei Viererblöcken ab|cd gegen ac|bd, dort ist das Mittel 1,5 statt 2.

**Idee 2: Driftungleichung.** Sei K ein umkehrbarer Zufallsschritt auf der Schicht l(·,T) = k (zufällige Wurzel, zufälliges Element der
Bahn, dazu Umkehren einer Kantenseite von T oder zweier zugleich, sofern l(·,T) gleich bleibt). Gibt es c > 0 mit
`K l_S(x) − l_S(x) ≥ c (k − l_S(x))` für jedes x der Schicht, so folgt durch Summieren `Mittel(l_S) ≥ k`. Umgeht: die Aussage
ist punktweise, aber über den Schritt, nicht über l_S gegen l_T, und die Mittelung leistet die Stationarität. Test: LP über die
Gewichte der Zugarten und c, für n = 3k+3 (soll gehen) und n = 3k+2 (muss scheitern).

**Idee 3: Beide Werte zugleich anheben.** N(i,j) = Zahl der x mit l(x,T) = i, l(x,S) = j. Durch Umfärben entlang d neuer, in beiden
Bäumen kantendisjunkter Wege soll `N(k−d,k) ≤ N(k,k+d)` folgen. Das gibt zunächst nur die Summe Δ(T,S)+Δ(S,T). Umgeht:
Verluste werden mit Gewinnen aus einer anderen Schicht verrechnet. Test: Tabelle N für viele Paare.

**Idee 4: Schicht in zwei Teile zerlegen.** Eine Kante von T teilt U in U₁, U₂. Gilt die Ungleichung schon bei festen (|U₁|, |U₂|),
wenn beide Teile dünn besetzt sind? Umgeht: Umfärben nur innerhalb eines Teils, passt zur Induktion. Test: alle Kanten, kleine n.

**Idee 5 (Nebenidee): Nur ein Gipfel.** Q(z) = Δ(T,S)(z)/(1−z) hat die Koeffizienten Σ_{l_T ≤ k}(l_S − l_T). Die Zählpolynome der
Bahnen sind Paarungspolynome von Wegen, also reellnullstellig. Hat Q nur reelle Nullstellen oder ist es wenigstens log-konkav,
so genügt der Rand k = ⌊(n−3)/3⌋. Umgeht: ersetzt zwei Parameter durch einen. Test: Q exakt ausrechnen, auch bei n bis 33.
