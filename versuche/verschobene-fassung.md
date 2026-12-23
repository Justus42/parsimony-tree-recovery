# Verschobene Fassung als Beweisweg: warum sie nicht trägt

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 7. Alles behauptet oder gerechnet, nichts geprüft. Einzelheiten in `../verschobene-fassung/BERICHT.md`.
Gemeint ist s(x) = l(x ⊕ v, S): Man färbt vor dem Zählen in S immer dieselben Blätter v um. Die Aussage selbst ist nicht widerlegt.

| Idee | Woran sie scheitert | Was bleibt |
|---|---|---|
| Über alle Verschiebungen v mitteln | Der knappste Fall ist v = 0, also die Vermutung selbst. Im Grenzfall großer Bäume ist der Abstand dort 2/9, mit echter Verschiebung in den Rechnungen mindestens 0,387 | nichts |
| Zeigen, dass für jedes Paar v = 0 das Minimum ist | Falsch, bei etwa 9 % der zufälligen Paare mit n = 9 gibt es ein v mit kleinerem (aber positivem) Überschuss | Für S = T stimmt es bis n = 13 |
| Fourier-Zerlegung mit einheitlichem Vorzeichen | Schon für S = T gemischte Vorzeichen, 41 bis 112 von 255 bei n = 9 | nichts |
| Zweifarbige Kirsche von T als verschobene einfarbige lesen und so die Kirscheninduktion schließen | Die Rekursion ist exakt, braucht die Kirsche aber in T **und** S. Außerdem liegt der Baum mit n − 1 Blättern am Rand außerhalb des Bereichs | Satz 1 im Bericht, gilt für jedes v |
