# J★ für S° = T°: Umwege auf dem Weg zu `j-stern-gleich/BERICHT.md`

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 10. Der Beweis ist am Ende gelungen (behauptet). Diese Wege trugen nicht:

- **Jeden Arm einzeln abschätzen, ohne Arme zusammenzulegen.** Das lineare Programm für h hat dann keine Lösung. Erst Ausdrücke an zusammengelegten Armen machen es lösbar.
- **Schrittinduktion mit nur nichtnegativen Kombinationen der fünf Größen.** Die Familie schrumpft bei jedem Versuch (bis 680 Ausdrücke, Schritte der Größe 2 bis 8) auf sieben triviale Ausdrücke in D und g. Grund: Der Anteil W = b − k wächst nicht mit. Man braucht Ausdrücke mit Minuszeichen wie V₀ − W, und die gelten erst ab genug Blöcken. Deshalb die getrennte Behandlung kurzer Arme.
- **Stufen nur an kurzen Armen ablesen.** 2D + d hatte bis acht Einerblöcke scheinbar Stufe 0, bei neun ist es falsch. Ebenso scheiterten Startwerte b₀, die nur bis Ordnung 22 in Gleitkomma geprüft waren, bei höheren Ordnungen. Erst die exakte Prüfung für alle Ordnungen zeigte das.
- **Eine Rekursion mit nichtnegativen Koeffizienten für alle Ausdrücke zugleich** kann es nicht geben: Die Schrittmatrix hat mehrere positive Eigenwerte (normiert 1, λ₁²/u², λ₂²/u²), eine solche Rekursion verträgt nur einen.
