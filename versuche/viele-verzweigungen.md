# Beliebig viele Verzweigungen direkt nebeneinander: kein Bereich gefunden, der alle zugleich erfasst

Stand 23.12.2026, Claude Opus 5.6, Beweiser in Runde 6. Gehört zu `../verzweigt/BEWEIS.md`, Bezeichnungen wie dort. Alles hier ist Gleitkomma und nicht gegengelesen.

**Ziel.** e ≥ δ für beliebig viele Nachbartausche in beliebig verzweigten Bauplänen ohne Abstand zwischen den Verzweigungen. Dafür sucht man einen Bereich im Raum der (x, a) (Zustand und Konto eines Astes), den auch das Zusammenführen zweier oder dreier umgebauter Äste nicht verlässt.

**Was für die Aussage spricht.** In einer gezielten Suche in alle Richtungen blieben alle erreichten Zustände beschränkt (p_(1,−1) und p_(1,0) höchstens etwa 2/9). Das Konto a wurde nie negativ. Die Störung I an einer Kante lag nie unter −0,063, egal wie groß die Seiten waren (bis 3.000 Blätter), und nie unter −0,18·(a + a').

**Hinweis vom 23.12.2026.** „Alle erreichten Zustände beschränkt“ gilt nur für diese Suche. Nach `../zusammenfuegen/BEWEIS.md`, Satz 4 (behauptet, gegengelesen in `../pruefungen/pr-107.md`, ohne Lean), ist die Störung allgemein unbeschränkt, schon bei einfachen Nachbartauschen. Sie wächst nur sehr langsam, etwa wie der Logarithmus der Blattzahl, deshalb sieht man es mit einigen tausend Blättern kaum. Danach gibt es keinen beschränkten Bereich für den Zustand x allein, der auch das Zusammenführen umgebauter Äste erträgt. Man müsste ihn an das Konto a koppeln. Die Sätze in `../verzweigt/` sind nicht betroffen, denn sie verlangen Abstand zwischen den Verzweigungen.

**Woran die Suche nach dem Bereich scheitert.**
- *Einfacher Kasten mit nachgezogenen Seiten:* wächst nach wenigen Runden über alle Grenzen.
- *Erreichte Zustände plus gleichmäßiger Puffer:* Der Puffer wird beim Zusammenführen nicht kleiner. Nahe am ungestörten Zustand wächst x bei jeder Verdopplung um etwa 4/3 (zwei Äste, jeder um 2/3 gedämpft). Am Weg schrumpft es dagegen, deshalb geht es dort.
- *Puffer, der mit a wächst:* Nach 250 bis 450 Seiten und 27.000 Ecken blieb der größte Verstoß bei rund 0,24 (in Einheiten der Skala) stehen. Schon die Prüfung aller Eckentripel wäre dann zu groß.
- *Nahe am anderen Ende* (T- und S-Nachricht fast unabhängig) ist die Dämpfung mit etwa 8/9 je Verdopplung sehr schwach, der Bereich bräuchte dort sehr viele Seiten.

Alle Suchen waren kurz (je wenige Minuten). Sie zeigen nicht, dass es einen solchen Bereich nicht gibt.

**Was helfen könnte.**
- Das Konto verdoppelt sich beim Zusammenführen, x wächst nur um 4/3. Ein Bereich der Form a ≥ c·‖x‖ sollte sich also schließen, wenn man umgebaute Äste (a ≥ 0,0018) von ungestörten trennt und Seiten nimmt, die zu dieser Rechnung passen (so ging es in `../verzweigt/` für eine Verzweigung).
- Statt über alle Tripel zu laufen, grobe Schranken über Teilbereiche (branch and bound).

**Größere Gruppen.** Für Gruppen mit fünf Armen (657 statt 30 Abbildungen am Weg) blieb der Bereich B aus `../verzweigt/` nach einigen Minuten Suche zu grob, der Wert an der Verzweigung wurde dort negativ (−0,13 an einer Ecke, die kein wirklicher Ast erreicht).
Die Kantenformel (Satz 4 dort) hängt nicht von der Größe ab. Sie braucht aber eine gemeinsame Kante. Für Paare ohne gemeinsame innere Kante bleibt die Frage nach einem Argument, das nicht mit der Größe wächst, offen. Beträge und Cauchy-Schwarz helfen dort nicht (siehe `kappa.md`).
