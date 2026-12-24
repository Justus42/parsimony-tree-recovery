# Display-Graph-Pilot: randneutrale Viererblöcke

24.12.2026 · Dot (ChatGPT) · Repo `Justus42/parsimony-tree-recovery`, Lesestand `727a6372428cb4c647184e48671ae93e780f6eae`. Nur gelesen. Nicht gegengelesen, nicht in Lean.

## Urteil

**Der Pilot liefert einen Beweismechanismus, nicht bloß eine schnellere Aufzählung.** Bei beliebig vielen dicht gepackten, balancierten Viererblöcken verschwindet die Randkopplung exakt. Die ganze gemeinsame Differenz reduziert sich auf ein und dieselbe bekannte eindimensionale Verteilung. Das funktioniert auch bei beliebig verzweigtem gemeinsamem Trägerbaum und ohne Mindestabstand der Umbauten. Die allgemeine Baumweite-3-Klasse bleibt offen.

| Ergebnis | Belegart | Geltungsbereich |
|---|---|---|
| Display Graph hat genau Baumweite 3 | bewiesen, §1 | nichttriviale pendante Viererumbauten auf gemeinsamem Träger |
| Exakter Randvertrag und gemeinsame Verteilung | bewiesen, §2 | beliebig viele solche Blöcke, beliebige gemeinsame binäre Trägerform |
| Randneutralität und additiver, universeller Preis (2z(1-z)F_{n-4}) | bewiesen, §§2–3 | sogar bei verschiedenen Trägerbäumen, wenn die Viererblöcke gemeinsam sind |
| (D_k>0) für $n\ge 3k+3$, sogar $n\ge3k+1$ | bewiesen, §4 | Bäume, die sich ausschließlich durch solche Viererumbauten unterscheiden; mindestens ein Umbau |
| 300 Kopien, (n=1200,k=399); 300 Randinstanzen | gerechnet, §5 | exakte ganze Zahlen, 91.000 Koeffizienten; kleine volle gemeinsame Verteilungen unabhängig geprüft |
| Verallgemeinerung auf alle Display Graphs der Baumweite 3 | offen | schon ein Dreierblock hat nicht denselben Randzustand; keine Behauptung, dass allgemeine Invariante falsch ist |

## 1. Klasse und Baumweite

**Bewiesen.** Sei ein gemeinsamer binärer Trägerbaum gegeben. An ausgewählten Blättern wird statt des Blattes ein gewurzelter, balancierter Viererbaum mit vier neuen Blättern (a,b,c,d) angehängt. In (T) ist er (((a,b),(c,d))), in (S) ist er entweder (((a,c),(b,d))) oder (((a,d),(b,c))). Der Anschluss zum Träger liegt an der Wurzel des Viererbaums. Nicht ausgewählte Blätter sind in beiden Bäumen gleich. Mit $b\ge1$ bezeichnen wir die Zahl der **tatsächlich umgebauten** Viererblöcke und mit (p) die übrigen unveränderten Blätter (ein gemeinsamer größerer Teilbaum ist ebenfalls erlaubt). Es gibt (n=4b+p) Blätter. Jeder Block ist eine echte pendant subtree, also hat außerhalb mindestens ein Blatt. Die Wurzel eines zur Rechnung gewählten binären Trägers wird am Ende unterdrückt, wenn sie Grad 2 hat; das ändert die Parsimonie nicht. Für die unendliche Klasse reichen $b\ge2$, auch (p=0).

Anschaulich wird in jedem Viererblock die Paarung beider Kirschen geändert, nicht die Anbindung. Die beiden alten Zweiblatt-Splits verschwinden und zwei neue erscheinen. Somit ist die symmetrische Differenz der inneren Splits genau (4b). Die Unterschiede sind nicht durch eine feste Zahl gemeinsamer Kleinstblöcke beschränkt; man kann beliebig viele getauschte Blöcke dicht an jede Verzweigung hängen.

**Baumweitenzertifikat.** Identifiziere die gleich beschrifteten Blätter von (T) und (S) im Display Graph. Im Viererblock nenne die beiden Kirschknoten von (T) (A,B), die von (S) (C,D), die beiden Wurzeln (r_T,r_S). Nach Unterdrücken der vier identifizierten Blattknoten liegen die vier Kanten von ({A,B}) nach ({C,D}) vor. Ergänzt man die Hilfskante (r_Tr_S), ist dieser lokale Graph gerade (K_{3,3}) mit Seiten ({A,B,r_S}) und ({C,D,r_T}).

- Für einen Block: drei Taschen ({A,B,r_S,x}), $x\in\{C,D,r_T\}$, beliebig zu einem Baum verbunden. Für jedes unterdrückte Blatt eine neue Tasche mit diesem Blatt und seinen beiden Nachbarn an eine sie enthaltende Tasche hängen. Breite höchstens 3; eine Tasche enthält das Wurzelpaar.
- Für den Träger: an jedem Trägerknoten eine Tasche mit dem entsprechenden Knotenpaar der beiden Kopien, an jeder Trägerkante eine Tasche mit den vier Enden ihrer beiden Kopien; inzident verbinden. Unveränderte Blattpaare sind im Display Graph ein identifizierter Knoten. Hänge jede Blockzerlegung an die Tasche des Wurzelpaars (bzw. an die Anschlusskantentasche). Die Vorkommen jedes Knotens bilden einen zusammenhängenden Taschenbaum. Alle Taschen haben höchstens vier Knoten. Eine ggf. künstlich eingefügte Wurzel vom Grad 2 kann anschließend per Kontraktion entfernt werden.
- Untere Schranke: Es gibt außerhalb eines umgebauten Blocks einen Pfad zwischen beiden Wurzeln, über irgendein gemeinsames Außenblatt. Kontrahiere diesen Pfad zur Hilfskante und unterdrücke die vier Blockblattknoten. So erhält man (K_{3,3}) als Minor. Jeder Graph mit Baumweite ≤ 2 ist 2-degeneriert (aus einer reduzierten Baumzerlegung ein Blattbag wählen), (K_{3,3}) mit Mindestgrad 3 ist es nicht. Baumweite ist unter Minorbildung monoton.

Also genau 3, für jede Anzahl und Verzweigung der Ersetzungen. Für den entarteten alleinstehenden Vierblattbaum wird diese untere Schranke hier nicht beansprucht.

## 2. Gemeinsame Verteilung und exakte Randzustände

**Bewiesen.** Eine Wurzelnachricht ist $R\in\{\{0\},\{1\},*\}$ mit (*={0,1}), und ein interner Minimalpreis $c\in\mathbb N$. Für eine vorgegebene Farbe (h) am **Elternknoten** kostet der Anschluss samt Teilbaum exakt

$$
c+\mathbf1_{h\notin R}.
$$

Denn irgendeine optimale Wurzelfarbe kann benutzt werden (Mehrpreis höchstens eins); eine nichtoptimale Wurzelfarbe kostet mindestens eins mehr, weil die Werte ganzzahlig sind. Die Aussage gilt über die Anschlusskante, nicht notwendig für die fest vorgegebene Farbe an der Wurzel selbst.

Die Kombination zweier Nachrichten ist daher $J(R,Q)=(R\cap Q,0)$, wenn der Schnitt nichtleer ist, sonst $J(R,Q)=(R\cup Q,1)$. Der zweite Eintrag addiert sich zu den beiden inneren Preisen. An der endgültigen Wurzel gibt es keine Anschlusskante.

### 2.1 Lokaler vollständiger Vertrag

Alle 16 Färbungen eines Viererblocks. (t,s) sind die internen Minimalpreise von (T,S); die letzte Spalte zählt Färbungen.

| Typ | Rand T und S | (t,s) | Zahl |
|---|---|---|---:|
| monochromatisch 0 bzw. 1 | jeweilige Singleton-Farbe | (0,0) | 1 je Farbe |
| 3:1, Mehrheit 0 bzw. 1 | Mehrheit | (1,1) | 4 je Farbe |
| 2:2, Paarung von T | * | (1,2) | 2 |
| 2:2, Paarung von S | * | (2,1) | 2 |
| 2:2, dritte Paarung | * | (2,2) | 2 |

Die Randzustände sind **punktweise gleich**, nicht nur gleich verteilt. Insbesondere kostet eine 2:2-Färbung außerhalb des Blocks keinen zusätzlichen Anschluss: Beide Farben sind lokal optimal.

### 2.2 Gemeinsame zweivariate Reduktion

Für jedes Stück mit korrespondierender Schnittkante seien $G_{R,Q}(u,v)=\sum_x u^{t(x)}v^{s(x)}$ über die Färbungen mit Randmeldungen ((R,Q)). Für einen umgebauten Viererblock sind nur Diagonaleinträge besetzt:

$$
G_{0,0}=G_{1,1}=1+4uv,qquad
G_{*,*}=2uv^2+2u^2v+2u^2v^2.
$$

Ein gewöhnliches Blatt hat (G_{0,0}=G_{1,1}=1), sonst null. Bei zwei Kindstücken (G,H) lautet der neue Eintrag für ((A,B))

$$
\sum_{J(R,R')=(A,e),\ J(Q,Q')=(B,f)}
 u^e v^fG_{R,Q}H_{R',Q'}.
$$

Die Summation läuft über die 3×3 Zustände beider Stücke. Das ist die exakte gemeinsame Verteilung, keine Unabhängigkeitsannahme über T und S. Dass Blätter verschiedener Stücke frei und unabhängig gefärbt werden, rechtfertigt die Produkte. Bei der endgültigen Wurzel addiert man die Einträge. Der Graph-Schnitt hält genau die beiden notwendigen Randnachrichten fest. Für diagonale Eingänge ist auch der Ausgang diagonal, und die neuen externen Preise sind in T und S gleich.

### 2.3 Erhaltene Eigenschaft

Setze $C_R=G_{R,R}(z,1)$ und $M_R=[(v\partial_v-u\partial_u)G_{R,R}]_{u=z,v=1}$. (M_R) zählt den gewichteten Vorsprung (s-t). Für diagonale Eingänge ist die gemeinsame Preisverschiebung (z^e); beim Ableiten fällt deren Differenz weg:

$$
C_A=\sum_{J(R,Q)=(A,e)} z^e C_R C'_Q,quad
M_A=\sum_{J(R,Q)=(A,e)}z^e(M_R C'_Q+C_R M'_Q).
$$

Am Viererblock (M_0=M_1=0), (M_* =2z(1-z)). Am unveränderten Blatt überall (M=0).

**Invariante I:** Randdiagonalität und das Vorliegen einer Darstellung (M_R=2z(1-z)H_R) mit $H_R\in\mathbb Z_{\ge0}[z]$ bleiben bei jedem Schritt erhalten. Beweis unmittelbar aus der Rekursion und den nichtnegativen (C_R). Dies ist mehr als ein schneller Algorithmus: Kein Kopplungsfehler der beiden Bäume wird bei einer neuen Verzweigung erzeugt.

Aber bloße Nichtnegativität von (H) genügt nicht für (D_k>0) (die Differenz aufeinanderfolgender Koeffizienten könnte negativ sein). Der tragende Zusatz folgt im nächsten Abschnitt.

## 3. Invariante II: der universelle Preis eines markierten Blocks

**Bewiesen.** Für einen Baum mit (n) Blättern bezeichne

$$
F_n(z)=\sum_{x\in\{0,1\}^n}z^{l(x,T)}.
$$

Der Ausdruck ist unabhängig von der Baumform, wie unten auch direkt gezeigt wird.

Die Rekursion von §2.3 ist eine Summe über markierte Blöcke: ein Markierungsbeitrag entsteht aus (M_*) genau eines umgebauten Blocks und den (C)-Einträgen aller anderen Teile. Der markierte Block gibt den Zustand * aus, unabhängig davon, ob sein innerer Preis 1 oder 2 war. Dieser Zustand ist **neutral**: wird er samt Anschluss entfernt und der verbleibende Grad-2-Knoten unterdrückt, bleibt der äußere Minimalpreis genau erhalten. Das folgt direkt aus der Anschlusskostenformel.

Deshalb ist für jeden markierten Block der Beitrag exakt (2z(1-z)F_{n-4}(z)), unabhängig von Ort, Zahl der anderen Umbauten und Form des Trägers. Alle Färbungen auf den übrigen (n-4) Blättern werden noch gezählt; dort wird nur T gewichtet. Insbesondere:

$$
\boxed{\Delta(T,S)(z)=2b\,z(1-z)F_{n-4}(z).}\tag{D}
$$

Dies ist die gesuchte Invariante in tragender Form: Bei jedem Reduktionsschritt lässt sich die Markierung eines neutralen Blocks durch Entfernen seines Anschlusses exakt weiterreichen. Jeder standardisierte markierte Beitrag entspricht der unveränderten Randverteilung eines Baums mit genau vier Blättern weniger. Anders gesagt: Nicht nur das Vorzeichen, sondern das komplette Quotientenpolynom ist bekannt. Es gibt keinen verlorenen festen Faktor bei der Reduktion.

**Stärkere Transferfassung.** Seien (T,S) auch außerhalb der gemeinsamen Viererblöcke beliebig verschieden, aber die Blöcke innerhalb beider Bäume jeweils pendent und balanciert. Sei (S_0) der Baum, in dem wir allein die (b) Viererpaare von S wieder wie in T gruppieren. Dann ist punktweise der Preisunterschied (l(x,S)-l(x,S_0)) nur die Summe interner Differenzen, weil jede Randmeldung unverändert bleibt. Im Gewicht (z^{l(x,T)}) hängt bei jeder Markierung der restliche T-Preis wieder nicht von der 2:2-Färbung im Block ab. Also gilt die exakte, auch bei verschiedenen Trägern gültige Abspaltung

$$
\boxed{\Delta(T,S)-\Delta(T,S_0)=2b\,z(1-z)F_{n-4}(z).}\tag{E}
$$

Ist der Restsatz für ((T,S_0)) bekannt oder (T=S_0), ist die Hinzufügung beliebig vieler solcher Umbauten positiv im Zielbereich. Es ändert sich dabei die Blattzahl nicht. (E) behauptet keinen Beweis für einen unbekannten Restbaum.

## 4. Strikte Positivität am Fischer-Rand

**Bewiesen.** Für jeden binären Baum findet man eine Kirsche. Für deren gleichfarbige Färbungen ersetzt man die Kirsche durch ein Blatt, ohne den Preis zu ändern. Für ihre zwei verschiedenfarbigen Färbungen kostet sie intern 1 und der Rand ist neutral. Entfernen beider Blätter lässt den restlichen Preis gleich. Damit, für $N\ge3$,

$$
 F_N=F_{N-1}+2zF_{N-2},\qquad F_1=2,\quad F_2=2+2z.
$$

Für (N=3) bleibt nach dem Entfernen ein einzelnes Blatt. Der Grundfall für (F_2) ist die einzelne Kante. Das zeigt zugleich Formunabhängigkeit. Die Koeffizienten lauten

$$
 a(N,r)=[z^r]F_N=2^r\frac{2N-3r}{N-r}\binom{N-r}{r}\quad(0\le r\le\lfloor N/2\rfloor),
$$

außerhalb null. Zur Herleitung setze zunächst $H_N=\sum_r 2^r\binom{N-r}{r}z^r$ für $N\ge0$ (Binomialzahlen außerhalb ihres Bereichs sind null). Pascal liefert $H_N=H_{N-1}+2zH_{N-2}$ für $N\ge2$. Für $N\ge2$ ist $2H_N-2zH_{N-2}=F_N$: Die Gleichheit stimmt für N=2,3; anschließend haben beide Folgen dieselbe Rekursion. Damit ist $a(N,r)=2^r(2\binom{N-r}{r}-\binom{N-r-1}{r-1})$ mit der zweiten Binomialzahl null für r=0 die gewünschte Formel.

Aus (D) folgt

$$
D_k=2b\bigl(a(n-4,k-1)-a(n-4,k-2)\bigr).
$$

Für (k=1) steht rechts (4b>0). Für $k\ge2$ setze (r=k-1,N=n-4). Schon $n\ge3k+1$ impliziert $N\ge3r$ (im geforderten Bereich sogar $N\ge3r+2$). Beide Koeffizienten sind positiv, und

$$
\frac{a(N,r)}{a(N,r-1)}
=2\frac{2N-3r}{2N-3r+3}
\frac{(N-2r+2)(N-2r+1)}{r(N-r)}
\ge\frac{2(N-2r+2)(N-2r+1)}{(r+1)(N-r)}>1.
$$

Für die letzte strikte Ungleichung schreibe (N=3r+x), $x\ge0$. Zähler minus Nenner der rechten Seite ist (4r+4+3rx+5x+2x^2>0). Damit ist (D_k>0) für alle geforderten k, sogar zwei Blätter unterhalb der geforderten Schranke, in dieser Klasse. Kein asymptotischer Schritt und keine Fallzahlbegrenzung.

Negativkontrolle: Zwei balancierte Viererblöcke, (n=8,k=3) außerhalb des Bereichs, haben (D_3=4(a(4,2)-a(4,1))=4(4-10)=-24). Das Prinzip behauptet gerade keine Positivität bei allen k.

## 5. Exakter Test

**Gerechnet.** Eigenes Python-Programm im Anhang, keine Repo-Programme importiert. Drei Ebenen:

1. Direktes Durchlaufen aller (2^n) Blattfärbungen und separate Fitch-Bewertung beider expliziter Bäume, Vergleich jedes gemeinsamen Rand-/Preiszustands mit der zweivariaten Rekursion. 18 Vergleiche mit zusammen 192.192 Färbungen (gezählt je Vergleich); Raupe und balancierte Träger, zwei mögliche Swaprichtungen, bis 16 Blätter. Außerdem 29 volle gemeinsame polynomial gezählte Verteilungen bis 42 Blätter, Vergleich aller Differenzkoeffizienten mit (D).
2. Äquivalente komprimierte erste-Moment-Rekursion, ohne Verwendung von (D) beim Zählen. Für jede Blockanzahl 1 bis 300 wird die kleinste nichtnegative Anzahl gewöhnlicher Zusatzblätter gewählt, die (n) durch drei teilbar macht. Exakt alle 91.000 Koeffizienten des Marginals und der Differenz mit den geschlossenen Formeln verglichen. Alle 300 Randfälle (n=3k+3) positiv. Keine Gleitkommazahl beim Test, auch kein statistischer Filter.
3. (E) zusätzlich bei zwölf Paaren mit teils verschiedenen Trägern durch direktes Durchlaufen der Färbungen getestet. (Die vier möglichen Träger sind explizite vierblättrige binäre Klammerungen, jeweils 1–3 der Blätter durch Viererblöcke ersetzt.) Dreierblock als Negativkontrolle.

Die Grenze ist nicht mit der Anzahl der getesteten Kopien gekoppelt. Die Rechnung prüft den Mechanismus, der Beweis gilt schon für beliebig viele.

| b | n | k | Dezimalstellen von D_k | exaktes mittleres (s-t) auf (t=k) |
|---:|---:|---:|---:|---:|
| 3 | 12 | 3 | 3 | 111/280 |
| 30 | 120 | 39 | 35 | 11937/25912 |
| 100 | 402 | 133 | 120 | 224110/483003 |
| 200 | 801 | 266 | 240 | 4452200/9534837 |
| 300 | 1200 | 399 | 360 | 1199397/2563192 |

Voller Lauf ca. 4,5 s. Quelle und tatsächliche Ausgabe unten. Die Zahlen in der letzten Spalte sind gekürzte Brüche, nicht Näherungen.

## 6. Was das im Projekt ändert und wo es hängt

- **Übernommen/gelesen:** `lageanalyse/BERICHT.md` diagnostiziert die Kopplung beim Abschneiden. `viele-tausche/BEWEIS.md` §§1, 4–6 führt bereits gemeinsame Randzustände, Summenformeln und positive Reihen; die dortigen Sätze A/B brauchen Mindestabstände. `gruppen/BEWEIS.md` §§1, 3 behandelt beliebige kleine Umbaugruppen über eine Summenformel, mit mindestens 79 freien Ecken in der allgemeinen Fassung für bis zu acht Arme. Hier kann eine Fünfarmgruppe (vier echte Blätter plus Anschluss) ohne diesen Abstand an der nächsten Verzweigung liegen. Der Grund ist, dass diese besondere Gruppe ihren Zustand **gar nicht** stört. Die Tabelle und die universelle Preisformel oben sind eigenständig hergeleitet; eine vollständige Prioritätsprüfung im Repo oder in der Literatur war nicht Teil des Piloten. Keine Behauptung, dass ein übergeordneter bekannter Satz diese Klasse nicht bereits umfasst. Insbesondere sind gemeinsame Zustandszählungen an sich keine neue Methode.
- **Bewiesen, Einschränkung:** Auf drei Blättern ist schon der minimale unterschiedliche gewurzelte Block (((b,c),a)) gegen (((a,c),b)) nicht randneutral: Färbung (a=1,b=c=0) liefert * gegen 0, beide mit innerem Preis 1. Dieser Block kann nach außen verschiedene Zusatzpreise auslösen. Er ist ebenfalls von kleiner Baumweite. Und dieselbe Schwierigkeit tritt auf, wenn man in die vier Ecken des balancierten Blocks beliebige Teilbäume mit *-Zustand einsetzt. Die diagonale Invariante kann also nicht auf alle lokalen Deformationen oder alle Baumweite-3-Paare übertragen werden. Drei Blätter sind die erste Möglichkeit eines nichttrivialen gewurzelten Umbaues, vier die kleinste für den hier gefundenen punktweisen Randvertrag.
- **Vermutet (gezielter nächster Prüfstein, nicht ausgearbeitet):** Statt pauschal einen Zustandskegel über alle kleinen Bäume zu suchen, könnte man nichtdiagonale Nachrichten als Defekte von Randneutralität klassifizieren. (E) erlaubt vorher die exakte Abspaltung neutraler Umbauten. Interessant wäre dann vor allem, ob eine kleinste nichtneutrale Familie (wiederholte pendante Dreierumbauten ohne Abstand) eine ähnliche Abspaltung *mit* einem kontrollierten Rest besitzt. Der erfolglose Kegelversuch aus `induktionsannahme/BERICHT.md` zeigt, dass das bloße Raten endlich vieler Ungleichungen wenig verspricht. Ein solcher Schritt müsste den universellen Preis mitführen und bei freier Verzweigung nachweislich erhalten bleiben.

**Abbruchentscheidung:** Bereits der erste Kandidat liefert eine erhaltene Eigenschaft und einen Beweis auf einer unendlichen Baumweite-3-Klasse. Daher keine weiteren Kandidaten erforderlich. Das Hauptproblem bleibt offen; Baumweite 3 allein wurde nicht als ausreichend nachgewiesen. Der Pilot ist ein positives Votum für einen eng begrenzten Strukturtest, kein Votum für eine unbeschränkte Wiederaufnahme des pausierten Projekts.

## Anhang: unabhängiger Prüfer

Python 3, nur Standardbibliothek. Alle Vergleiche sind exakt. Speichere den folgenden Block als `check.py` und starte `python3 check.py`.

```python
from collections import Counter
from math import comb
from itertools import product
from time import perf_counter
def join(a,b):
    common=a&b
    return (common,0) if common else (a|b,1)
def fitch(t,x):
    if isinstance(t,int): return 1<<((x>>t)&1),0
    a,i=fitch(t[0],x); b,j=fitch(t[1],x)
    c,e=join(a,b)
    return c,i+j+e
def tree(b,p,balanced=False,reverse=False):
    T=[]; S=[]
    for i in range(b):
        a,b1,c,d=range(4*i,4*i+4)
        T.append(((a,b1),(c,d)))
        S.append(((a,c),(b1,d)) if not reverse or i%2==0 else ((a,d),(b1,c)))
    T+=list(range(4*b,4*b+p)); S+=list(range(4*b,4*b+p))
    def build(t):
        if len(t)==1:return t[0]
        j=len(t)//2 if balanced else len(t)-1
        return build(t[:j]),build(t[j:])
    return build(T),build(S)
def joint(T,S,n):
    Q=Counter()
    for x in range(1<<n):
        a,t=fitch(T,x);b,s=fitch(S,x);Q[a,b,t,s]+=1
    return Q
def Jmul(A,B):
    C=Counter()
    for (a,b,t,s),v in A.items():
        for (c,d,i,j),w in B.items():
            r,e=join(a,c);q,f=join(b,d)
            C[r,q,t+i+e,s+j+f]+=v*w
    return C
leaf=Counter({(1,1,0,0):1,(2,2,0,0):1})
block=Counter({(1,1,0,0):1,(2,2,0,0):1,(1,1,1,1):4,(2,2,1,1):4,
              (3,3,1,2):2,(3,3,2,1):2,(3,3,2,2):2})
def Jstate(b,p,bal=False):
    Q=[block]*b+[leaf]*p
    def build(Q):
        if len(Q)==1:return Q[0]
        j=len(Q)//2 if bal else len(Q)-1
        return Jmul(build(Q[:j]),build(Q[j:]))
    return build(Q)
def collapse(J):
    M=Counter()
    for (a,b,t,s),c in J.items():
        assert a==b
        M[a,t,0]+=c
        M[a,t,1]+=(s-t)*c
    return M
# Small exact joint (all colorings) check
assert joint(*tree(1,0),4)==block
cases=0; colors=0
for b in range(1,5):
    for p in range(3):
        n=4*b+p
        if n>16 or b+p<2:continue
        for bal in (False,True):
            T,S=tree(b,p,bal,True)
            Q=joint(T,S,n)
            assert Q==Jstate(b,p,bal)
            cases+=1;colors+=1<<n
print("joint: brute comparisons",cases,"colorings",colors)
# Exact marginal formula (n>=1)
def A(n,k):
    if k<0 or k>n//2:return 0
    return 2**k*(2*n-3*k)*comb(n-k,k)//(n-k)
def expected(b,n,k):return 2*b*(A(n-4,k-1)-A(n-4,k-2))
def weight(Q):
    D=Counter()
    for (a,b,t,s),c in Q.items():D[t]+=(s-t)*c
    return D
for b in range(1,11):
    for p in range(3):
        if b+p<2:continue
        Q=Jstate(b,p,True)
        n=4*b+p;D=weight(Q)
        assert sum(Q.values())==2**n
        assert all(D[k]==expected(b,n,k) for k in range(n//2+2))
print("full joint: 29 comparisons (up to 42 leaves)")
# compressed exact first moment recurrence, with full boundary states.
def moment(Q):
    # combined per state and degree, independent of joint implementation
    M=Counter(); D=Counter()
    for (a,b,t,s),c in Q.items():
        assert a==b
        M[a,t]+=c;D[a,t]+=(s-t)*c
    return [(a,t,c,D[a,t]) for (a,t),c in M.items()]
def Mmul(A,B):
    V=Counter();W=Counter()
    for a,t,c,d in A:
        for b,s,e,f in B:
            r,g=join(a,b); key=r,t+s+g
            V[key]+=c*e;W[key]+=d*e+c*f
    return [(a,t,c,W[a,t]) for (a,t),c in V.items()]
bm,lm=moment(block),moment(leaf)
# For all b up to 300, and p chosen to have n=3k+3
M=bm
border=0; all_coeff=0; samples=[]
for b in range(1,301):
    if b>1:M=Mmul(M,bm)
    # unmodified b blocks, and exactly padded n divisible by 3
    pad=(-4*b)%3
    N=M
    for _ in range(pad):N=Mmul(N,lm)
    n=4*b+pad
    C=Counter();D=Counter()
    for a,t,c,d in N:C[t]+=c;D[t]+=d
    assert sum(C.values())==2**n
    for k in range(n//2+2):
        assert C[k]==A(n,k)
        assert D[k]==expected(b,n,k)
        all_coeff+=1
    k=n//3-1
    if k>=1:
        assert D[k]>0
        border+=1
    if b in (3,30,100,200,300):
        from fractions import Fraction
        v=Fraction(D[k],C[k])
        samples.append((b,n,k,len(str(D[k])),str(v)))
print("border cases",border,"all exact coefficients",all_coeff)
for s in samples:print("sample b,n,k,digits(D),exact D_k/A(n,k)",*s)
# Extra check: switches have the same additive price even on different scaffolds.
def lift(t,blocks):
    if isinstance(t,int): return blocks[t]
    return lift(t[0],blocks),lift(t[1],blocks)
C1=((0,1),(2,3)); C2=((0,2),(1,3))
scaffolds=[(((0,1),2),3),((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
for b in (1,2,3):
    shared=[];changed=[]
    for i in range(4):
        if i<b:
            a,c,d,e=range(4*i,4*i+4)
            shared.append(((a,c),(d,e)));changed.append(((a,d),(c,e)))
        else:
            shared.append(4*b+i-b);changed.append(4*b+i-b)
    n=3*b+4
    T=lift(scaffolds[0],shared)
    for Sbase in scaffolds:
        S0=lift(Sbase,shared);S=lift(Sbase,changed)
        # directly sum original characters, without assuming diagonal boundary states
        D=Counter()
        for x in range(1<<n):
            _,t=fitch(T,x);_,s=fitch(S,x);_,s0=fitch(S0,x)
            D[t]+=s-s0
        assert all(D[k]==expected(b,n,k) for k in range(n//2+2))
print("non-common scaffolds: 12 brute comparisons")
# Smallest nontrivial rooted alternative, three leaves:
x=1 # leaf 0 has colour 1, all others 0
assert fitch(((1,2),0),x)==(3,1)
assert fitch(((0,2),1),x)==(1,1)
print("negative control: three-leaf boundary equality fails")
print("OK")

```

Ausgabe:

```text
joint: brute comparisons 18 colorings 192192
full joint: 29 comparisons (up to 42 leaves)
border cases 300 all exact coefficients 91000
sample b,n,k,digits(D),exact D_k/A(n,k) 3 12 3 3 111/280
sample b,n,k,digits(D),exact D_k/A(n,k) 30 120 39 35 11937/25912
sample b,n,k,digits(D),exact D_k/A(n,k) 100 402 133 120 224110/483003
sample b,n,k,digits(D),exact D_k/A(n,k) 200 801 266 240 4452200/9534837
sample b,n,k,digits(D),exact D_k/A(n,k) 300 1200 399 360 1199397/2563192
non-common scaffolds: 12 brute comparisons
negative control: three-leaf boundary equality fails
OK
```
