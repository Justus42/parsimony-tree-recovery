# Fischer-Vermutung: drei Angriffe auf die Schwelle 3k+3

Dot (ChatGPT), 23.12.2026. Nur gelesen; keine Änderung im Repo.

## Urteil zuerst

**Die Vermutung bleibt offen. Alle drei untersuchten hinreichenden Verschärfungen sind falsch.** Ich breche entsprechend der Vorgabe ab. Der dritte Versuch ist der informativste: Seine beiden getrennten Flussungleichungen hielten in über 12.000 Paarvergleichen mit 10 bis 33 Blättern, scheitern aber für eine explizite Familie mit 192 Blättern und genau dem kritischen k=63. Die Fischer-Ungleichung selbst ist für diesen Zeugen strikt positiv.

| Idee | Urteil | Belegart und Geltungsbereich |
|---|---|---|
| 1. Binomialbasis für die kumulierte Differenz | falsch | gerechneter und algebraisch nachprüfbarer Zeuge mit n=10, schon NNI |
| 2. Normierung des bedingten Vorsprungs durch den Blätterschlupf | falsch | exakter NNI-Zeuge mit n=25, k=7 |
| 3. Zwei gewichtete Schwellenflüsse statt einer vorzeichenwechselnden Summe | falsch als getrennte Monotonie; kein Gegenbeispiel zur Hauptvermutung | Flussidentität bewiesen; exakter Zeuge mit n=192, k=63, zwei Packungen und unabhängige Kleinbaumkontrolle |

**Lesestand.** [Justus42/parsimony-tree-recovery, Commit 02235606406af8764d9c33c60bfada9c9489ae53](https://github.com/Justus42/parsimony-tree-recovery/tree/02235606406af8764d9c33c60bfada9c9489ae53). Zunächst eigene Überlegungen zur gemeinsamen Score-Verteilung und zu einer positiven Koeffizientenbasis; danach Abgleich mit `lageanalyse/BERICHT.md` und relevanten Einträgen in `versuche/`, insbesondere `lemma-h-verschaerfungen.md`, `rand-3k3.md`, `ordnungsprinzip.md`, `methodentransfer.md`, `m-stern.md`, `nachbarweg.md` und `dreierschritt.md`. Lemma H ist dort schon bekannt. Der neue Versuch ist nicht die Nichtnegativität von H, sondern seine getrennte, zentrierte Flussbilanz. Eine Aussage über Publikationsneuheit ist nicht beabsichtigt. Keine Lean-Ausführung.

## Notation und Rechenprinzip

Für alle vollständigen binären Blattfärbungen (beide komplementären Färbungen werden mitgezählt) seien t=l(x,T), s=l(x,S),

    N_ij = #{x : t=i, s=j},
    c_i = Σ_j N_ij = Σ_j N_ji,
    D_i = Σ_j (j-i) N_ij,
    H_i = Σ_{a≤i} D_a.

Die Gleichheit der Marginalverteilungen ist Auftragseingang. D_i ist die gesuchte Größe. Δ(z)=Σ_i D_i z^i=(1-z)H(z) mit H(z)=Σ_i H_i z^i. H_i ≥ 0 (bekanntes Lemma H; erneute unmittelbare Herleitung im dritten Angriff). Außerdem ist D_1>0 bei T≠S: Jede auf T genau einmal wechselnde Färbung ist eine Kantenspaltung von T. Keine dieser nichtkonstanten Färbungen hat auf S Score 0. Mindestens eine innere Kantenspaltung von T fehlt in S und hat auf S Score ≥2.

Gerechnet wurden **ganze gemeinsame Score-Verteilungen**, nicht Stichproben einzelner Färbungen. Eine Zufallsauswahl betraf nur die Baumformen bzw. Umbauten. Wo n größer war, wurden gemeinsame Teilbäume über Fitch-Wurzelmenge und innere Kosten zusammengefasst. Das ist eine exakte Summation über alle 2^n Färbungen des jeweiligen Paars.

## 1. Positiver Binomialkegel

**Idee (vermutet, dann widerlegt).** H(z)/z in einer festen Basis schreiben, deren einzelne Elemente bis zur benötigten Stelle zunächst ansteigen. Setze b=⌊n/2⌋−2. Das Polynom H(z)/z hat Grad ≤b (die Gesamtverteilung gibt Δ(1)=0). Der Ansatz war

    H(z)/z = Σ_{j=0}^b a_j z^j (1+2z)^(b-j),    alle a_j≥0.       (1)

Das ist eine eindeutige Dreiecksentwicklung. Solche Kegel sind an sich keine neue Idee gegenüber dem Repo (vgl. `nachbarweg.md`, `lean-j-stern-gleich.md`); (1) ist die konkrete, größenhomogene Fassung meines ersten Versuchs.

**Warum das hinreichen würde (bewiesen).** Schreibe für einen Summanden m=b−j, r=k−1−j. Der Beitrag zu D_k ist

    a_j (2^r C(m,r) − 2^(r−1) C(m,r−1)).

Fehlende Koeffizienten werden als Null gelesen. Für r≥1 und r≤m ist er nichtnegativ, wenn 3r≤2m+2; für r=0 ist er a_j, für r<0 Null. Bei n≥3k+3 gilt sogar die strenge Ungleichung in den relevanten Fällen. Insbesondere trägt j=0 strikt bei, denn a_0=H_1=D_1>0. Also würde (1) unmittelbar die ganze Vermutung liefern, ohne Abschneiden von Blättern.

**Zeuge (gerechnet, auch direkt nachrechenbar).** Vier gemeinsame Wurzelblöcke der Größen (4,2,1,3), insgesamt n=10. T verbindet 01|23, S 02|13. Die Teilbäume dürfen Raupen sein. Es ergibt sich

    H=2z+12z²+16z³,
    H/z=2(1+2z)^3 − 8z²(1+2z).
    (a_0,a_1,a_2,a_3)=(2,0,−8,0).

Damit fällt (1) bereits an einem Nachbarpaar. Der Koeffizient D_2=10 ist positiv.

**Rechenkontrolle.** Bei NNI sind die beiden Gesamtkosten verschieden genau für die vier eindeutig gefärbten Blockwurzelmengen, die eine der beiden Quartettaufteilungen darstellen. Sobald mindestens eine Blockwurzel zweideutig ist, gibt es höchstens drei vorgeschriebene Wurzelfarben; beide Anordnungen haben denselben minimalen äußeren Preis. Bezeichnet X_a(z) das Polynom einer vorgeschriebenen eindeutigen Farbe eines Wurzelblocks mit a Blättern, folgt H(z)=2z∏ X_a(z). Der Prüfer berechnet dies und daneben die gemeinsame Score-Tabelle durch vollständige Kombination der vier Blockzustände. Die Ergebnisse stimmen überein.

**Urteil:** aufgegeben. Das Problem ist nicht ein zu knappes Vorzeichen bei einer komplizierten Paarform, sondern die fehlende Kegelzugehörigkeit schon für einen einzelnen NNI.

## 2. Normierung am wahren Blätterschlupf

**Idee (vermutet, dann widerlegt).** Statt der bereits im Repo widerlegten Konkavität des bedingten Vorsprungs betrachte

    g_k = D_k / (c_k (n−3k−2))            (n≥3k+3).

Der Nenner enthält exakt den positiven ganzzahligen Schlupf zur Grenze n=3k+2. Ich testete, ob g_k innerhalb desselben Paars nicht fällt, solange der Nenner positiv ist. Das hätte die Induktion über verschiedene Bäume vollständig vermieden: aus g_1>0 und g_k≥g_(k−1) folgte Fischer.

**Zeuge (gerechnet).** NNI mit vier gemeinsam identischen Teilbäumen der Größen (4,2,2,17), n=25, T 01|23, S 02|13. Für k=6,7 erhält man:

| k | D_k | c_k | n−3k−2 | g_k |
|---|---:|---:|---:|---:|
| 6 | 58784 | 2924544 | 5 | 1837/456960 |
| 7 | 52224 | 6562816 | 2 | 3/754 |

g_7<g_6: äquivalent 763656929280 < 771577151488 (kreuzmultipliziert in der nicht gekürzten Darstellung). Beide Werte sind positiv. Beide k liegen im geforderten Bereich. Insbesondere bei n=25 und k=7 ist n≥24.

Auch hier stimmen Produktformel und vollständige, gewichtete Blockzählung überein. Das ist ein sauberer Gegenbeleg ohne Gleitkomma.

**Urteil:** aufgegeben. Schon die lokalsten zulässigen Baumveränderungen können die gewünschte Schlupfnormierung knapp verletzen. Eine zusätzliche Verlustkonstante zu raten, wäre lediglich eine neue Vermutung zur selben Stelle, ohne ein Strukturargument.

## 3. Zentrierte Schwellenflüsse, und warum sie erst spät scheitern

**Idee.** Der direkte Vergleich einer Zeile von N enthält negative und positive Differenzen. Die Gleichheit der Marginalverteilungen ermöglicht eine Zerlegung in zwei nichtnegative, gerichtete Flüsse über eine Schwelle. Anders als bei der Kirschinduktion werden keine Bäume verkleinert.

Setze

    A_k = Σ_{i≤k<j} (2j−2k−1) N_ij,
    B_k = Σ_{j≤k<i} (2k+1−2j) N_ij.

**Identität (bewiesen).** H_k=(A_k+B_k)/2. Denn mit m=k+1/2 gilt

    H_k = Σ_{i≤k,j} (j−m) N_ij − Σ_{i≤k} (i−m)c_i
        = Σ_{i≤k,j} (j−m) N_ij − Σ_{j≤k,i} (j−m)N_ij
        = Σ_{i≤k<j} (j−m)N_ij + Σ_{j≤k<i} (m−j)N_ij.

Damit ist H_k≥0 und, insbesondere,

    2D_k = (A_k−A_(k−1)) + (B_k−B_(k−1)).       (2)

Dieses Argument benutzt nur die gemeinsame Verteilung und genau dieselbe Information wie das bekannte Lemma H für die Nichtnegativität. Neu im Versuch ist, **beide zentrierten Flüsse getrennt monoton** zu machen. Falls beide Zuwächse nichtnegativ sind und mindestens einer strikt positiv ist, folgt Fischer. Bei einem NNI mit |t−s|≤1 gilt A_k=B_k=H_k; die Teilung ist dort also verlustfrei.

### 3.1 Exakte Frühprüfung

Alle Größen sind ganze Zahlen. Die Quotienten min(ΔA,ΔB)/D wurden mit rationaler Arithmetik verglichen. Kein Gegenbeispiel zur verlangten getrennten strengen Positivität in den folgenden Läufen:

| Lauf | Blattzahlen | Zahl der ausgewerteten, nichttrivialen Paarbesuche | Bemerkung |
|---|---|---:|---|
| Starter | jedes n=10,…,33 | 703 | Zufallsformen, Raupen, Blattvertauschungen, NNI; alle zulässigen k |
| gezielte Minimierung | 12,15,…,33 | 4759 | Mutationen, alle zulässigen k |
| gezielte Minimierung nur am Rand | 12,15,…,33 | 7145 | k=(n−3)/3 |
| große Kirschblöcke | 10,12,15,18,21,24,27,30,32,33 | 29 | bis 16 Kirschen und ein Einzelblatt, alle k; ein identisches Paar ausgelassen |
| große Kirschblöcke, weitere Rand-Suche | 30,33 | 96 | beide Reihenfolgen T,S; genau der Rand |

Summe: **12732 Paarbesuche**, nicht notwendigerweise verschiedene Paare. Dies ist keine vollständige Aufzählung aller Baumformen oder Labelkombinationen. Die Starter-Paare bis n=14 wurden zusätzlich stichprobenartig mit direkter Aufzählung verglichen. Die große Kirschprüfung zählt bei n=33 bis zu 2·3^16 Wurzelzustände mit ihrer exakten Multiplizität, ohne Färbungen wegzuwerfen.

Für die gezielte, auf den Rand beschränkte Suche mit bis zu zehn gemeinsamen Blöcken waren die kleinsten Quotienten ungefähr 0,81955 (n=12), 0,698997 (n=15), 0,61877 (n=18), 0,72189 (n=21), 0,78330 (n=24), 0,79145 (n=27), 0,82015 (n=30), 0,83194 (n=33). In der zusätzlichen Rand-Suche mit bis zu 17 Blöcken lagen die Minima bei 635783/938903 (n=30) und 6905335/10404967 (n=33). Die exakten Brüche befinden sich in den Ausgaben.

### 3.2 Der Gegenangriff: viele kleine Änderungen auf einmal

Schon die Frühprüfungen hätten hier ein falsches Gefühl von Sicherheit vermittelt. Ich baute daher Paare mit vielen Kopien eines kleinen, aber nicht mit T identischen lokalen Baums. Es sind **keine** identischen gemeinsamen Blöcke: jeder lokale T-Block wird mit einem anders angeordneten S-Block verglichen. Nur ihre darüberliegende Skelettstruktur ist gemeinsam.

Definition des Zeugen (vollständig und deterministisch):

- Eine gewurzelte Raupe C(a_0,…,a_7) ist die verschachtelte Klammerung (((a_0,a_1),a_2),…,a_7).
- Lokale T- und S-Raupen haben Blattordnungen
  `[0,1,2,3,4,5,6,7]` bzw. `[1,7,2,5,3,0,4,6]`.
- Erzeuge 24 Kopien mit disjunkten Blättern; in Kopie j wird zu jedem Label 8j addiert.
- Verbinde diese Kopien in **beiden** Bäumen mit demselben gewurzelten Skelett: Teile eine Liste von r Kopien rekursiv in die ersten ⌊r/2⌋ und die restlichen ⌈r/2⌉ Kopien, und verbinde die beiden Teilwurzeln. Für r=1 bleibt die Blockwurzel.
- Entferne den obersten Knoten vom Grad zwei, indem seine zwei Kanten durch eine Kante ersetzt werden. Das ändert die minimale Score-Summe nicht. Alle anderen inneren Knoten des resultierenden ungewurzelten Baums haben Grad drei. Es sind n=192 beschriftete Blätter. T≠S, da z.B. die inneren Splits einer lokalen Raupe unterschiedlich sind.

Das Skelett lässt eine exakte gemeinsame Fitch-Rekursion zu. Für jeden Teilbaum wird die Tabelle

    F[a,b;i,j] = Anzahl der Färbungen mit
        Wurzelmenge a in T, b in S und Scores i,j

geführt. Die zwei Kinder sind disjunkt; multipliziere ihre Zählwerte und falte die beiden Score-Koordinaten. Pro Komponente getrennt addiert man 1 genau dann, wenn die beiden Fitch-Wurzelmengen disjunkt sind; der neue Zustand ist ihr Schnitt, falls nichtleer, sonst ihre Vereinigung. Dies ist Fitch und benötigt kein Näherungsverfahren.

Es folgt bei **k=63**, also n=3k+3 genau:

```
A_63 − A_62 =
-27630661440948216584125905767259293984154899608665229632
B_63 − B_62 =
 756169063475453103186107163059841708903913129152211039296
D_63 =
 364269201017252443300990628646291207459879114771772904832
```

Der erste Fluss verliert, und zwar um rund 7,585 % von D_63, während der zweite den Verlust überkompensiert. Gleichung (2) stimmt exakt. Die Hauptvermutung ist an diesem Paar positiv.

### 3.3 Genauigkeit und Kontrolllauf

Der beigefügte Prüfer codiert das bivariate Zählpolynom einer Zustandspaarung als nichtnegative ganze Zahl zur Basis 2^(n+1). Der Exponent der Stelle ist i+stride·j mit stride>⌊n/2⌋. Die Multiplikation der ganzen Zahlen ist damit exakt die bivariate Faltung: keine Ziffer kann überlaufen (jede Zählung ist höchstens 2^n), und die Score-Exponenten können bei Teilbaumkombinationen die globale Maximalzahl ⌊n/2⌋ nicht überschreiten. Ein Versatz um stride Stellen erhöht den zweiten Score, einer um eine Stelle den ersten.

Der Kontrolllauf benutzt zwei verschiedene Packungen, einmal mit stride=⌊n/2⌋+1, einmal stride=n+1 und vertauschten Score-Koordinaten. Nach Rücktausch stimmen alle Einträge der gemeinsamen Score-Tafel exakt überein. Bei r=2 (n=16) stimmen beide Packungen zusätzlich mit einer echten Einzelzählung aller 65536 Färbungen überein. Die Summe bei r=24 ist 2^192, die beiden Randverteilungen sind identisch.

Die beiden Packungen sind Kontrollen derselben Fitch-Rekursion, keine unabhängigen mathematischen Gegenlesungen. Der Prüfer läuft mit Python-Standardbibliothek und braucht auf dem Prüfcomputer rund 15 Sekunden.

### 3.4 Wo der Beweisweg stirbt

Die Zerlegung selbst ist richtig. Die getrennte Monotonie ist aber **falsch für tatsächliche Bäume am exakten Rand**. Das ist stärker als ein Gegenmodell mit beliebigen Kopplungen gleicher Marginalverteilung. Bei vielen örtlichen Änderungen wird der Abstand s−t seinerseits breit verteilt; einzelne Färbungen tragen zu einem längeren Schwellenintervall bei. Sobald die Schwelle steigt, verliert A bei jedem weiterhin überquerten Intervall zwei Einheiten, während B dort gewinnt. Die beiden Effekte müssen sich global **gegenseitig ausgleichen**. Das getrennte Vorzeichen entfernt genau diese Kopplung.

Auch die besonders einfache diagonale Transportidee `N_(i+1,j+1)≥N_ij` für alle alten kreuzenden Zellen ist verfehlt: Schon bei n=10,k=2 gab es zwei Färbungen mit (t,s)=(1,5), die oberhalb der maximalen Score-Stufe 5 keinen diagonal verschobenen Partner haben können. Einzelzellen dürfen also nicht ohne Ausgleich behandelt werden.

**Urteil:** aufgegeben. Ein Beweis der ganzen Vermutung darf in diesem Ansatz nicht fordern, dass jede der beiden gerichteten Flussbilanzen für sich wächst. Eine gemeinsame Abschätzung ist nötig; sie wäre wieder die echte offene Stelle. Nach der dritten Widerlegung habe ich keine vierte Idee begonnen.

## Reproduktion

Die drei Zeugen und die vollständigen Suchläufe sind im begleitenden Prüferarchiv enthalten. `python3 replay.py` reproduziert alle drei Widerlegungen mit reinen Standardbibliotheken, ohne Repo oder Internet. Die weiteren Programme dokumentieren die Wahl der Paarstichproben und die exakten größeren Tests; sie benötigen NumPy und für die große Kirschprüfung C++17. Die Ausgaben geben Wiederholungen und die jeweiligen geprüften Bereiche an. Die exakten Zahlen für den dritten Zeugen werden in beiden Score-Konventionen geprüft.

**Beleggrenze:** Bewiesen sind die Identitäten und die hinreichenden Implikationen. Gerechnet sind die konkreten Gegenbeispiele und die angegebenen Tests; keine globale Ausschlussliste. Keine der drei widerlegten Verschärfungen war die Fischer-Vermutung selbst. Ihr Vorzeichen bleibt bei allen hier gerechneten Paaren im erlaubten Bereich positiv.

## Minimalprüfer (Quelltext)

```python
#!/usr/bin/env python3
"""Exakte Gegenproben; nur Python-Standardbibliothek."""
from collections import defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction
from itertools import product

def cater(xs):
    xs=iter(xs); t=next(xs)
    for x in xs: t=(t,x)
    return t

def fitch(t,x):
    if isinstance(t,int): return 1+x[t],0
    a,i=fitch(t[0],x); b,j=fitch(t[1],x)
    return ((a&b) or (a|b),i+j+int(not (a&b)))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

@lru_cache(None)
def root(n):
    if n==1: return {(1,0):1,(2,0):1}
    out=defaultdict(int)
    for (a,i),v in root(n-1).items():
        for b in (1,2):
            out[(a&b or a|b,i+int(not(a&b)))]+=v
    return dict(out)

def quartet(sizes):
    n=sum(sizes)
    H=[0,2]
    for m in sizes:
        p=[root(m).get((1,i),0) for i in range(m//2+1)]
        H=mul(H,p)
    H=(H+[0]*n)[:n//2+1]
    D=[H[0]]+[H[j]-H[j-1] for j in range(1,len(H))]
    # Independently sum Fitch messages and internal scores.
    N=defaultdict(int)
    for states in product(*(root(m).items() for m in sizes)):
        colors=[a-1 for (a,i),v in states]
        # a=3 is an ambiguous Fitch state rather than a binary leaf.
        def sk(t):
            if isinstance(t,int): return colors[t]+1,0
            a,i=sk(t[0]);b,j=sk(t[1])
            return (a&b or a|b,i+j+int(not(a&b)))
        i=sum(x[0][1] for x in states)
        v=1
        for state,w in states:v*=w
        N[i+sk(((0,1),(2,3)))[1],i+sk(((0,2),(1,3)))[1]]+=v
    DD=[sum((j-i)*v for (u,j),v in N.items() if u==i)
        for i in range(n//2+1)]
    C=[sum(v for (u,j),v in N.items() if u==i) for i in range(n//2+1)]
    assert sum(C)==2**n and D==DD
    return H,D,C

def pack_pair(T,S,b,r,alternate=False):
    n=b*r; stride=(n+1 if alternate else n//2+1); unit=n+1
    base=defaultdict(int)
    for x in product((0,1),repeat=b):
        a,i=fitch(T,x);d,j=fitch(S,x)
        if alternate:a,d,i,j=d,a,j,i
        base[a,d]+=1<<(unit*(i+stride*j))
    @lru_cache(None)
    def table(r):
        if r==1:return dict(base)
        A=table(r//2);B=table(r-r//2);out=defaultdict(int)
        for (a,b),P in A.items():
            for (c,d),Q in B.items():
                I=a&c;J=b&d
                out[I or a|c,J or b|d]+=(P*Q)<<(unit*(int(not I)+stride*int(not J)))
        return dict(out)
    v=sum(table(r).values()); mask=(1<<unit)-1; m=n//2+1
    M=[[0]*m for _ in range(m)]
    for j in range(m):
        for i in range(stride):
            c=v&mask;v>>=unit
            if i>=m:assert c==0
            elif alternate:M[j][i]=c
            else:M[i][j]=c
    assert v==0
    assert sum(map(sum,M))==1<<n
    assert list(map(sum,M))==[sum(row[j] for row in M) for j in range(m)]
    return M

def flux(M,k):
    m=len(M)
    A=lambda h:sum(M[i][j]*(2*j-2*h-1) for i in range(h+1) for j in range(h+1,m))
    B=lambda h:sum(M[i][j]*(2*h+1-2*j) for i in range(h+1,m) for j in range(h+1))
    D=sum((j-k)*M[k][j] for j in range(m))
    a=A(k)-A(k-1);b=B(k)-B(k-1)
    assert a+b==2*D
    return a,b,D

if __name__=="__main__":
    H,D,C=quartet((4,2,1,3))
    assert H==[0,2,12,16,0,0]
    b=3; aa=[]
    for j in range(b+1):
        aa.append(H[j+1]-sum(aa[i]*comb(b-i,j-i)*2**(j-i) for i in range(j)))
    assert aa==[2,0,-8,0]
    print("Kegel:", H, aa)
    H,D,C=quartet((4,2,2,17));n=25;k=7
    g=lambda j:Fraction(D[j],C[j]*(n-3*j-2))
    assert g(k)<g(k-1)
    print("Quote:", D[6],D[7],C[6],C[7],g(6),g(7))
    T=cater(range(8));S=cater([1,7,2,5,3,0,4,6])
    # Kontrollfall r=2: brute force on explicitly expanded trees.
    def shift(t,d):
        return t+d if isinstance(t,int) else tuple(shift(a,d) for a in t)
    U=(T,shift(T,8));V=(S,shift(S,8));Q=[[0]*9 for _ in range(9)]
    for x in product((0,1),repeat=16):
        i=fitch(U,x)[1];j=fitch(V,x)[1];Q[i][j]+=1
    assert Q==pack_pair(T,S,8,2)==pack_pair(T,S,8,2,True)
    # 24 disjoint 8-leaf blocks on the same recursively halved skeleton.
    M=pack_pair(T,S,8,24)
    assert M==pack_pair(T,S,8,24,True)
    a,b,d=flux(M,63)
    assert a<0<b and d>0
    print("Fluss n=192, k=63:")
    print("A-Differenz =",a)
    print("B-Differenz =",b)
    print("D_63 =",d)
    print("Verhältnis =",float(Fraction(a,d)))
    print("Kontrollzählung und zwei exakte Packungen identisch.")
```
