"""Wie viel Luft hat C1/2 gemessen an den Groessen, die man vergleichen muss?  T,S auf m Bloecken, i,j einzelne Blaetter, Kirsche von T.
D(T,S)-D(T,S_i) = A+B2-B0 (Formel aus 5-frei, hier unabhaengig ueber Woerter {0,1,*}^m gezaehlt)."""
import numpy as np
from fractions import Fraction
def pmul(a,b,K):
    r=[0]*min(K+1,len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j<=K: r[i+j]+=x*y
    return r
def block(m,K):
    X,Y=[1],[0]
    for _ in range(m-1):
        L=max(len(X),len(Y))
        X,Y=[(X[i] if i<len(X) else 0)+(Y[i] if i<len(Y) else 0) for i in range(L)],[0]+[2*c for c in X]
        X=X[:K+1];Y=Y[:K+1]
    return X,Y
def cost(tree,B):
    N=3**B; idx=np.arange(N); st=np.array([1,2,3]); c=np.zeros(N,int)
    def rec(t):
        nonlocal c
        if not isinstance(t,tuple): return st[(idx//3**t)%3]
        a=rec(t[0])
        for u in t[1:]:
            b=rec(u); I=a&b; bad=I==0; c+=bad; a=np.where(bad,3,I)
        return a
    rec(tree); return c
def drop(t,j):
    if not isinstance(t,tuple): return None if t==j else t
    r=[x for x in (drop(u,j) for u in t) if x is not None]
    return r[0] if len(r)==1 else tuple(r)
def graft(t,i,j):
    if not isinstance(t,tuple): return (i,j) if t==i else t
    return tuple(graft(u,i,j) for u in t)
def weights(t,sizes,k):
    """W[w] = Zahl der Faerbungen zum Wort w mit l(x,T) = k"""
    B=len(sizes); N=3**B; idx=np.arange(N); dig=[(idx//3**b)%3 for b in range(B)]
    ok=np.ones(N,bool)
    big=[b for b in range(B) if sizes[b]>1]; bl={b:block(sizes[b],k) for b in big}
    for b in range(B):
        if sizes[b]==1: ok&=dig[b]!=2                 # Einzelblaetter sind nie frei
    pat=np.zeros(N,int)
    for q,b in enumerate(big): pat+=(dig[b]==2)*(1<<q)
    W=np.zeros(N,object)
    for p in range(1<<len(big)):
        pol=[1]
        for q,b in enumerate(big): pol=pmul(pol,bl[b][p>>q&1],k)
        for tt in range(k+1):
            m=ok&(pat==p)&(t==tt); e=k-tt
            W[m]=pol[e] if e<len(pol) else 0
    return W,dig
def analyse(T,S,sizes,i,j,k):
    B=len(sizes); t=cost(T,B); s=cost(S,B); W,dig=weights(t,sizes,k)
    Nk=W.sum(); D=(W*(s-t)).sum(); r={}
    for a,b in ((i,j),(j,i)):                         # b neben a haengen
        s1=cost(graft(drop(S,b),a,b),B); same=dig[i]==dig[j]
        d=s-s1; A=(W*(same*d)).sum(); B2=W[(~same)&(d==1)].sum(); B0=W[(~same)&(d==-1)].sum()
        assert ((same*d)>=0).all() and abs(d).max()<=1
        D1=(W*(s1-t)).sum(); assert D-D1==A+B2-B0
        r[b]=(D1,A,B2,B0)
    return Nk,D,r
def splits(t):
    """Aufteilungen des ungewurzelten Baums"""
    def lv(t): return frozenset([t]) if not isinstance(t,tuple) else frozenset().union(*map(lv,t))
    al=lv(t); o=set()
    def rec(u):
        a=lv(u); o.add(frozenset([a,al-a]))
        if isinstance(u,tuple):
            for v in u: rec(v)
    rec(t); return o
def control():
    """bekannt: Nachbartausch (2,2,2,n-6) am Rand hat Vorsprung 2^(k-1)*Cat(k-1)"""
    from math import comb
    for k in (2,3,5,7,10):
        T,S=((0,1),(2,3)),((0,2),(1,3)); t,s=cost(T,4),cost(S,4); W,_=weights(t,[2,2,2,3*k-3],k); d=(W*(s-t)).sum()
        assert d==2**(k-1)*comb(2*k-2,k-1)//k, (k,d)
    print('Kontrolle Nachbartausch: stimmt fuer k = 2, 3, 5, 7, 10')
if __name__=='__main__':
    control()
    ex={'Paar 1':(((((0,1),2),(3,4)),5),((((0,2),1),(3,5)),4),lambda n:[1,1,2,2,2,n-8],(0,1)),
        'Paar 2':((((((1,2),3),4),5),0),(((1,4),2),(3,5),0),lambda n:[n-7,1,1,2,1,2],(1,2)),
        'Paar 3':((((((1,2),3),4),5),0),((((1,3),5),(2,4)),0),lambda n:[n-8,1,1,2,2,2],(1,2))}
    for nm,(T,S,f,lv) in ex.items():
        assert all(splits(drop(T,b))!=splits(drop(S,b)) for b in range(6))    # nicht durch ein Umhaengen verwandt
        print(nm,'T',T,'S',S,'Groessen bei n = 24',f(24),'Kirsche',lv)
        for n in (12,24,48,96,192,384):
            assert sum(f(n))==n; k=(n-3)//3; Nk,D,r=analyse(T,S,f(n),*lv,k)
            b=min(r,key=lambda b:r[b][0]); D1,A,B2,B0=r[b]; q=lambda x,y: float(Fraction(int(x),int(y)))
            print(f'  n {n:4d} k {k:4d}  n*D/N_k {q(n*D,Nk):.3f}  rho {q(D1,D):.3f}  A/N_k {q(A,Nk):.4f}  B2/N_k {q(B2,Nk):.4f}  B0/N_k {q(B0,Nk):.4f}  Luft/B0 {q(2*D-D1,2*B0):.4f}')
