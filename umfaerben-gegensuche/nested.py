"""Exact lead and sum of W for nested structures, any number of places where T and S differ.
Structures: 'o' leaf, (L,R) common join, ('x',T0,S0,blocks) rooted trees T0,S0 on the same blocks.
Joint messages (T,S) carry z^(cost in T); a second table carries the sum of cost(S) - cost(T)."""
import itertools, sys
from fractions import Fraction
from interchange import COMB, fold, outside, coefs
sys.setrecursionlimit(100000)
class Joint:
    def __init__(s,w): s.w=w; s.c={}; s.keep=[]; s.dc={}
    def up(s,t):                 # {(a,b):(N,E)}, number of leaves
        if t=='o': return {(1,1):(1,0),(2,2):(1,0)},1
        k=id(t)
        if k in s.c: return s.c[k]
        s.keep.append(t); w=s.w; R={}
        if t[0]=='x': T0,S0,bl=t[1:]
        else: T0=S0=(0,1); bl=t
        U=[s.up(b) for b in bl]
        def add(key,n,e):
            x=R.get(key,(0,0)); R[key]=(x[0]+n,x[1]+e)
        for c in itertools.product(*[u[0].items() for u in U]):
            a,ca=fold(T0,[x[0][0] for x in c]); b,cb=fold(S0,[x[0][1] for x in c]); N,E=1,0
            for _,(n,e) in c: N,E=N*n,E*n+N*e
            E+=(cb-ca)*N; add((a,b),N<<(w*ca),E<<(w*ca))
        s.c[k]=R,sum(u[1] for u in U); return s.c[k]
    def down(s,t,O):             # O joint message from outside; returns the sum over the leaves below of U_S - U_T
        if t=='o': return sum(p*((b==3)-(a==3)) for (a,b),p in O.items())
        w=s.w
        if t[0]=='x': T0,S0,bl=t[1:]
        else: T0=S0=(0,1); bl=t
        m=len(bl); r=0; TT,SS=(T0,m),(S0,m); same=t[0]!='x' and bl[0] is bl[1]
        for i in range(1 if same else m):
            RT,RS=outside(TT,i),outside(SS,i); N={}; oth=[j for j in range(m) if j!=i]
            for c in itertools.product(O.items(),*[s.up(bl[j])[0].items() for j in oth]):
                dT=dict(zip([m]+oth,[x[0][0] for x in c])); dS=dict(zip([m]+oth,[x[0][1] for x in c]))
                a,ca=fold(RT,dT); b,_=fold(RS,dS); p=c[0][1]
                for x in c[1:]: p*=x[1][0]
                if p: N[a,b]=N.get((a,b),0)+(p<<(w*ca))
            r+=(2 if same else 1)*s.down(bl[i],N)
        return r
def leaves(t): 
    return 1 if t=='o' else sum(map(leaves,t[3] if t[0]=='x' else t))
def run(L,R,w=None):             # unrooted tree: L and R joined by an edge
    n=leaves(L)+leaves(R); j=Joint(n+20); w=j.w; UL,UR=j.up(L)[0],j.up(R)[0]; D=0
    for (a,b),(n1,e1) in UL.items():
        for (c,d),(n2,e2) in UR.items():
            x,y=COMB[a,c][1],COMB[b,d][1]; D+=(e1*n2+n1*e2+(y-x)*n1*n2)<<(w*x)
    W=j.down(R,{k:v[0] for k,v in UL.items()})+j.down(L,{k:v[0] for k,v in UR.items()})
    return n,D,W,w
def quot(L,R,ks=None):
    n,D,W,w=run(L,R); ks=ks or [(n-3)//3]; l=coefs(D,ks,w); d=coefs(W,[k-1 for k in ks],w); return n,[(k,x,y) for k,x,y in zip(ks,l,d)]
A,B=((0,1),2),((0,2),1)          # nearest neighbour interchange with the rest of the tree as fourth block
X=((0,1),(2,3)); Y=((0,2),(1,3))
def cat(d):
    t='o'
    for _ in range(d-1): t=(t,'o')
    return t
def bal(d): return 'o' if d==1 else (lambda a,b: (a,a) if d%2==0 else (a,b))(bal((d+1)//2),bal(d//2))
if __name__=="__main__":
    c2=('o','o'); c3=(c2,'o')
    n,q=quot(('x',A,B,[c2,c2,c2]),c3); print(n,q)          # known 1, 7 (twice, both colourings)
    n,q=quot(('x',A,B,[c2,c2,c2]),(c3,c3)); print(n,q)     # known 4, 54
