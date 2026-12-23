"""Exact, independent recount (integers and fractions; lengths by Sankoff over all colourings, no message counts)."""
from fractions import Fraction as Q
import ast, numpy as np
from brute import length, brute
from interchange import quotient
from nested import bal
def poly(T,S,leaves):            # D_k over all colourings of the leaves given
    n=len(leaves); x=np.arange(1<<n); col={l:((x>>i)&1).astype(bool) for i,l in enumerate(leaves)}
    t=length(T,n,col); s=length(S,n,col); return [int((s-t)[t==k].sum()) for k in range(n//2+1)]
def drop(t,g):
    if isinstance(t,int): return None if t in g else t
    a,b=drop(t[0],g),drop(t[1],g); return b if a is None else a if b is None else (a,b)
def binom(e,i):
    r=Q(1)
    for k in range(i): r*=(e-k)/Q(k+1)
    return r
def orders(D,n,J): return [sum(Q(1,2)*D[k]*binom(Q(3*j+6-n,2),j+1-k)*2**(j+1-k) for k in range(1,min(j+1,len(D)-1)+1)) for j in range(J+1)]
def ends(T,n):                   # cherry {i,j}, l the leaf beside it, or one leaf of the cherry beside it
    adj={}; c=[n]
    def go(t):
        if isinstance(t,int): adj.setdefault(t,[]); return t
        v=c[0]; c[0]+=1; adj.setdefault(v,[])
        for u in map(go,t): adj[v].append(u); adj[u].append(v)
        return v
    a,b=go(T[0]),go(T[1]); adj[a].append(b); adj[b].append(a); r=[]
    for v in adj:
        lv=[u for u in adj[v] if u<n]
        if v<n or len(lv)!=2: continue
        p=[u for u in adj[v] if u>=n][0]; near=[u for u in adj[p] if u<n]
        if not near: near=[min(u for u in adj[w] if u<n) for w in adj[p] if w!=v and w>=n and sum(u<n for u in adj[w])==2]
        if near: r.append((*sorted(lv),min(near)))
    return r
def rest(T,S,J):
    T,S=ast.literal_eval(T),ast.literal_eval(S); n=str(T).count(',')+1; L=list(range(n)); F=orders(poly(T,S,L),n,J); R=[]
    for i,j,l in ends(T,n):
        g={i,j}; D=poly(drop(T,g),drop(S,g),[x for x in L if x not in g])
        if D[1]==0: continue
        F2=orders(D,n-2,J); g={i,j,l}; F3=orders(poly(drop(T,g),drop(S,g),[x for x in L if x not in g]),n-3,J)
        R.append(((i,j,l),[F[q]-F2[q]-(2*F3[q-1] if q else 0) for q in range(J+1)]))
    return n,F,R
if __name__=="__main__":
    print("1. known end pair, n = 11 (Br starts 2 -2 3 and 2 -3 3)")
    n,F,R=rest("(0,(((1,(((5,(8,10)),6),7)),4),((2,9),3)))","(0,((4,1),(3,(2,(9,(10,(8,(5,(7,6)))))))))",3); print(F,R); assert sorted(r[1][:3] for r in R)==[[2,-3,3],[2,-2,3]]
    print("2. smallest mean found from order 2 on, n = 14")
    n,F,R=rest("(13,(4,(((8,5),((((0,9),(3,12)),(6,7)),(2,11))),(1,10))))","(13,(4,((((2,11),((5,8),(7,6))),((1,10),(3,12))),(0,9))))",40)
    m=[sum(r[1][j] for r in R)/len(R)/F[j] for j in range(41)]; print(len(R),F[:4],R[0][1][:4],m[2],[round(float(x),4) for x in m]); assert m[2]==Q(-11,34)==min(m[2:]) and min(F)>0
    print("3. order 1: mean Br_1/F_1 = -(n-9)/(n-4)")
    for n in (10,12,14,16):
        t="(0,1)"; s="((0,(2,3)),1)"
        for x in range(4,n): t=f"({t},{x})"
        for x in range(4,n-1): s=f"({s},{x})"
        _,F,R=rest(f"({t},(2,3))",f"({s},{n-1})",1); assert len(R)==1 and R[0][1][1]==-2*(n-9) and F[1]==2*(n-4); print(n,R[0][1],F)
    print("4. sum of W against the lead, one neighbour interchange, blocks 2,2,12,2, n = 18, k = 5")
    c2=('o','o'); num=iter(range(18)); lab=lambda t: next(num) if t=='o' else (lab(t[0]),lab(t[1])); a,b,c,d=lab(c2),lab(c2),lab(bal(12)),lab(c2)
    l,W=brute(((a,b),(c,d)),((a,c),(b,d)),18); print("lead",l[5],"sum W",W[5],"mean/lead",round(W[5]/18/l[5],4)); assert (l[5],W[5])==(224,4848)
    assert quotient([c2,c2,bal(12),c2],18,[5])==[(224,4848)]
    print("5. high orders of three bad pairs")
    for T,S in [("(8,((((2,7),(5,6)),1),((4,0),3)))","(8,((((0,4),3),(2,7)),(1,(5,6))))"),("(10,((((1,((9,6),(5,8))),0),2),((7,3),4)))","(10,(((5,8),((7,3),4)),(2,(0,((9,6),1)))))"),("(12,(((10,((6,5),(4,8))),0),(3,(11,(1,((9,2),7))))))","(12,((0,(10,(8,4))),((11,(1,((6,5),(7,(2,9))))),3)))")]:
        n,F,R=rest(T,S,400); print(n,[(j,round(float(sum(r[1][j] for r in R)/len(R)/F[j]),4)) for j in (1,2,3,6,12,36,100,200,400)])
    print("all assertions hold")
