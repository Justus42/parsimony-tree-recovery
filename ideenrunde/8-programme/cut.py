"""(1) Kirschen aus Einzelblaettern, bei denen das Zusammensetzen in S den Vorsprung in beiden Richtungen vergroessert (n=12,k=3),
(2) dort: Gewinn der Schnittregel bei zwei Farben (GD) und bei k+1 Farben (GC). Bruecke braucht als Induktion GD >= beta*GC."""
import numpy as np, random, time
from slack import drop, graft
def bits(n): x=np.arange(1<<n); return [1<<((x>>i)&1) for i in range(n)]
def L(t,lf):
    c=0
    def f(t):
        nonlocal c
        if not isinstance(t,tuple): return lf[t]
        a,b=f(t[0]),f(t[1]); I=a&b; e=I==0; c=c+e; return np.where(e,a|b,I)
    f(t); return c
def nodes(t): return [t]+([y for u in t for y in nodes(u)] if isinstance(t,tuple) else [])
def ins(t,at,s): return (t,s) if t==at else (tuple(ins(u,at,s) for u in t) if isinstance(t,tuple) else t)
def spr(t,r):
    v=r.choice([x for x in nodes(t) if x!=t]); 
    def cut(u): 
        if u==v: return None
        if not isinstance(u,tuple): return u
        q=[x for x in map(cut,u) if x is not None]; return q[0] if len(q)==1 else tuple(q)
    w=cut(t); return ins(w,r.choice(nodes(w)),v)
def rnd(n,r):
    t=(0,1)
    for l in range(2,n): t=ins(t,r.choice(nodes(t)),l)
    return t
def D(t,s,k): m=t==k; return int((s[m]-k).sum())
def rgs(n,m):
    """Zerlegungen in genau m Klassen als Farbfolgen"""
    A=np.zeros((1,1),np.int8); mx=np.zeros(1,np.int8)
    for i in range(1,n):
        P=[];M=[]
        for c in range(m):
            ok=c<=mx+1; ok&=(m-1-np.maximum(mx,c))<=n-1-i
            P.append(np.hstack([A[ok],np.full((ok.sum(),1),c,np.int8)])); M.append(np.maximum(mx[ok],c))
        A=np.vstack(P);mx=np.concatenate(M)
    return A[mx==m-1]
def C(T,S,ids,k):
    if k<1: return 0
    Z=rgs(len(ids),k+1); lf={l:(1<<Z[:,q].astype(np.int64)) for q,l in enumerate(ids)}
    t,s=L(T,lf),L(S,lf); m=t==k; return int((s[m]-k).sum())
if __name__=='__main__':
    n,k=12,3; lf=bits(n); r=random.Random(3); best=[]; seen=set(); t0=time.time()
    while time.time()-t0<100 and len(best)<4:
        T=(rnd(n-2,r)); T=ins(T,r.choice(nodes(T)),(n-2,n-1)); i,j=n-2,n-1; tt=L(T,lf); S=T
        for _ in range(r.randint(2,4)): S=spr(S,r)
        def val(S):
            s=L(S,lf); d=D(tt,s,k)
            if d<=0: return 0,d,0,0
            a=D(tt,L(graft(drop(S,j),i,j),lf),k); b=D(tt,L(graft(drop(S,i),j,i),lf),k); return min(a,b)/d,d,a,b
        cur=val(S); st=0
        while st<120:
            S2=spr(S,r); v=val(S2); st+=1
            if v[0]>cur[0]: S,cur,st=S2,v,0
        if cur[0]>1 and (T,S) not in seen:
            seen.add((T,S)); ids=list(range(n)); g=lambda t,*a:[t:=drop(t,x) for x in a][-1]
            c=C(T,S,ids,k); one=lambda x:C(drop(T,x),drop(S,x),[q for q in ids if q!=x],k); two=lambda x:C(drop(T,x),drop(S,x),[q for q in ids if q!=x],k-1)
            z=C(g(T,i,j),g(S,i,j),ids[:-2],k-2)
            GC=(c-(one(j)+two(i)+two(j)-z), c-(one(i)+two(i)+two(j)-z))
            best.append(1); print('rho',round(cur[0],4),'D',cur[1],'D_i,D_j',cur[2:], 'GD',(cur[1]-cur[2],cur[1]-cur[3]),'GC',GC,'C_k',c,'\n  T',T,'\n  S',S,flush=True)
    print('fertig',round(time.time()-t0),'s')
