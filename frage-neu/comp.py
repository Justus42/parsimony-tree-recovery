"""Large composite pairs: T and S are glued from common blocks and small rebuilt gadgets (3 to 5 slots).
Exact transfer over message pairs, float arithmetic, jets at z=1.  Ratio at K=infinity:
 (3R'(1)-(n-8)R(1)) / sum_e p_e prod X(1) * sum c(d_i),  and 'energy' ratio R(1)/sum_e p_e prod X(1)."""
import numpy as np, itertools, random, sys, time, functools
MS=[(a,b) for a in (1,-1,0) for b in (1,-1,0)]
def fuse(a,b):
    if a*b==-1: return 0,1
    return (a if a else b),0
def run(t,m):
    if isinstance(t,int): return m[t],0
    a,ca=run(t[0],m); b,cb=run(t[1],m); o,c=fuse(a,b); return o,ca+cb+c
def rooted(ls):
    ls=list(ls)
    if len(ls)==1: return [ls[0]]
    r=[]
    for k in range(1,len(ls)):
        for c in itertools.combinations(ls[1:],k): 
            L=[x for x in ls if x not in c]; r+=[(a,b) for a in rooted(L) for b in rooted(c)]
    return r
class Gad:
    def __init__(s,T,S,m):
        s.T,s.S,s.m=T,S,m; I=np.array(list(itertools.product(range(9),repeat=m))); s.I=I; o=[];cT=[];cS=[]
        for st in I:
            a,x=run(T,[MS[i][0] for i in st]); b,y=run(S,[MS[i][1] for i in st]); o.append(MS.index((a,b))); cT.append(x); cS.append(y)
        s.o=np.array(o); s.cT=np.array(cT,float); s.cS=np.array(cS,float); s.quart()
    def quart(s):
        """inner edges of T_g (including those above which only the outside lies): list of (blocks as slot sets, 'up' block, p)"""
        res=[]
        def slots(t): return {t:1.0} if isinstance(t,int) else {k:v/2 for u in t for k,v in slots(u).items()}
        par={}
        def dS(t,d=0):
            if isinstance(t,int): return {t:[]}
            return {k:[id_]+v for u,id_ in ((t[0],(d,0)),(t[1],(d,1))) for k,v in dS(u,d+1).items()}
        pth=dS(s.S)
        def lca(a,b): 
            k=0
            for x,y in zip(pth[a],pth[b]):
                if x!=y: break
                k+=1
            return k
        def agree(a,b,c): return lca(a,b)>lca(a,c) and lca(a,b)>lca(b,c)   # ab | c up
        def agree4(a,b,c,d):
            f=lambda x,y: len(pth[x])+len(pth[y])-2*lca(x,y)
            return f(a,b)+f(c,d)<min(f(a,c)+f(b,d),f(a,d)+f(b,c))
        # rooted at top: edge between vertex v=(A,B) and parent u=(v,C) , other side of u is 'up' (above) -- blocks A,B|C,rest
        def rec(t,above):  # above: list of (sibling subtree) from u upwards, weights for the up block
            if isinstance(t,int): return
            for v,w in ((t[0],t[1]),(t[1],t[0])):
                if not isinstance(v,int):
                    A,B,C=slots(v[0]),slots(v[1]),slots(w); p=0
                    # up block: outside gets prob 2^-len(above), siblings on the way get halves
                    up=[]; q=1.0
                    for sib in above: 
                        q/=2; up+=[(k,q*x) for k,x in slots(sib).items()]
                    up.append((None,q))
                    for a,x in A.items():
                        for b,y in B.items():
                            for c,z in C.items():
                                for d,r in up:
                                    ok=agree(a,b,c) if d is None else agree4(a,b,c,d)
                                    if not ok: p+=x*y*z*r
                    if p: res.append((list(A),list(B),list(C),p))
                rec(v,[w]+above)
        rec(s.T,[]); s.q=res
def leaf(): 
    A=np.zeros((9,3)); A[MS.index((1,1)),0]=A[MS.index((-1,-1)),0]=.5; return A,np.zeros((9,3)),1,()
def jm(a,b): # product of jets (value, d, d2)
    return np.stack([a[...,0]*b[...,0],a[...,1]*b[...,0]+a[...,0]*b[...,1],a[...,2]*b[...,0]+2*a[...,1]*b[...,1]+a[...,0]*b[...,2]],-1)
def glue(g,bl):
    A=[b[0][g.I[:,i]] for i,b in enumerate(bl)]; B=[b[1][g.I[:,i]] for i,b in enumerate(bl)]
    P=A[0];Q=B[0]
    for i in range(1,g.m): Q=jm(Q,A[i])+jm(P,B[i]); P=jm(P,A[i])
    c=g.cT; z=np.stack([np.ones_like(c),c,c*(c-1)],-1); P=jm(P,z); Q=jm(Q,z)+P*(g.cS-c)[:,None]
    a=np.zeros((9,3));b=np.zeros((9,3)); np.add.at(a,g.o,P); np.add.at(b,g.o,Q)
    n=[x[2] for x in bl]; q=sum((x[3] for x in bl),()); q+=tuple((sum(n[i] for i in X),sum(n[i] for i in Y),sum(n[i] for i in Z),p) for X,Y,Z,p in g.q)
    return a,b,sum(n),q
J=Gad((0,1),(0,1),2)
def cc(d): return 2/3-(-1)**d*d/(2.0**d-(-1)**d) if d<900 else 2/3
def x1(d): return (1-(-.5)**d)/3
def ratios(b):
    """close with one extra leaf at the root"""
    a,B,n,q=glue(J,[b,leaf()]); d=B.sum(0); R=-d[1]/2; R1=(-d[2]-4*R)/4; num=3*R1-(n-8)*R
    e0=e1=0
    for x,y,z,p in q:
        w=n-x-y-z; v=p*x1(x)*x1(y)*x1(z)*x1(w); e0+=v; e1+=v*(cc(x)+cc(y)+cc(z)+cc(w))
    return (R/e0,num/e1,num/R,n) if e0>0 else None
G=[J]
for m in (3,4):
    base=rooted(range(m)); seen=set()
    T0=[((0,1),2)] if m==3 else [(((0,1),2),3),((0,1),(2,3))]
    for T in T0:
        for S in base:
            g=Gad(T,S,m)
            if g.q: G.append(g)
if __name__=='__main__':
    L=leaf(); c2=glue(J,[L,L]); c4=glue(J,[c2,c2])
    g3=[g for g in G if g.m==3][0]; print('gadgets',len(G))
    # controls: single swap must give ratio 1
    for bl in ([c2,c2,c2],[L,c2,c4]): print('single swap',ratios(glue(g3,bl)))
    for name,s in (('cherries',c2),('leaves',L)):
        for g in G[1:]:
            best=[]; b=glue(g,[s]*g.m) if g.m==3 else glue(g,[s]*4)
            for it in range(9):
                best.append(ratios(b)); b=glue(J,[b,b])
            print(name,g.T,g.S,' '.join('%d:%.3f/%.3f'%(r[3],r[0],r[1]) for r in best[::2]))
