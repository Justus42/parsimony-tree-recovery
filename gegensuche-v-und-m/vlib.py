"""Exact R, F, G for pairs of trees given as register programs over a stream of leaves.
Program: list of (leaf colour enters) steps.  T and S are nested tuples; the order of leaves is chosen by the caller.
At any time only the messages of finished maximal subtrees are kept, so pairs with few open subtrees are cheap for large n."""
from fractions import Fraction as Q
from functools import lru_cache
import sys
sys.setrecursionlimit(1000000)
def join(a,b): return (a&b,0) if a&b else (3,1)
def prep(t):                     # nested tuple -> parent lists; node ids
    par={}; leaf={}; c=[0]; kids={}
    st=[(t,None)]
    while st:
        x,p=st.pop(); v=c[0]; c[0]+=1; par[v]=p
        if p is not None: kids.setdefault(p,[]).append(v)
        if isinstance(x,tuple): st+=[(x[0],v),(x[1],v)]
        else: leaf[x]=v
    return par,leaf
def delta(T,S,order,stats=None):
    """list D_k = sum over colourings with t = k of (s - t); the first leaf has a fixed colour, result doubled"""
    n=len(order); w=n+2*n.bit_length()+8; pT,lT=prep(T); pS,lS=prep(S); assert set(lT)==set(lS)==set(order)
    # state: dict from (messages of open T nodes, messages of open S nodes) to [N, E]
    openT,openS=[],[]; st={((),()):(1,0)}; width=0
    for i,x in enumerate(order):
        def plan(par,v,op):      # which open nodes are absorbed on the way up
            ab=[]; op=list(op)
            while par[v] is not None:
                sib=[q for q in op if par[q]==par[v]]
                if not sib: break
                ab.append(op.index(sib[0])); op.remove(sib[0]); v=par[v]
            return ab,op+[v]
        aT,nT=plan(pT,lT[x],openT); aS,nS=plan(pS,lS[x],openS); new={}
        def go(m,ab,c):
            m=list(m); k=0
            for i in ab: c,d=join(c,m.pop(i)); k+=d
            return tuple(m)+(c,),k
        cacheT,cacheS={},{}
        for (mT,mS),(N,E) in st.items():
            for c in ((1,) if i==0 else (1,2)):
                a=cacheT.get((mT,c)) or cacheT.setdefault((mT,c),go(mT,aT,c)); b=cacheS.get((mS,c)) or cacheS.setdefault((mS,c),go(mS,aS,c))
                key=(a[0],b[0]); o=new.get(key,(0,0)); e=E+(b[1]-a[1])*N; new[key]=(o[0]+(N<<(w*a[1])),o[1]+(e<<(w*a[1])))
        st=new; openT,openS=nT,nS; width=max(width,len(nT)+len(nS))
    assert len(openT)==len(openS)==1
    tot=sum(v[1] for v in st.values()); K=n//2+1; B=(1<<(w-1))*(((1<<(w*(K+1)))-1)//((1<<w)-1)); tot+=B
    D=[2*(((tot>>(w*k))&((1<<w)-1))-(1<<(w-1))) for k in range(K+1)]
    if stats is not None: stats.append((width,len(st)))
    return D
def rlist(D):                    # Delta = 2z(1-z)R
    r=[]; s=0; assert D[0]==0
    for d in D[1:]: s+=d; r.append(s//2); assert s%2==0
    assert s==0
    while r and r[-1]==0: r.pop()
    return r
@lru_cache(None)
def g(m,a):                      # [w^m] u^a
    if m==0: return Q(1)
    if m<0: return Q(0)
    p=Q(a)
    for i in range(1,m): p=p*(3*m+a-2*i)/i
    return p/m
def F(r,n,K): return [sum((r[j]*g(k-j,3*j+8-n) for j in range(min(k,len(r)-1)+1)),Q(0)) for k in range(K+1)]
def b(e,K): return [g(k,e) for k in range(K+1)]
def M(r,n): return sum((3*j+8-n)*x for j,x in enumerate(r)) # > 0 is M
def rises(Fs,e):                 # K with F_{K+1}/b_{K+1} > F_K/b_K
    q=[f/x for f,x in zip(Fs,b(e,len(Fs)-1))]; return [k for k in range(len(q)-1) if q[k+1]>q[k]]
def cherry(n):                   # T: caterpillar with cherries {0,1}, {2,3} at its ends; S: {2,3} hangs on leaf 0
    t=(0,1); s=((0,(2,3)),1)
    for x in range(4,n): t=(t,x); s=(s,x)
    return (t,(2,3)),s,list(range(n))
