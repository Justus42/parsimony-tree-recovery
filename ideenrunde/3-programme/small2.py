"""V1 (cherry step per number m of classes), V4 (free leaves), V5 (forests), colour weights. Exact integers.
Usage: python3 small2.py n [number of random S per shape, 0 = all]"""
import sys, numpy as np
from treelib import trees, rgs, fitch, shape
n=int(sys.argv[1]); ns=int(sys.argv[2]) if len(sys.argv)>2 else 0
CS=int(sys.argv[3]) if len(sys.argv)>3 else 40
rng=np.random.default_rng(5)
TT=trees(n); reps={}
for i,t in enumerate(TT): reps.setdefault(shape(t),i)
X=rgs(n); X=X[X.max(1)>0]; X=X[X.max(1)<4]; cls=X.max(1)+1; leaf=[(1<<X[:,i]).astype(np.int16) for i in range(n)]
def drop(t,A):
    """delete the leaves in A"""
    if not isinstance(t,tuple): return None if t in A else t
    a,b=drop(t[0],A),drop(t[1],A)
    return b if a is None else a if b is None else (a,b)
def cherries(t):
    out=[]
    def w(u):
        if isinstance(u,tuple):
            if not isinstance(u[0],tuple) and not isinstance(u[1],tuple): out.append(u)
            w(u[0]); w(u[1])
    w(t[0])
    return out or []
def Dvec(lT,lS,sel):
    d=np.zeros(n+1,dtype=np.int64); np.add.at(d,lT[sel],(lS-lT)[sel].astype(np.int64)); return d
Y={}
def small(A):
    """partitions of the leaves outside A (leaves in A get the free set)"""
    A=tuple(sorted(A))
    if A not in Y:
        keep=[i for i in range(n) if i not in A]; Z=rgs(len(keep)); Z=Z[Z.max(1)>0]; Z=Z[Z.max(1)<4]; lf=[None]*n
        for c,i in enumerate(keep): lf[i]=(1<<Z[:,c]).astype(np.int16)
        Y[A]=(lf,Z.max(1)+1)
    return Y[A]
worst={}; v4=[0,0]; v5={}
two=cls==2; Xt=X[two]; lft=[(1<<Xt[:,i]).astype(np.int16) for i in range(n)]
ones=np.minimum(Xt.sum(1),n-Xt.sum(1))
for ti in reps.values():
    T=TT[ti]; lT=fitch(T,leaf)[1]
    idx=range(len(TT)) if not ns else rng.choice(len(TT),ns,replace=False)
    ch=cherries(T)
    for si in idx:
        if si==ti: continue
        S=TT[si]; lS=fitch(S,leaf)[1]
        D={m:Dvec(lT,lS,cls==m) for m in (2,3,4)}
        # V1 cherry step
        for A in ch:
            lf,cl=small(A); a=fitch(drop(T,A),lf)[1]; b=fitch(drop(S,A),lf)[1]
            for m in (2,3,4):
                d=Dvec(a,b,cl==m)
                for k in range(m-1,n-1):
                    if m==2 and n<3*k+3: continue
                    if D[m][k]<=0: continue
                    for f in (2,m*(m-1)):
                        g=D[m][k]-d[k]-f*d[k-1]; key=(m,k,f); q=g/D[m][k]
                        if key not in worst or q<worst[key][0]: worst[key]=(q,int(g),int(D[m][k]))
        # V4: D_k(T) + c*D_{k-1}(T-i): smallest c that is needed when D_k(T)<0
        if ns: continue
        for k in range(2,(n-2)//3+1):
            if n==3*k+2 and D[2][k]<0:
                for i in range(n-1):
                    lf,cl=small((i,)); d=Dvec(fitch(drop(T,(i,)),lf)[1],fitch(drop(S,(i,)),lf)[1],cl==2)[k-1]
                    v4[0]=max(v4[0],-D[2][k]/d if d>0 else np.inf); v4[1]+=1
print('n',n)
print('V1 cherry step: m k factor -> min gain/D, gain, D')
for k,v in sorted(worst.items()): print('  ',k,'%.3f'%v[0],v[1],v[2])
print('V4 at n=3k+2: largest c needed at one leaf, cases',v4)
# V5 forests: S cut at a set of inner edges, two colours, all 2^n colourings = twice the partitions + 2 constants
def cuts(t):
    """all forests: list of (tree at root, tuple of cut off trees), inner edges only"""
    if not isinstance(t,tuple): return [(t,())]
    out=[]
    for a,fa in cuts(t[0]):
        for b,fb in cuts(t[1]):
            out.append(((a,b),fa+fb))
            if isinstance(t[0],tuple): out.append((b,fa+fb+(a,)))
            if isinstance(t[1],tuple): out.append((a,fa+fb+(b,)))
            if isinstance(t[0],tuple) and isinstance(t[1],tuple): out.append((None,fa+fb+(a,b)))
    return [o for o in out if o[0] is not None]
Tot=2**(n-1)
for ti in reps.values():
    T=TT[ti]; lT=fitch(T,lft)[1].astype(np.int64); mu=lT.sum()/Tot
    cand=list(rng.choice(len(TT),min(len(TT),60),replace=False))+[ti]
    for si in cand[-CS:]:
        for r,f in cuts(TT[si][0]):
            comps=[(r,n-1)]+list(f); assert len(f)<n; lF=sum((fitch(c,lft)[1].astype(np.int64) for c in comps if isinstance(c,tuple)),np.zeros(len(Xt),dtype=np.int64)); mF=lF.sum()/Tot
            for k in range(1,(n-3)//3+1):
                sel=lT==k; g=(lF[sel]-mF).sum()+(mu-k)*sel.sum(); key=(k,len(f)); q=g/((mu-k)*sel.sum())
                if key not in v5 or q<v5[key][0]: v5[key]=(q,T,comps)
print('V5: k, cuts -> min normalised gain')
for k,v in sorted(v5.items()): print('  ',k,'%.3f'%v[0], v[1:] if v[0]<-1e-9 else '')
# colours with weight lam^(number of leaves in class 1): colour symmetry dropped
worstc={}
Zc=((np.arange(2**n)[:,None]>>np.arange(n))&1); lfz=[(1<<Zc[:,i]).astype(np.int16) for i in range(n)]; on=Zc.sum(1)
for ti in reps.values():
    lT=fitch(TT[ti],lfz)[1].astype(np.int64)
    for si in rng.choice(len(TT),min(len(TT),300),replace=False):
        d=fitch(TT[si],lfz)[1]-lT
        for k in range(1,(n-3)//3+1):
            v=int(d[(lT==k)&(on==k)].sum()); worstc[k]=min(worstc.get(k,0),v)
print('colour weights: min over pairs of the sum over exactly k leaves of colour 1:',worstc)
