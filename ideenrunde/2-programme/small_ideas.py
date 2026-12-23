"""exact tests of I1 (second differences), I3 (credit at a port), I4 (triples), I5 (path lengths).  usage: small_ideas.py i1|i3|i4|i5"""
import sys,random,itertools
import numpy as np
from fractions import Fraction as F
from holes_lp import alltrees,forms,cherries,adjacency
def lens(tree,n):
    idx=np.arange(1<<n)
    c=np.zeros(1<<n,np.int16)
    def rec(t):
        if not isinstance(t,tuple): return (1+((idx>>t)&1)).astype(np.int8)
        cur=rec(t[0])
        for u in t[1:]:
            o=rec(u); x=cur&o; bad=x==0; c[bad]+=1; cur=np.where(bad,3,x).astype(np.int8)
        return cur
    rec(tree); return c
def restrict(t,X):
    if not isinstance(t,tuple): return X.get(t)
    r=[x for x in (restrict(u,X) for u in t) if x is not None]
    return None if not r else r[0] if len(r)==1 else tuple(r)
def poly(t,s,n):
    return [int(((s-t)[t==k]).sum()) for k in range(n)]
def lead(P,k,a):
    from math import comb
    return sum(P[k-i]*comb(a,i)*2**i for i in range(min(k,a)+1) if k-i<len(P))
def ports(tree,n):
    """[state at every edge], length; state 1,2 = colour wanted, 3 = free"""
    adj=adjacency(tree); idx=np.arange(1<<n); msg={}
    def m(u,p):
        if (u,p) in msg: return msg[u,p]
        if u<1000: r=(1+((idx>>u)&1)).astype(np.int8)
        else:
            a,b=[m(v,u) for v in adj[u] if v!=p]; x=a&b; r=np.where(x==0,3,x).astype(np.int8)
        msg[u,p]=r; return r
    out=[]
    for u in adj:
        for v in adj[u]:
            if u<v:
                x=m(u,v)&m(v,u); out.append(np.where(x==0,3,x))
    return out
def rnd(n,rng):
    t=(0,1,2)
    from random import Random
    for l in range(3,n):
        e=[]
        def paths(x,p):
            e.append(p)
            if isinstance(x,tuple):
                for i,c in enumerate(x): paths(c,p+(i,))
        for i in range(3): paths(t[i],(i,))
        p=rng.choice(e)
        def ins(x,p): return (x,l) if not p else x[:p[0]]+(ins(x[p[0]],p[1:]),)+x[p[0]+1:]
        t=ins(t,p)
    return t
def nni(T,rng,n):
    """remove a leaf-set block and regraft: random SPR of one or two leaves"""
    adj=adjacency(T); X=list(range(n)); cs=cherries(T); m=rng.choice([[rng.randrange(n)]]+[list(c) for c in cs])
    rest=restrict(T,{x:x for x in X if x not in m}); piece=m[0] if len(m)==1 else tuple(m)
    e=[]
    def paths(x,p):
        e.append(p)
        if isinstance(x,tuple):
            for i,c in enumerate(x): paths(c,p+(i,))
    if len(rest)==2: rest=(rest[0][0],rest[0][1],rest[1]) if isinstance(rest[0],tuple) else (rest[1][0],rest[1][1],rest[0])
    for i in range(len(rest)): paths(rest[i],(i,))
    p=rng.choice(e)
    def ins(x,p): return (x,piece) if not p else x[:p[0]]+(ins(x[p[0]],p[1:]),)+x[p[0]+1:]
    return ins(rest,p)
w=sys.argv[1]
if w=='i1':
    for n in (6,7,8):
        bad=tot=0; ex=None
        L=[(S,lens(S,n)) for S in (alltrees(n) if n<8 else random.Random(1).sample(alltrees(8),1500))]
        def sub(T,c): return {x:i for i,x in enumerate(x for x in range(n) if x not in c)}
        for T in forms(n):
            t=lens(T,n)
            for c,d in itertools.combinations(cherries(T),2):
                R=[sub(T,c),sub(T,d),sub(T,c+d)]; Ts=[lens(restrict(T,r),len(r)) if len(r)>2 else None for r in R]
                for S,s in L:
                    P=[poly(t,s,n)]+[poly(Ts[i],lens(restrict(S,r),len(r)),n) if Ts[i] is not None and len(r)>3 else [0]*n for i,r in enumerate(R)]
                    for k in range(1,n):
                        a=max(0,(3*k+4-n)//2); v=lead(P[0],k,a)-lead(P[1],k,a+1)-lead(P[2],k,a+1)+lead(P[3],k,a+2); tot+=1
                        if v<0:
                            bad+=1
                            if ex is None: ex=(T,S,c,d,k,a,v)
        print('I1 n',n,'violations',bad,'of',tot,ex,flush=True)
if w=='i3':
    rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    def interval(T,S,n,k,acc):
        t=lens(T,n);s=lens(S,n);h=slice(0,1<<(n-1)); lev=t[h]==k
        d=int((s[h]-t[h])[lev].sum()); fT={int((p[h][lev]==3).sum()) for p in ports(T,n)[:1]}; f=fT.pop()
        fs=[int((p[h][lev]==3).sum())-f for p in ports(S,n)]
        for x in (min(fs),max(fs)):
            if x>0 and F(-d,x)>acc[0]: acc[0]=F(-d,x); acc[2]=(T,S,d,x)
            if x<0 and F(d,-x)<acc[1]: acc[1]=F(d,-x); acc[3]=(T,S,d,x)
    for n in (6,7,8):
        k=(n-3)//3; acc=[F(-10**6),F(10**6),None,None]
        SS=alltrees(n) if n<8 else rng.sample(alltrees(8),2500)
        for T in forms(n):
            for S in SS: interval(T,S,n,k,acc)
        print('I3 n',n,'k',k,'beta allowed in [%s, %s]'%(float(acc[0]),float(acc[1])),acc[2],acc[3],flush=True)
    for n,m in ((9,3000),(12,1500),(15,250)):
        k=(n-3)//3; acc=[F(-10**6),F(10**6),None,None]
        for _ in range(m):
            T=rnd(n,rng); S=nni(T,rng,n)
            interval(T,S,n,k,acc)
        print('I3 n',n,'k',k,'beta allowed in [%s, %s]'%(float(acc[0]),float(acc[1])),acc[2],acc[3],flush=True)
if w=='i4':
    for n in (5,6,7):
        L=np.array([lens(S,n)[:1<<(n-1)] for S in alltrees(n)],dtype=np.int64); allt=alltrees(n); worst=0;bad=tot=0;ex=None
        for T in forms(n):
            t=lens(T,n)[:1<<(n-1)].astype(np.int64)
            for ui in range(len(L)):
                u=L[ui]; W=-6*t*u+(2*n-7)*(t+u)       # 2 * weight
                v=2*(L@W)-(W*(t+u)).sum()              # 4 * value
                tot+=len(v); b=(v<0).sum(); bad+=int(b)
                if v.min()<worst: worst=int(v.min()); i=int(v.argmin()); ex=(T,allt[ui],allt[i])
        print('I4 n',n,'violations',bad,'of',tot,'worst (x4)',worst,ex,flush=True)
if w=='i5':
    def wht(a):
        a=a.astype(np.int64).copy(); h=1
        while h<len(a):
            a=a.reshape(-1,2,h); a=np.stack([a[:,0]+a[:,1],a[:,0]-a[:,1]],1).reshape(-1); h*=2
        return a
    rng=random.Random(3)
    for n,m in ((6,None),(7,None),(9,1500),(12,600),(16,60),(20,6)):
        pc=np.array([bin(i).count('1') for i in range(1<<n)]) ; neg2=negr=tot=0; ex=None; exr=None
        def pairs():
            if m is None:
                for T in forms(n):
                    for S in alltrees(n): yield T,S
            else:
                for i in range(m):
                    T=rnd(n,rng)
                    if i%2:
                        T=(0,1,2)
                        for l in range(3,n): T=(T,l)
                        T=(T[0],T[1]) if 0 else T
                    yield T,(nni(T,rng,n) if i%4<2 else rnd(n,rng))
        for T,S in pairs():
            t=lens(T,n).astype(np.int64); s=lens(S,n)
            a=wht(-3*t*t+(2*n-7)*t); b=wht(s-t); p=[int((a[pc==j].astype(object)*b[pc==j].astype(object)).sum()) for j in (2,)]
            full=int(((-3*t*t+(2*n-7)*t)*(s-t)).sum())<<n
            if not (s!=t).any(): continue
            tot+=1
            if p[0]<0: neg2+=1; ex=ex or (T,S,p[0]/2**n,full/2**n)
            if full-p[0]<0: negr+=1; exr=exr or (T,S,p[0]/2**n,full/2**n)
        print('I5 n',n,'pairs',tot,'level2<0:',neg2,ex,'| rest<0:',negr,exr,flush=True)
