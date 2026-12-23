# LP: does P*/J* at pendant subtree Y of T (m leaves) follow from P*(+J*) for smaller pairs, for arbitrary S?
import sys,itertools,random,numpy as np,time
from math import comb
from scipy.optimize import linprog
import scipy.sparse as sp
from lp import trees,fit,J
from lpk import XY
def responses(m,rmax,samples,seed=1):
    rng=random.Random(seed);S=set()
    def rt(L):
        L=list(L);rng.shuffle(L);ns=L[:]
        while len(ns)>2:
            i,j=rng.sample(range(len(ns)),2);a,b=ns[i],ns[j];ns=[x for t,x in enumerate(ns) if t not in(i,j)]+[(a,b)]
        return ns
    X=list(itertools.product((1,-1),repeat=m))
    for _ in range(samples):
        r=rng.randint(1,rmax);ns=rt(range(m+r))
        y=[rng.choice((1,-1)) for _ in range(r)]
        g=[]
        for x in X:
            c=list(x)+y
            (a,ca),(b,cb)=fit(ns[0],c),fit(ns[1],c);g.append(ca+cb+J(a,b))
        mn=min(g);S.add(tuple(v-mn for v in g))
    return sorted(S)
def rooted_forests(leaves,ports):
    # assign leaves to ports, trees per port
    for asg in itertools.product(range(ports),repeat=len(leaves)):
        groups=[[l for l,a in zip(leaves,asg) if a==p] for p in range(ports)]
        opts=[[None] if not g else trees(g) for g in groups]
        for ch in itertools.product(*opts): yield ch
class LPm:
    def __init__(s,m,resp):
        s.m=m;s.resp=resp;s.X=list(itertools.product((1,-1),repeat=m));s.ix={x:i for i,x in enumerate(s.X)}
        # single table: g on partial (0=free) assignment
        s.G=[]
        for g in resp:
            d={}
            for y in itertools.product((1,-1,0),repeat=m):
                d[y]=min(g[s.ix[x]] for x in s.X if all(b==0 or a==b for a,b in zip(x,y)))
            s.G.append(d)
        s.R=len(resp)
        fl=lambda g:tuple(g[s.ix[tuple(-c for c in x)]] for x in s.X)
        idx={g:i for i,g in enumerate(resp)}
        s.flip=[idx[fl(g)] for g in resp]
    # port response with rooted trees: messages u_i in {1,-1,0}: cost g(y) with 0 = free  (message tree at a port)
    def functional(s,Z,forest,mm):
        """returns dict (kind,index)->{e:c}; kinds: 'rx','ry',('p',g),('o',g)"""
        F={}
        def add(k,e,c):
            if c: d=F.setdefault(k,{});d[e]=d.get(e,0)+c
        for x in itertools.product((1,-1),repeat=mm):
            if Z is None: u,t=0,0
            else: u,t=fit(Z,x)
            ms=[];sc=0
            for f in forest:
                if f is None: ms.append(0)
                else:
                    a,c=fit(f,x);ms.append(a);sc+=c
            ms=tuple(ms)
            for U,kind,rk in ((1,'p','rx'),(0,'o','ry')):
                c=t+J(u,U);add(rk,c,1)
                for g in range(s.R): add((kind,g),c,sc+s.G[g][ms]-c)
        return F   # u=1 class only counted once; u=-1 is symmetric => factor 2 handled by weights
def build(m,resp,n0,Kmax,Zt,hyJ=True,target="P",exa=1,extra=None,ret=False):
    L=LPm(m,resp);R=L.R
    X,Y=XY(n0);dz=n0//2+1;pad=lambda p:(p+[0]*dz)[:dz];X=pad(X);Y=pad(Y);KM=Kmax+1
    # variables: rx(dz) ry(dz) p_g(dz) o_g(dz);  Delta = 2*(p part)+ (o part)
    off={'rx':0,'ry':dz}
    for g in range(R): off[('p',g)]=dz*(2+g);off[('o',g)]=dz*(2+R+g)
    NV=dz*(2+2*R)
    fac=lambda k:2.0 if (k=='rx' or k[0]=='p') else 1.0
    def mat(F):
        r=[];c=[];v=[]
        for k,p in F.items():
            for e,cc in p.items():
                for d in range(dz):
                    if e+d<KM: r.append(e+d);c.append(off[k]+d);v.append(cc*fac(k))
        return sp.csr_matrix((v,(r,c)),shape=(KM,NV))
    def wt(a,k): return np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KM)])
    def rows(A,A2,mm,klist,exa):
        n=n0+mm
        for k in klist:
            a0=max(0,-(-(3*k+3-n)//2))
            for a in range(a0,a0+1+exa):
                r=A.T@wt(a,k)
                if A2 is not None: r=r-A2.T@wt(a+1,k)
                q=np.abs(r).max()
                if q>0: yield r/q,k,a,q
    H=[]
    base={}
    def getm(Z,f,mm):
        key=(Z,f)
        if key not in base: base[key]=mat(L.functional(Z,f,mm))
        return base[key]
    from lpj import cher,rm,relab,leaves
    def sub(Z,f,c):
        Z2=rm(Z,c);f2=tuple(None if q is None else rm(q,c) for q in f)
        lv=[] if Z2 is None else sorted(leaves(Z2));mp={l:i for i,l in enumerate(lv)}
        return (None if Z2 is None else relab(Z2,mp)),tuple(None if q is None else relab(q,mp) for q in f2),len(lv)
    for mm in range(0,m):
        Zs=[None] if mm==0 else trees(list(range(mm)))
        seen=set()
        from lp import canon
        for Z in Zs:
            c=canon(Z) if Z is not None else 0
            if c in seen: continue
            seen.add(c)
            for f in ([(None,)*m] if mm==0 else rooted_forests(list(range(mm)),m)):
                A=getm(Z,f,mm)
                for r,k,a,q in rows(A,None,mm,range(1,Kmax+1),exa): H.append(r)
                if hyJ and Z is not None:
                    for ch in cher(Z):
                        Z2,f2,m2=sub(Z,f,ch)
                        for r,k,a,q in rows(A,getm(Z2,f2,m2),mm,range(1,Kmax+1),exa): H.append(r)
    H=np.unique(np.round(np.array(H),12),axis=0)
    # marginals
    E=np.zeros((2*dz,NV));be=np.zeros(2*dz)
    for d in range(dz):
        for g in range(R): E[d,off[('p',g)]+d]=1;E[dz+d,off[('o',g)]+d]=1
        be[d]=X[d];be[dz+d]=Y[d]
    bnd=[(None,None)]*(2*dz)+[(0,None)]*(NV-2*dz)
    f=tuple(range(m))
    AT=mat(L.functional(Zt,f,m));res=[]
    Hs=sp.csr_matrix(-H);Es=sp.csr_matrix(E)
    def go(r,q,tag):
        o=linprog(r,A_ub=Hs,b_ub=np.zeros(H.shape[0]),A_eq=Es,b_eq=be,bounds=bnd,method="highs")
        res.append((tag,o.status,None if o.status else o.fun*q));return o
    last=None
    if target=="P":
        for r,k,a,q in rows(AT,None,m,range(1,Kmax+1),0): last=go(r,q,("P",k,a,n0+m+2*a-3*k-3))
    else:
        for ch in cher(Zt):
            Z2,f2,m2=sub(Zt,f,ch)
            for r,k,a,q in rows(AT,getm(Z2,f2,m2),m,range(1,Kmax+1),0): last=go(r,q,("J",ch,k,a,n0+m+2*a-3*k-3))
    if ret: return res,last,L,off,dz
    return res
if __name__=="__main__":
    m=int(sys.argv[1]);n0s=list(map(int,sys.argv[2].split(",")));Km=int(sys.argv[3])
    resp=responses(m,7,60000);print("m",m,"response functions",len(resp),flush=True)
    Zts={2:[(0,1)],3:[((0,1),2)],4:[((0,1),(2,3)),(((0,1),2),3)]}[m]
    for Zt in Zts:
        for n0 in n0s:
            for tg in sys.argv[4]:
                t=time.time();r=build(m,resp,n0,Km,Zt,True,tg)
                print(Zt,"n0",n0,"n",n0+m,tg,[(x[0][1:],x[1],None if x[2] is None else round(x[2],3)) for x in r],round(time.time()-t,1),"s",flush=True)
