import sys,numpy as np
from math import comb
from lp import *
from lpk import XY
def rm(t,L):
    if isinstance(t,int): return None if t in L else t
    a,b=rm(t[0],L),rm(t[1],L)
    if a is None: return b
    if b is None: return a
    return (a,b)
def relab(t,mp):
    if isinstance(t,int): return mp[t]
    return (relab(t[0],mp),relab(t[1],mp))
def cher(t):
    if isinstance(t,int): return []
    if isinstance(t[0],int) and isinstance(t[1],int): return [tuple(sorted(t))]
    return cher(t[0])+cher(t[1])
def leaves(t): return [t] if isinstance(t,int) else leaves(t[0])+leaves(t[1])
FC={}
def fun(t,s):
    if t is None: return None
    L=sorted(leaves(t));mp={l:i for i,l in enumerate(L)}
    t,s=relab(t,mp),relab(s,mp);key=(t,s)
    if key not in FC: FC[key]=functional(vec(t,len(L)),vec(s,len(L)))
    return FC[key]
def run(M,nB,Kmax,mode,verbose=6,hyJ=True):
    X,Y=XY(nB);dz=nB//2+1
    pad=lambda p:(p+[0]*dz)[:dz]
    X=pad(X);Y=pad(Y);KM=Kmax+1
    G={m:gadgets(m) for m in range(1,M+1)}
    def base(P):
        A=np.zeros((KM,5*dz));c0=np.zeros(KM)
        if P is None: return A,c0
        for i,p in enumerate(P):
            for e,c in p.items():
                if c==0: continue
                for d in range(dz):
                    if e+d<KM:
                        if i==0: c0[e+d]+=c*X[d]
                        elif i==1: c0[e+d]+=c*Y[d]
                        else: A[e+d,(i-2)*dz+d]+=c
        return A,c0
    def wt(a,k): return np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KM)])
    def rows(P,P2,m,exa=1):
        n=nB+m;A,c0=base(P);out=[]
        if P2 is not None: A2,c2=base(P2)
        for k in range(1,Kmax+1):
            a0=max(0,-(-(3*k+3-n)//2))
            for a in range(a0,a0+1+exa):
                w=wt(a,k);r=w@A;c=w@c0
                if P2 is not None: w2=wt(a+1,k);r=r-w2@A2;c=c-w2@c2
                s=max(np.abs(r).max(),abs(c))
                if s==0: s=1
                out.append((r/s,c/s,k,a))
        return out
    AU=[];BU=[];sz=0
    def J(t,s):
        for c in cher(t): yield c,rm(t,c),rm(s,c)
    for m in range(1,M):
        for P,t,s in G[m]:
            for r,c,k,a in rows(P,None,m): AU.append(-r);BU.append(c)
            if hyJ:
              for ch,t2,s2 in J(t,s):
                if t2 is None: continue
                for r,c,k,a in rows(P,fun(t2,s2),m): AU.append(-r);BU.append(c)
    for d in range(dz):
        r=np.zeros(5*dz);r[d]=1;r[dz+d]=1;AU.append(r/max(1,X[d]));BU.append(X[d]/max(1,X[d]))
    bnd=[(0,X[d]) for d in range(dz)]*2+[(0,Y[d]/2) for d in range(dz)]+[(None,None)]*(2*dz)
    AU=np.array(AU);BU=np.array(BU);_,ix=np.unique(np.round(np.c_[AU,BU],12),axis=0,return_index=True);AU=AU[ix];BU=BU[ix]
    bad={};tot=0
    for P,t,s in G[M]:
        T=[(None,None)] if mode=="P" else [(c,fun(a,b)) for c,a,b in J(t,s)]
        for ch,P2 in T:
            tot+=1
            for r,c,k,a in rows(P,P2,M,0):
                res=linprog(r,A_ub=AU,b_ub=BU,bounds=bnd,method="highs")
                v=(res.fun+c) if res.status==0 else -9
                if v<-1e-8: bad.setdefault((t,s,ch),[]).append((k,a,nB+M+2*a-3*k-3,round(float(v),5)))
    print(f"{mode} M={M} nB={nB} K<={Kmax} hyJ={hyJ}: not reducible {len(bad)} of {tot}")
    for g,v in list(bad.items())[:verbose]: print("   ",*g,v)
    sys.stdout.flush()
if __name__=="__main__":
    for nB in map(int,sys.argv[3].split(",")): run(int(sys.argv[2]),nB,int(sys.argv[4]),sys.argv[1])
