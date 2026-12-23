# common split: side D (M leaves) = gadget (Y,Y'), other side arbitrary pair (B,B') with nB leaves
import sys,numpy as np,time
from math import comb
from scipy.optimize import linprog
from lp import *
from lpk import XY
from lpj import fun,cher,rm
CG={}
def G_(m):
    if m not in CG: CG[m]=gadgets(m)
    return CG[m]
def run(M,nB,Kmax,modes="P",hyJ=True,part=True,eq=True,low=True,verbose=8,drop=None,onlye0=False):
    X,Y=XY(nB);dz=nB//2+1;pad=lambda p:(p+[0]*dz)[:dz];X=pad(X);Y=pad(Y);KM=dz+2*M+3
    def base(P):
        A=np.zeros((KM,5*dz));c0=np.zeros(KM)
        for i,p in enumerate(P):
            for e,c in p.items():
                if c==0: continue
                for d in range(dz):
                    if i==0: c0[e+d]+=c*X[d]
                    elif i==1: c0[e+d]+=c*Y[d]
                    else: A[e+d,(i-2)*dz+d]+=c
        return A,c0
    def wt(a,k): return np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KM)])
    def rows(P,P2,m,exa=1):
        n=nB+m;A,c0=base(P)
        if P2 is not None: A2,c2=base(P2)
        for k in range(1,Kmax+1):
            a0=max(0,-(-(3*k+3-n)//2))
            for a in range(a0,a0+1+exa):
                w=wt(a,k);r=w@A;c=w@c0
                if P2 is not None: w2=wt(a+1,k);r=r-w2@A2;c=c-w2@c2
                s=np.abs(r).max()
                if s<1e-9: continue
                yield r/s,c/s,k,a
    AU=[];BU=[];EA=[];EB=[]
    for m in range(1,M+1):
        for P,t,s in G_(m):
            A,c0=base(P)
            if part:
                cA=np.cumsum(A,0);cc=np.cumsum(c0)
                for r,c in zip(cA,cc):
                    q=np.abs(r).max()
                    if q>0: AU.append(-r/q);BU.append(c/q)
            if eq:
                r=A.sum(0);q=np.abs(r).max()
                if q>0: EA.append(r/q);EB.append(-c0.sum()/q)
            if m<M:
                for r,c,k,a in rows(P,None,m): AU.append(-r);BU.append(c)
                if hyJ:
                    for ch in cher(t):
                        t2,s2=rm(t,ch),rm(s,ch)
                        if t2 is None: continue
                        for r,c,k,a in rows(P,fun(t2,s2),m): AU.append(-r);BU.append(c)
    for d in range(dz):
        r=np.zeros(5*dz);r[d]=1;r[dz+d]=1;AU.append(r/max(1,X[d]));BU.append(X[d]/max(1,X[d]))
    bnd=[(0,X[d]) for d in range(dz)]*2+[(0,Y[d]/2) for d in range(dz)]+[(None,None)]*(2*dz)
    if low:
        for i in range(5): bnd[i*dz]=(0,0)   # t_B=0: constant colouring, B' agrees
    AU=np.array(AU);BU=np.array(BU);_,ix=np.unique(np.round(np.c_[AU,BU],11),axis=0,return_index=True);AU=AU[ix];BU=BU[ix]
    kw={}
    if eq and EA:
        E=np.array(EA);b=np.array(EB);_,ix=np.unique(np.round(np.c_[E,b],11),axis=0,return_index=True);kw=dict(A_eq=E[ix],b_eq=b[ix])
    for mode in modes:
        bad={};tot=0
        for P,t,s in G_(M):
            T=[(None,None)] if mode=="P" else [(c,fun(rm(t,c),rm(s,c))) for c in cher(t)]
            for ch,P2 in T:
                tot+=1
                for r,c,k,a in rows(P,P2,M,0):
                    e=nB+M+2*a-3*k-3
                    res=linprog(r,A_ub=AU,b_ub=BU,bounds=bnd,method="highs",**kw)
                    v=(res.fun+c) if res.status==0 else -90-res.status
                    if v<-1e-8: bad.setdefault((t,s,ch),[]).append((k,a,e,round(float(v),4)))
        print(f"{mode} M={M} nB={nB} n={nB+M} K<={Kmax}: not reducible {len(bad)} of {tot}")
        for g,v in list(bad.items())[:verbose]: print("   ",*g,v)
        sys.stdout.flush()
if __name__=="__main__":
    for nB in map(int,sys.argv[3].split(",")): run(int(sys.argv[2]),nB,int(sys.argv[4]),sys.argv[1])
