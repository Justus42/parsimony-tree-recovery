import sys,numpy as np
from math import comb
from lp import *
def XY(n):
    x=[1];y=[0]
    for _ in range(n-1):
        L=max(len(x),len(y))+1
        nx=[0]*L;ny=[0]*L
        for i,c in enumerate(x): nx[i]+=c;ny[i+1]+=2*c
        for i,c in enumerate(y): nx[i]+=c
        x,y=nx,ny
    return x,y
def run(M,nB,Kmax,ex_a=1,verbose=3):
    X,Y=XY(nB);dz=nB//2+1
    def pad(p): return (p+[0]*dz)[:dz] 
    X=pad(X);Y=pad(Y)
    # variables: q,a,b,rx,ry each dz coefs ; const from x,y
    G={m:gadgets(m) for m in range(1,M+1)}
    def rowsfor(P,m,klist):
        n=nB+m;out=[]
        # Delta coef array: Delta[k] = sum_i sum_e P[i][e]*state_i[k-e]
        KM=Kmax+1
        A=np.zeros((KM,5*dz));c0=np.zeros(KM)
        for i,p in enumerate(P):
            for e,c in p.items():
                if c==0: continue
                for d in range(dz):
                    if e+d<KM:
                        if i==0: c0[e+d]+=c*X[d]
                        elif i==1: c0[e+d]+=c*Y[d]
                        else: A[e+d,(i-2)*dz+d]+=c
        for k in klist:
            a0=max(0,-(-(3*k+3-n)//2))
            for a in range(a0,a0+1+ex_a):
                w=np.array([comb(a,k-j)*2.0**(k-j) if 0<=k-j<=a else 0. for j in range(KM)])
                r=w@A;c=w@c0;s=max(1e-300,np.abs(r).max(),abs(c))
                out.append((r/s,c/s,k,a))
        return out
    AU=[];BU=[]
    for m in range(1,M):
        for P,t,s in G[m]:
            for r,c,k,a in rowsfor(P,m,range(1,Kmax+1)): AU.append(-r);BU.append(c)
    # q+a<=X , 2b<=Y
    for d in range(dz):
        r=np.zeros(5*dz);r[d]=1;r[dz+d]=1;AU.append(r/max(1,X[d]));BU.append(X[d]/max(1,X[d]))
    bnd=[(0,X[d]) for d in range(dz)]+[(0,X[d]) for d in range(dz)]+[(0,Y[d]/2) for d in range(dz)]+[(None,None)]*(2*dz)
    AU=np.array(AU);BU=np.array(BU)
    bad={}
    for P,t,s in G[M]:
        for r,c,k,a in rowsfor(P,M,range(1,Kmax+1)):
            if a>max(0,-(-(3*k+3-nB-M)//2)): continue
            res=linprog(r,A_ub=AU,b_ub=BU,bounds=bnd,method="highs")
            v=(res.fun+c) if res.status==0 else -9
            if v<-1e-8: bad.setdefault((t,s),[]).append((k,a,round(v,6)))
    print(f"M={M} nB={nB} K<={Kmax}: gadgets not reducible {len(bad)} of {len(G[M])}")
    for g,v in list(bad.items())[:verbose]: print("   ",g,v)
    sys.stdout.flush()
if __name__=="__main__":
    M=int(sys.argv[1])
    for nB in map(int,sys.argv[2].split(",")): run(M,nB,int(sys.argv[3]))
